import ScratchProof

namespace London.Relax
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 1000000

def field (p : State → W) : Rel.ScratchRange :=
  ⟨fun s => (p s).toNat + (node s).toNat * 8, fun _ => 8⟩

def workB (N : Nat) := field cost :: field prev :: slots N
def workQ (N : Nat) := field table :: slots N

def Frame (work : List Rel.ScratchRange) (s u : State) :=
  ∀ x, ¬ Rel.ScratchRange.contains work s x → u.mem.read8 x = s.mem.read8 x

variable {l r x y u v s : State} {N : Nat} {io : Rel.Footprint}
  {work : List Rel.ScratchRange}

theorem field_frame (valid : Rel.ScratchRange.Valid work io s)
    {a : W} (out : ¬ Rel.ScratchRange.contains work s a)
    (p : State → W) (hp : field p ∈ work) (m : Memory) (z : W) :
    (m.write64 (slot s (p s)) z).read8 a = m.read8 a := by
  apply Adequacy.read8_writeSized m .X64
  intro j hj eq
  change j < 8 at hj
  have bound := valid.1 _ hp
  apply out
  refine ⟨field p,hp,?_⟩
  rw [eq]
  simp [field,slot,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq] at bound ⊢
  omega

theorem frames (h : Entry l r)
    (vl : Rel.ScratchRange.Valid (workB N) io l) (vr : Rel.ScratchRange.Valid (workQ N) io r)
    (hl : Rel.Run rust DB l x) (hr : Rel.Run packed DQ r y) :
    Frame (workB N) l x ∧ Frame (workQ N) r y ∧ base x = base l ∧ base y = base r := by
  have el := Core.Exec.run_all (fun _ _ _ _ st => st) (bin_total h) x hl
  have er := Core.Exec.run_all (fun _ _ _ _ st => st) (four_total h) y hr
  subst x y
  refine ⟨?_,?_,?_,?_⟩
  · intro a out
    rw [afterB]
    split
    · exact (field_frame vl out prev (List.Mem.tail _ (List.Mem.head _))
        (l.mem.write64 (slot l (cost l)) (candidate l)) (parent l)).trans
        (field_frame vl out cost (List.Mem.head _) l.mem (candidate l))
    · rfl
  · intro a out
    rw [afterQ]
    split
    · exact field_frame vr out table (List.Mem.head _) r.mem (update r)
    · rfl
  · unfold afterB; split <;> rfl
  · unfold afterQ; split <;> rfl

theorem Frame.push {pc : W} (before : Frame work s x)
    (valid : Rel.ScratchRange.Valid work io s) (sub : ∀ a ∈ slots N, a ∈ work)
    (baseEq : base x = base s) (sz : size x = N+1) (eff : Push.Effect x u pc) :
    Frame work s u := by
  intro a out
  refine (eff.frame a ?_).trans (before a out)
  intro k lo hi b hb eq
  rw [sz] at hi
  unfold addr at eq
  rw [baseEq] at eq
  have bound : (base s).toNat + 8 + 8*(N+1) ≤ 2^64 :=
    valid.1 _ (sub _ (List.Mem.head _))
  obtain ⟨w,hw,inW⟩ := covers bound lo hi hb
  apply out
  rw [eq]
  exact ⟨w,sub w hw,inW⟩

-- A heap repair may permute the entire heap but cannot destroy the new record.
theorem keep_record {pc a : W} (disj : Outside s N a)
    (baseEq : base x = base s) (sz : size x = N+1) (eff : Push.Effect x u pc) :
    u.mem.read64 a = x.mem.read64 a := by
  have byte (i : W) (hi : i < 8) : u.mem.read8 (a+i) = x.mem.read8 (a+i) := by
    apply eff.frame
    intro k _ hk b hb eq
    rw [sz] at hk
    unfold addr at eq
    rw [baseEq] at eq
    exact disj k hk b i hb hi eq.symm
  unfold Memory.read64
  rw [byte 0#64 (by decide),byte 1#64 (by decide),byte 2#64 (by decide),byte 3#64 (by decide),
      byte 4#64 (by decide),byte 5#64 (by decide),byte 6#64 (by decide),byte 7#64 (by decide)]

structure Result (l r u v : State) (N : Nat) : Prop where
  left : Frame (workB N) l u
  right : Frame (workQ N) r v
  heaps : Quad.Same (N+1) (model u) (model v)
  costL : u.mem.read64 (slot l (cost l)) = candidate l
  parentL : u.mem.read64 (slot l (prev l)) = parent l
  costR : Pop.w32 (v.mem.read64 (slot r (table r))) = candidate l
  parentR : (Quad.high (v.mem.read64 (slot r (table r)))).zeroExtend 64 = parent l
  nextL : u.pc = 0x225a80
  nextR : v.pc = 0x225a58

theorem insert_scratch (h : Entry l r) (room : Space l r N) (lt : improve l)
    (rel : Quad.Same N (model l) (model r))
    (vl : Rel.ScratchRange.Valid (workB N) io l) (vr : Rel.ScratchRange.Valid (workQ N) io r)
    (hl : Rel.Run rust DB l x) (hr : Rel.Run packed DQ r y)
    (pl : Rel.Run Push.left Push.DB x u) (pr : Rel.Run Push.right Push.DQ y v) :
    Result l r u v N := by
  obtain ⟨agree,_,_,push⟩ := insert_after_relax h room lt rel hl hr
  obtain ⟨eu,ev,same⟩ := push u v pl pr
  obtain ⟨fl,fr,bl,br⟩ := frames h vl vr hl hr
  obtain ⟨eq,yes⟩ := agree
  rw [ite_eq_left lt] at yes
  obtain ⟨_,_,_,_,_,inc,cl,al,cr,ar⟩ := yes
  have sx : size x = N+1 := (congrArg BitVec.toNat inc).trans room.lroom.inc
  have sy : size y = N+1 := (congrArg BitVec.toNat eq.symm).trans sx
  have q := keep_record room.packed br sy ev
  refine ⟨fl.push vl (fun _ ha => List.Mem.tail _ (List.Mem.tail _ ha)) bl sx eu,
    fr.push vr (fun _ ha => List.Mem.tail _ ha) br sy ev,same,
    (keep_record room.cost bl sx eu).trans cl,(keep_record room.prev bl sx eu).trans al,
    ?_,?_,eu.next,ev.next⟩
  · rw [q]; exact cr
  · rw [q]; exact ar

theorem Result.protected_bytes (res : Result l r u v N)
    (vl : Rel.ScratchRange.Valid (workB N) io l) (vr : Rel.ScratchRange.Valid (workQ N) io r)
    (a : W) (il : io l a) (ir : io r a) (eq : l.mem.read8 a = r.mem.read8 a) :
    u.mem.read8 a = v.mem.read8 a := by
  rw [res.left a (vl.2 a il),res.right a (vr.2 a ir),eq]

theorem skip_scratch (h : Entry l r) (no : ¬ improve l)
    (hl : Rel.Run rust DB l x) (hr : Rel.Run packed DQ r y) :
    x.pc = 0x2259d8 ∧ y.pc = 0x225a58 ∧ n x = n l ∧ x.mem = l.mem ∧ y.mem = r.mem := by
  have e := (relax_equiv h hl hr).2
  rw [ite_eq_right no] at e
  exact e

#print axioms insert_scratch
#print axioms Result.protected_bytes
#print axioms skip_scratch
end London.Relax
