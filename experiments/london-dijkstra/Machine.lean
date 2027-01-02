import Select
import NoCompiler.ISA.AArch64.Rel.SoundStep
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Rel.Spec

namespace London.QuadISA
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
abbrev W := BitVec 64
def D : Dom := [(0x2258b8,36), (0x225a64,12)]
def code4 : Code := ⟨0x2258b8, #[0xeb01005f#32, 0x9a8b256b#32, 0x9a813041#32,
  0xeb03009f#32, 0x9a8c258c#32, 0x9a833083#32,
  0xeb01007f#32, 0x9a8b318b#32, 0x9a813061#32]⟩

def code2 : Code := ⟨0x225a64, #[0xeb01005f#32, 0x9a8b256b#32, 0x9a813041#32]⟩

def S (s : State) (pc : W) (f : PState) (a b c d i j : W) : State :=
  { s with pc, pstate := f, status := .Running
           regs := ⟨fun r => if r = 1 then a else if r = 2 then b else
             if r = 3 then c else if r = 4 then d else if r = 11 then i else
             if r = 12 then j else s.regs.read r⟩ }

def cmp (x y : W) := (AddWithCarry64 x (~~~(y <<< 0)) true).2
def Go (code : Code) (u v : State) : Prop :=
  ∀ Q, Exec code NoCompiler.Perm.top D Q v → Exec code NoCompiler.Perm.top D Q u

theorem Go.trans {code : Code} {u v w : State} (h : Go code u v) (k : Go code v w) :
    Go code u w := fun Q hq => h Q (k Q hq)

theorem single {code : Code} {u v : State} (i : Instr)
    (hd : D.mem u.pc) (hu : u.status = .Running) (hv : v.status = .Running)
    (hi : instrAt code u.pc = some i) (hok : InstrOk NoCompiler.Perm.top i u)
    (he : exec i u = v) : Go code u v := by
  subst v
  intro Q h
  refine Core.Reach.step ⟨hd,hu⟩ ⟨_, Step.exec hu hi hok hv⟩ ?_
  intro t ht
  rw [(Step.upstream hi hok ht).1]
  exact h

variable {s : State} {pc a b c d i j v : W} {f : PState}

theorem put1 :
    (S s pc f a b c d i j).writeReg64 (.gpr 1) v = S s pc f v b c d i j := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put3 :
    (S s pc f a b c d i j).writeReg64 (.gpr 3) v = S s pc f a b v d i j := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put11 :
    (S s pc f a b c d i j).writeReg64 (.gpr 11) v = S s pc f a b c d v j := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put12 :
    (S s pc f a b c d i j).writeReg64 (.gpr 12) v = S s pc f a b c d i v := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem cs (x y : W) : ConditionHolds .CS (cmp x y) = !decide (x < y) := by
  simp only [cmp, ConditionHolds, BitVec.shiftLeft_zero]
  exact (Rel.sub_flags x y).2.2.1
theorem cc (x y : W) : ConditionHolds .CC (cmp x y) = decide (x < y) := by
  change (!ConditionHolds .CS (cmp x y)) = _
  rw [cs, Bool.not_not]

theorem step0 : Go code4 (S s 0x2258b8 f a b c d i j)
    (S s 0x2258bc (cmp b a) a b c d i j) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 1) .LSL 0)
    (by change D.mem 0x2258b8; decide) rfl rfl
    (by change instrAt code4 0x2258b8 = _; decide +kernel) trivial ?_
  rfl

theorem step1 : Go code4 (S s 0x2258bc f a b c d i j)
    (S s 0x2258c0 f a b c d (if ConditionHolds .CS f then i else i + 1) j) := by
  refine single (.condSelect .W64 .CSINC (.gpr 11) (.gpr 11) (.gpr 11) .CS)
    (by change D.mem 0x2258bc; decide) rfl rfl
    (by change instrAt code4 0x2258bc = _; decide +kernel) trivial ?_
  change ((S s 0x2258bc f a b c d i j).writeReg64 (.gpr 11) (if ConditionHolds .CS f then i else i + 1)).advancePC = _
  simp only [put11]
  rfl

theorem step2 : Go code4 (S s 0x2258c0 f a b c d i j)
    (S s 0x2258c4 f (if ConditionHolds .CC f then b else a) b c d i j) := by
  refine single (.condSelect .W64 .CSEL (.gpr 1) (.gpr 2) (.gpr 1) .CC)
    (by change D.mem 0x2258c0; decide) rfl rfl
    (by change instrAt code4 0x2258c0 = _; decide +kernel) trivial ?_
  change ((S s 0x2258c0 f a b c d i j).writeReg64 (.gpr 1) (if ConditionHolds .CC f then b else a)).advancePC = _
  simp only [put1]
  rfl

theorem step3 : Go code4 (S s 0x2258c4 f a b c d i j)
    (S s 0x2258c8 (cmp d c) a b c d i j) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0)
    (by change D.mem 0x2258c4; decide) rfl rfl
    (by change instrAt code4 0x2258c4 = _; decide +kernel) trivial ?_
  rfl

theorem step4 : Go code4 (S s 0x2258c8 f a b c d i j)
    (S s 0x2258cc f a b c d i (if ConditionHolds .CS f then j else j + 1)) := by
  refine single (.condSelect .W64 .CSINC (.gpr 12) (.gpr 12) (.gpr 12) .CS)
    (by change D.mem 0x2258c8; decide) rfl rfl
    (by change instrAt code4 0x2258c8 = _; decide +kernel) trivial ?_
  change ((S s 0x2258c8 f a b c d i j).writeReg64 (.gpr 12) (if ConditionHolds .CS f then j else j + 1)).advancePC = _
  simp only [put12]
  rfl

theorem step5 : Go code4 (S s 0x2258cc f a b c d i j)
    (S s 0x2258d0 f a b (if ConditionHolds .CC f then d else c) d i j) := by
  refine single (.condSelect .W64 .CSEL (.gpr 3) (.gpr 4) (.gpr 3) .CC)
    (by change D.mem 0x2258cc; decide) rfl rfl
    (by change instrAt code4 0x2258cc = _; decide +kernel) trivial ?_
  change ((S s 0x2258cc f a b c d i j).writeReg64 (.gpr 3) (if ConditionHolds .CC f then d else c)).advancePC = _
  simp only [put3]
  rfl

theorem step6 : Go code4 (S s 0x2258d0 f a b c d i j)
    (S s 0x2258d4 (cmp c a) a b c d i j) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 1) .LSL 0)
    (by change D.mem 0x2258d0; decide) rfl rfl
    (by change instrAt code4 0x2258d0 = _; decide +kernel) trivial ?_
  rfl

theorem step7 : Go code4 (S s 0x2258d4 f a b c d i j)
    (S s 0x2258d8 f a b c d (if ConditionHolds .CC f then j else i) j) := by
  refine single (.condSelect .W64 .CSEL (.gpr 11) (.gpr 12) (.gpr 11) .CC)
    (by change D.mem 0x2258d4; decide) rfl rfl
    (by change instrAt code4 0x2258d4 = _; decide +kernel) trivial ?_
  change ((S s 0x2258d4 f a b c d i j).writeReg64 (.gpr 11) (if ConditionHolds .CC f then j else i)).advancePC = _
  simp only [put11]
  rfl

theorem step8 : Go code4 (S s 0x2258d8 f a b c d i j)
    (S s 0x2258dc f (if ConditionHolds .CC f then c else a) b c d i j) := by
  refine single (.condSelect .W64 .CSEL (.gpr 1) (.gpr 3) (.gpr 1) .CC)
    (by change D.mem 0x2258d8; decide) rfl rfl
    (by change instrAt code4 0x2258d8 = _; decide +kernel) trivial ?_
  change ((S s 0x2258d8 f a b c d i j).writeReg64 (.gpr 1) (if ConditionHolds .CC f then c else a)).advancePC = _
  simp only [put1]
  rfl

def winner (x y : W) := if y < x then y else x
def index (base x y : W) := if y < x then base + 1 else base

theorem tournament (s : State) (f : PState) (a b c d i j : W) :
    Go code4 (S s 0x2258b8 f a b c d i j)
      (S s 0x2258dc (cmp (winner c d) (winner a b))
        (winner (winner a b) (winner c d)) b (winner c d) d
        (if winner c d < winner a b then index j c d else index i a b)
        (index j c d)) := by
  have h := ((((((((step0 (s:=s) (f:=f) (a:=a) (b:=b) (c:=c) (d:=d) (i:=i) (j:=j)).trans
    step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8
  have inv (x y : W) : ((!decide (x < y)) = true) = (¬ x < y) := by by_cases h : x < y <;> simp [h]
  simp only [cc,cs,inv,decide_eq_true_eq,ite_not] at h
  exact h

def result (s : State) (a b c d i j : W) :=
  S s 0x2258dc (cmp (winner c d) (winner a b))
    (winner (winner a b) (winner c d)) b (winner c d) d
    (if winner c d < winner a b then index j c d else index i a b)
    (index j c d)

theorem selector_total :
    Exec code4 NoCompiler.Perm.top D (· = result s a b c d i j)
      (S s 0x2258b8 f a b c d i j) := by
  have out : ¬ D.mem 0x2258dc := by decide
  exact tournament s f a b c d i j _ (.done ⟨fun h => out h.1,rfl⟩)

abbrev keys (m : Nat → W) : Quad.Mem := fun k => (m k).toNat

theorem pick_pair (m : Nat → W) (k : Nat) :
    winner (m k) (m (k+1)) = m (Quad.pick (keys m) k (k+1)) ∧
    index (BitVec.ofNat 64 k) (m k) (m (k+1)) =
      BitVec.ofNat 64 (Quad.pick (keys m) k (k+1)) := by
  simp only [winner,index,Quad.pick,keys,BitVec.lt_def]
  split <;> constructor <;> first | rfl | simp [BitVec.ofNat_add]

-- At the entry the two load pairs have already populated x1 through x4.
theorem selector_refines (m : Nat → W) (n k : Nat) (hk : 1 ≤ k)
    (full : 4*k ≤ n) (bound : n+1 < 2^64) {t : State}
    (run : Rel.Run code4 D
      (S s 0x2258b8 f (m (4*k-2)) (m (4*k-2+1)) (m (4*k)) (m (4*k+1))
        (BitVec.ofNat 64 (4*k-2)) (BitVec.ofNat 64 (4*k))) t) :
    t.pc = 0x2258dc ∧ t.mem = s.mem ∧
    (t.regs.read 11).toNat = Quad.select4 (keys m) n k ∧
    t.regs.read 1 = m (Quad.select4 (keys m) n k) := by
  have eq := Core.Exec.run_all (fun _ _ _ _ st => st) selector_total t run
  subst t
  have lim : Quad.select4 (keys m) n k < 2^64 := by
    have h := (Quad.select4_spec (keys m) n k hk (by omega)).1
    unfold Quad.Child at h
    omega
  have idx : (BitVec.ofNat 64 (Quad.select4 (keys m) n k)).toNat =
      Quad.select4 (keys m) n k := Nat.mod_eq_of_lt lim
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [← idx]
    apply congrArg BitVec.toNat
    change (if winner (m (4*k)) (m (4*k+1)) < winner (m (4*k-2)) (m (4*k-2+1))
      then index _ _ _ else index _ _ _) = _
    simp only [(pick_pair m (4*k)).1,(pick_pair m (4*k)).2,
      (pick_pair m (4*k-2)).1,(pick_pair m (4*k-2)).2]
    simp only [Quad.select4,show ¬4*k > n by omega,↓reduceIte,Quad.pick,keys,BitVec.lt_def]
    repeat' first | rfl | split
  · change winner (winner (m (4*k-2)) (m (4*k-2+1))) (winner (m (4*k)) (m (4*k+1))) = _
    rw [(pick_pair m (4*k)).1,(pick_pair m (4*k-2)).1]
    simp only [Quad.select4,show ¬4*k > n by omega,↓reduceIte,winner,Quad.pick,keys,BitVec.lt_def]
    repeat' first | rfl | split

theorem short0 : Go code2 (S s 0x225a64 f a b c d i j)
    (S s 0x225a68 (cmp b a) a b c d i j) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 1) .LSL 0)
    (by change D.mem 0x225a64; decide) rfl rfl
    (by change instrAt code2 0x225a64 = _; decide +kernel) trivial ?_
  rfl

theorem short1 : Go code2 (S s 0x225a68 f a b c d i j)
    (S s 0x225a6c f a b c d (if ConditionHolds .CS f then i else i + 1) j) := by
  refine single (.condSelect .W64 .CSINC (.gpr 11) (.gpr 11) (.gpr 11) .CS)
    (by change D.mem 0x225a68; decide) rfl rfl
    (by change instrAt code2 0x225a68 = _; decide +kernel) trivial ?_
  change ((S s 0x225a68 f a b c d i j).writeReg64 (.gpr 11) (if ConditionHolds .CS f then i else i + 1)).advancePC = _
  simp only [put11]
  rfl

theorem short2 : Go code2 (S s 0x225a6c f a b c d i j)
    (S s 0x225a70 f (if ConditionHolds .CC f then b else a) b c d i j) := by
  refine single (.condSelect .W64 .CSEL (.gpr 1) (.gpr 2) (.gpr 1) .CC)
    (by change D.mem 0x225a6c; decide) rfl rfl
    (by change instrAt code2 0x225a6c = _; decide +kernel) trivial ?_
  change ((S s 0x225a6c f a b c d i j).writeReg64 (.gpr 1) (if ConditionHolds .CC f then b else a)).advancePC = _
  simp only [put1]
  rfl

theorem short_total :
    Exec code2 NoCompiler.Perm.top D
      (· = S s 0x225a70 (cmp b a) (winner a b) b c d (index i a b) j)
      (S s 0x225a64 f a b c d i j) := by
  have h := ((short0 (s:=s) (f:=f) (a:=a) (b:=b) (c:=c) (d:=d) (i:=i) (j:=j)).trans
    short1).trans short2
  have inv (x y : W) : ((!decide (x < y)) = true) = (¬ x < y) := by by_cases h : x < y <;> simp [h]
  simp only [cc,cs,inv,decide_eq_true_eq,ite_not] at h
  have out : ¬ D.mem 0x225a70 := by decide
  exact h _ (.done ⟨fun h => out h.1,rfl⟩)

theorem short_refines (m : Nat → W) (n k : Nat) (hk : 1 ≤ k)
    (more : 4*k-2 ≤ n) (short : n < 4*k) (bound : n+1 < 2^64) {t : State}
    (run : Rel.Run code2 D
      (S s 0x225a64 f (m (4*k-2)) (m (4*k-2+1)) c d (BitVec.ofNat 64 (4*k-2)) j) t) :
    t.pc = 0x225a70 ∧ t.mem = s.mem ∧
    (t.regs.read 11).toNat = Quad.select4 (keys m) n k ∧
    t.regs.read 1 = m (Quad.select4 (keys m) n k) := by
  have eq := Core.Exec.run_all (fun _ _ _ _ st => st) short_total t run
  subst t
  have lim : Quad.select4 (keys m) n k < 2^64 := by
    have h := (Quad.select4_spec (keys m) n k hk more).1
    unfold Quad.Child at h
    omega
  simp only [Quad.select4,short,↓reduceIte] at lim ⊢
  refine ⟨rfl,rfl,?_,(pick_pair m (4*k-2)).1⟩
  change (index (BitVec.ofNat 64 (4*k-2)) (m (4*k-2)) (m (4*k-2+1))).toNat = _
  rw [(pick_pair m (4*k-2)).2]
  exact Nat.mod_eq_of_lt lim

#print axioms selector_total
#print axioms selector_refines
#print axioms short_total
#print axioms short_refines
end London.QuadISA
