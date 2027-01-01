import CSRSteps
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {s l r : State} {z x y a b d : W} {f : PState}

abbrev offset (s : State) (x : W) := x + (nodes s + 5)
abbrev word (s : State) (x : W) := s.mem.read64 (loc s (offset s x))

structure Valid (s : State) (x : W) : Prop where
  bound : offset s x ≤ limit s
  rd : s.mem.canRead (loc s (offset s x)) 8 = true
  valid : Pop.w32 (word s x) < nodes s

def readB (s : State) (z x y d : W) :=
  E s 0x225a04 (cmp (Pop.w32 (word s x)) (nodes s)) z x y (word s x) (Pop.w32 (word s x)) d
def readQ (s : State) (x y d : W) :=
  E s 0x2259fc (cmp (Pop.w32 (word s x)) (nodes s)) (nodes s+5) (x+1) y
    (word s x) (Pop.w32 (word s x)) d

theorem loadB (h : Valid s x) :
    Steps DB rust (E s 0x2259e4 f z x y a b d) (readB s z x y d) := by
  apply Steps.trans (B9e4.trans (B9e8.trans (B9ec.trans B9f0)))
  have le : x + (nodes s + 5) ≤ limit s := h.bound
  simp only [higher,le,not_true,↓reduceIte]
  apply Steps.trans ((B9f4 h.rd).trans (B9f8.trans (B9fc.trans Ba00)))
  have lt : Pop.w32 (s.mem.read64 (loc s (offset s x))) < nodes s := h.valid
  simp only [carry,lt,not_true,↓reduceIte]
  exact fun _ h => h

theorem loadQ (h : Valid s x) :
    Steps DQ packed (E s 0x2259dc f (nodes s+5) x y a b d) (readQ s x y d) := by
  apply Steps.trans (Q9dc.trans (Q9e0.trans Q9e4))
  have le : x + (nodes s + 5) ≤ limit s := h.bound
  simp only [higher,le,not_true,↓reduceIte]
  apply Steps.trans ((Q9e8 h.rd).trans (Q9ec.trans (Q9f0.trans (Q9f4.trans Q9f8))))
  have lt : Pop.w32 (s.mem.read64 (loc s (offset s x))) < nodes s := h.valid
  simp only [carry,lt,not_true,↓reduceIte]
  exact fun _ h => h

def Cursor (x y : W) (u v : State) :=
  u.pc = 0x225a04 ∧ v.pc = 0x2259fc ∧ count u = count v ∧
  u.regs.read 11 = v.regs.read 11 ∧ u.regs.read 8 = x ∧ v.regs.read 8 = x+1 ∧
  u.regs.read 9 = y ∧ v.regs.read 9 = y

theorem cursor {d' : W} (eq : word l x = word r x) :
    Cursor x y (readB l z x y d) (readQ r x y d') := by
  exact ⟨rfl,rfl,eq,congrArg Pop.w32 eq,rfl,rfl,rfl,rfl⟩

theorem edge_total {g : PState} {a' b' d' : W} (hl : Valid l x) (hr : Valid r x) :
    Exec rust NoCompiler.Perm.top DB (· = readB l z x y d) (E l 0x2259e4 f z x y a b d) ∧
    Exec packed NoCompiler.Perm.top DQ (· = readQ r x y d') (E r 0x2259dc g (nodes r+5) x y a' b' d') := by
  have ol : ¬ DB.mem 0x225a04 := by decide
  have orr : ¬ DQ.mem 0x2259fc := by decide
  exact ⟨loadB hl _ (.done ⟨fun p => ol p.1,rfl⟩),loadQ hr _ (.done ⟨fun p => orr p.1,rfl⟩)⟩

theorem edge_equiv {g : PState} {a' b' d' : W} {u v : State}
    (hl : Valid l x) (hr : Valid r x) (eq : word l x = word r x)
    (rl : Rel.Run rust DB (E l 0x2259e4 f z x y a b d) u)
    (rr : Rel.Run packed DQ (E r 0x2259dc g (nodes r+5) x y a' b' d') v) :
    Cursor x y u v := by
  have total := edge_total (z:=z) (a:=a) (b:=b) (d:=d) (f:=f) (g:=g) (y:=y) (a':=a') (b':=b') (d':=d') hl hr
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) total.1 u rl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) total.2 v rr
  subst u v
  exact cursor eq

abbrev startAt (s : State) (i : W) := s.mem.read64 (loc s i)
structure Row (s : State) (i : W) : Prop where
  first : s.mem.canRead (loc s i) 8 = true
  last : s.mem.canRead (loc s (i+1)) 8 = true
  edge : startAt s i < startAt s (i+1) → Valid s (startAt s i)

theorem adjacent (s : State) (i : W) : loc s i + 8 = loc s (i+1) := by
  unfold loc
  generalize input s = base
  bv_omega

def rowB (s : State) (i z a b d : W) :=
  let x := startAt s i
  let y := startAt s (i+1)
  if x < y then readB s z x y d else E s 0x225870 (cmp x y) z x y a b d

def rowQ (s : State) (i b : W) :=
  let x := startAt s i
  let y := startAt s (i+1)
  let ptr := s.mem.read64 (frameSlot s)
  if x < y then readQ s x y ptr else E s 0x225870 (cmp x y) (nodes s+5) x y (loc s i) b ptr

theorem row_total {i z' a' b' d' : W} {g : PState} (hl : Row l i) (hr : Row r i)
    (ptr : r.mem.canRead (frameSlot r) 8 = true) :
    Exec rust NoCompiler.Perm.top DB (· = rowB l i z a b d) (E l 0x2259c4 f z i (i+1) a b d) ∧
    Exec packed NoCompiler.Perm.top DQ (· = rowQ r i b') (E r 0x2259c4 g z' i (i+1) a' b' d') := by
  constructor
  · apply (B9c4 hl.first).trans ((B9c8 hl.last).trans (B9cc.trans B9d0)) _
    by_cases more : startAt l i < startAt l (i+1)
    · have out : ¬ DB.mem 0x225a04 := by decide
      simp only [startAt] at more
      simp only [cc,more,decide_true,↓reduceIte]
      apply loadB (hl.edge more) _
      exact .done ⟨fun p => out p.1,by simp only [rowB,startAt,more,↓reduceIte]⟩
    · have out : ¬ DB.mem 0x225870 := by decide
      simp only [startAt] at more
      simp only [cc,more,decide_false,Bool.false_eq_true,↓reduceIte]
      apply B9d4 _
      exact .done ⟨fun p => out p.1,by simp only [rowB,startAt,more,↓reduceIte]⟩
  · apply Q9c4 _
    have zero : loc r i + 0 = loc r i := by simp
    apply Q9c8 (by rw [zero]; exact hr.first) (by rw [zero,adjacent]; exact hr.last) _
    rw [zero,adjacent]
    apply (Q9cc ptr).trans (Q9d0.trans (Q9d4.trans Q9d8)) _
    by_cases more : startAt r i < startAt r (i+1)
    · have out : ¬ DQ.mem 0x2259fc := by decide
      simp only [startAt] at more
      simp only [carry,more,not_true,↓reduceIte]
      apply loadQ (hr.edge more) _
      exact .done ⟨fun p => out p.1,by simp only [rowQ,startAt,more,↓reduceIte]⟩
    · have out : ¬ DQ.mem 0x225870 := by decide
      simp only [startAt] at more
      simp only [carry,more,not_false_eq_true,↓reduceIte]
      exact .done ⟨fun p => out p.1,by simp only [rowQ,startAt,more,↓reduceIte]⟩

theorem row_equiv {i z' a' b' d' : W} {g : PState} {u v : State}
    (hl : Row l i) (hr : Row r i) (ptr : r.mem.canRead (frameSlot r) 8 = true)
    (first : startAt l i = startAt r i) (last : startAt l (i+1) = startAt r (i+1))
    (same : startAt l i < startAt l (i+1) → word l (startAt l i) = word r (startAt l i))
    (rl : Rel.Run rust DB (E l 0x2259c4 f z i (i+1) a b d) u)
    (rr : Rel.Run packed DQ (E r 0x2259c4 g z' i (i+1) a' b' d') v) :
    if startAt l i < startAt l (i+1) then Cursor (startAt l i) (startAt l (i+1)) u v
    else u.pc = 0x225870 ∧ v.pc = 0x225870 := by
  have total := row_total (z:=z) (a:=a) (b:=b) (d:=d) (f:=f) (g:=g) (z':=z')
    (a':=a') (b':=b') (d':=d') hl hr ptr
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) total.1 u rl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) total.2 v rr
  subst u v
  simp only [rowB,rowQ,← first,← last]
  split
  next more => exact cursor (same more)
  next => exact ⟨rfl,rfl⟩

theorem equal (x y : W) : (ConditionHolds .EQ (cmp x y) = true) = (x = y) := by
  change ((cmp x y).z = true) = _
  simp only [cmp,BitVec.shiftLeft_zero,(Rel.sub_flags x y).2.1,beq_iff_eq]

def advanceB (s : State) (z x y a b d : W) :=
  E s (if x+1 = y then 0x225870 else 0x2259e4) (cmp (x+1) y) z (x+1) y a b d

def advanceQ (s : State) (z x y a b d : W) :=
  E s (if x+1 < y then 0x2259dc else 0x225870) (cmp (x+1) y) z (x+1) y a b d

theorem advance_total {g : PState} {pc z' a' b' d' : W} (path : pc = 0x225a80 ∨ pc = 0x2259d8) :
    Exec rust NoCompiler.Perm.top nextB (· = advanceB l z x y a b d) (E l pc f z x y a b d) ∧
    Exec packed NoCompiler.Perm.top nextQ (· = advanceQ r z' x y a' b' d') (E r 0x225a58 g z' (x+1) y a' b' d') := by
  constructor
  · have step : Exec rust NoCompiler.Perm.top nextB (· = advanceB l z x y a b d)
        (E l 0x2259d8 f z x y a b d) := by
      apply B9d8.trans (B9dc.trans B9e0) _
      simp only [equal,advanceB]
      split
      · exact .done ⟨fun p => (by decide : ¬ nextB.mem 0x225870) p.1,rfl⟩
      · exact .done ⟨fun p => (by decide : ¬ nextB.mem 0x2259e4) p.1,rfl⟩
    rcases path with e | e <;> subst pc
    · exact Ba80 _ step
    · exact step
  · apply Qa58.trans Qa5c _
    simp only [cc,decide_eq_true_eq,advanceQ]
    split
    · exact .done ⟨fun p => (by decide : ¬ nextQ.mem 0x2259dc) p.1,rfl⟩
    · exact Qa60 _ (.done ⟨fun p => (by decide : ¬ nextQ.mem 0x225870) p.1,rfl⟩)

theorem advance_equiv {g : PState} {pc z' a' b' d' : W} {u v : State}
    (path : pc = 0x225a80 ∨ pc = 0x2259d8) (more : x < y)
    (rl : Rel.Run rust nextB (E l pc f z x y a b d) u)
    (rr : Rel.Run packed nextQ (E r 0x225a58 g z' (x+1) y a' b' d') v) :
    u.regs.read 8 = x+1 ∧ v.regs.read 8 = x+1 ∧
      if x+1 = y then u.pc = 0x225870 ∧ v.pc = 0x225870
      else u.pc = 0x2259e4 ∧ v.pc = 0x2259dc := by
  have total := advance_total (l:=l) (r:=r) (z:=z) (x:=x) (y:=y) (a:=a) (b:=b) (d:=d)
    (f:=f) (g:=g) (z':=z') (a':=a') (b':=b') (d':=d') path
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) total.1 u rl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) total.2 v rr
  subst u v
  refine ⟨rfl,rfl,?_⟩
  unfold advanceB advanceQ
  by_cases last : x+1 = y
  · simp only [last,BitVec.lt_irrefl,↓reduceIte]; exact ⟨rfl,rfl⟩
  · have lt : x+1 < y := by bv_omega
    simp only [last,lt,↓reduceIte]
    exact ⟨rfl,rfl⟩

#print axioms edge_total
#print axioms edge_equiv
#print axioms row_total
#print axioms row_equiv
#print axioms advance_total
#print axioms advance_equiv
end London.CSR
