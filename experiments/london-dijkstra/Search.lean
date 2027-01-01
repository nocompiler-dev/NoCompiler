import Select

namespace London.Quad
abbrev Node := BitVec 32
abbrev W := BitVec 64
abbrev Record := Node × Node -- distance, predecessor
abbrev Graph := Node → List (Node × Node) -- neighbor, weight

def pack (d p : Node) : W := d.zeroExtend 64 ||| (p.zeroExtend 64 <<< 32)
def low (z : W) : Node := z.truncate 32
def high (z : W) : Node := (z >>> 32).truncate 32

theorem unpack (d p : Node) : (low (pack d p),high (pack d p)) = (d,p) := by
  apply Prod.ext <;> apply BitVec.eq_of_getElem_eq <;> intro i hi <;> simp [low,high,pack,BitVec.truncate,BitVec.zeroExtend,hi]
  simp [show 32+i < 64 by omega,show ¬32+i < 32 by omega,show i < 64 by omega]

theorem improve (dv : W) (old p : Node) (lt : dv < old.zeroExtend 64) :
    (dv ||| (p.zeroExtend 64 <<< 32)) = pack (low dv) p ∧
    (low dv).zeroExtend 64 = dv := by
  unfold pack
  have e : (low dv).zeroExtend 64 = dv := by
    apply BitVec.eq_of_toNat_eq
    simp [low,BitVec.zeroExtend,BitVec.truncate,BitVec.lt_def] at *
    omega
  exact ⟨by rw [e],e⟩

theorem trace_word (d p u : Node) :
    ((pack d p &&& 0xffffffff00000000) ||| u.zeroExtend 64) = pack u p := by
  unfold pack
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [show (0xffffffff00000000 : W) = ((~~~(0#64)) <<< 32) by decide]
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_not]
  by_cases h : i < 32
  · simp [BitVec.zeroExtend,h]
  · simp [BitVec.zeroExtend,h,BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

structure Engine (α : Type) where
  layout : Layout
  sift : Mem → Nat → Nat → Nat → Mem
  read : α → Record
  write : W → Node → α
  event : α → Node → W

def original : Engine Record := ⟨binary,sift2,id,fun d p => (low d,p),
  fun r u => pack u r.2⟩
def candidate : Engine W := ⟨quad,sift4,fun z => (low z,high z),
  fun d p => d ||| (p.zeroExtend 64 <<< 32),
  fun z u => (z &&& 0xffffffff00000000) ||| u.zeroExtend 64⟩

structure State (α : Type) where
  size : Nat
  heap : Mem
  table : Node → α

def encode (t : Node → Record) := fun i => pack (t i).1 (t i).2

def relax {α} (e : Engine α) (u du : Node) (s : State α) (edge : Node × Node) : State α :=
  let v := edge.1
  let dv : W := du.zeroExtend 64 + edge.2.zeroExtend 64
  if dv < (e.read (s.table v)).1.zeroExtend 64 then
    ⟨s.size+1, rise e.layout s.heap (s.size+1) (pack v (low dv)).toNat,
      fun k => if k = v then e.write dv u else s.table k⟩
  else s

def Related (s : State Record) (t : State W) :=
  s.size = t.size ∧ Same s.size s.heap t.heap ∧ t.table = encode s.table

theorem relax_same {s t} (h : Related s t) (u du : Node) (edge : Node × Node) :
    Related (relax original u du s edge) (relax candidate u du t edge) := by
  rcases s with ⟨n,a,f⟩
  rcases t with ⟨m,b,g⟩
  obtain ⟨rfl,hs,rfl⟩ := h
  simp only [relax,original,candidate,id,encode,unpack]
  split <;> rename_i hcond <;> simp only [hcond, ↓reduceIte]
  · refine ⟨rfl,insert_same hs _,?_⟩
    funext k
    simp only [encode]
    split
    · exact (improve _ _ u hcond).1
    · rfl
  · exact ⟨rfl,hs,rfl⟩

theorem edges_same {s t} (h : Related s t) (u du : Node) (edges : List (Node × Node)) :
    Related (edges.foldl (relax original u du) s) (edges.foldl (relax candidate u du) t) := by
  induction edges generalizing s t with
  | nil => exact h
  | cons edge edges ih => exact ih (relax_same h u du edge)

-- Fuel counts heap pops, including stale entries. No elapsed times are observed.
inductive Exit where | exhausted | empty | target
structure Output where
  reason : Exit
  table : Node → Record
  events : List W

def search {α} (e : Engine α) (g : Graph) (dst : Node) :
    Nat → State α → List W → Output
  | 0,s,log => ⟨.exhausted, e.read ∘ s.table, log⟩
  | fuel+1,s,log =>
    match s.size with
    | 0 => ⟨.empty, e.read ∘ s.table, log⟩
    | n+1 =>
      let key := BitVec.ofNat 64 (s.heap 1)
      let u := low key
      let du := high key
      let recd := e.read (s.table u)
      let next : State α := ⟨n,e.sift s.heap n 1 (s.heap (n+1)),s.table⟩
      if recd.1 ≠ du then search e g dst fuel next log
      else
        let log' := e.event (s.table u) u :: log
        if u = dst then ⟨.target,e.read ∘ s.table,log'⟩
        else search e g dst fuel ((g u).foldl (relax e u du) next) log'

theorem read_encode (f : Node → Record) (k : Node) :
    candidate.read (encode f k) = f k := by simp [candidate,encode,unpack]

theorem event_encode (f : Node → Record) (k : Node) :
    candidate.event (encode f k) k = original.event (f k) k :=
  trace_word (f k).1 (f k).2 k

theorem search_same (g : Graph) (dst : Node) (fuel : Nat) (log : List W)
    {s t} (h : Related s t) :
    search original g dst fuel s log = search candidate g dst fuel t log := by
  induction fuel generalizing s t log with
  | zero =>
    simp only [search,h.2.2]
    have e : candidate.read ∘ encode s.table = original.read ∘ s.table :=
      funext (read_encode s.table)
    rw [e]
  | succ fuel ih =>
    rcases s with ⟨n,a,f⟩
    rcases t with ⟨m,b,g'⟩
    obtain ⟨rfl,hs,rfl⟩ := h
    have e : candidate.read ∘ encode f = original.read ∘ f := funext (read_encode f)
    cases n with
    | zero => simp only [search,e]
    | succ n =>
      obtain ⟨eq,rest⟩ := extract_same hs
      change a 1 = b 1 at eq
      have next : Related ⟨n,original.sift a n 1 (a (n+1)),f⟩
          ⟨n,candidate.sift b n 1 (b (n+1)),encode f⟩ := ⟨rfl,rest,rfl⟩
      simp only [search,eq,read_encode,event_encode,e,show original.read = id from rfl,id]
      split
      · exact ih _ next
      split
      · rfl
      exact ih _ (edges_same next _ _ _)

def start {α} (e : Engine α) (src : Node) : State α :=
  ⟨1, fun _ => src.toNat, fun k => if k = src then e.write 0 src else e.write 0xffffffff 0⟩

theorem london_equiv (g : Graph) (src dst : Node) (fuel : Nat) :
    search original g dst fuel (start original src) [] =
    search candidate g dst fuel (start candidate src) [] := by
  apply search_same
  refine ⟨rfl,⟨fun k hk hn => ?_,fun k hk hn => ?_,fun _ => rfl⟩,?_⟩
  · simp [start] at hn; omega
  · simp [start] at hn; omega
  · funext k
    simp only [start,encode,original,candidate]
    split <;> rfl

#print axioms london_equiv
#print axioms improve
#print axioms trace_word
end London.Quad

namespace London.Quad

-- A successful relaxation lowers a finite sum of distances by at least one.
-- This pays for the extra queued key. Every pop decreases the potential.
def mass (f : Node → Record) : Nat → Nat
  | 0 => 0
  | n+1 => mass f n + (f (BitVec.ofNat 32 n)).1.toNat

theorem mass_update (f : Node → Record) (v : Node) (r : Record)
    (lt : r.1.toNat < (f v).1.toNat) (n : Nat) :
    mass (fun k => if k = v then r else f k) n + (if v.toNat < n then 1 else 0)
      ≤ mass f n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,mass]
    by_cases e : BitVec.ofNat 32 n = v
    · simp only [e,↓reduceIte]
      split <;> omega
    · simp only [e,↓reduceIte]
      have ne : v.toNat ≠ n := by
        intro h
        apply e
        rw [← h]
        simp
      simp only [show (v.toNat < n+1) = (v.toNat < n) by apply propext; omega]
      omega

def potential (s : State Record) := s.size + mass s.table (2^32)

theorem relax_cost (u du : Node) (s : State Record) (edge : Node × Node) :
    potential (relax original u du s edge) ≤ potential s := by
  simp only [relax,original,id]
  let dv : W := du.zeroExtend 64 + edge.2.zeroExtend 64
  by_cases lt : (du.zeroExtend 64 + edge.2.zeroExtend 64) < (s.table edge.1).1.zeroExtend 64
  · simp only [lt,↓reduceIte]
    have small : (low dv).toNat < (s.table edge.1).1.toNat := by
      change dv < _ at lt
      simp [BitVec.lt_def,BitVec.zeroExtend] at lt
      simp [low,BitVec.truncate]
      omega
    have h := mass_update s.table edge.1 (low dv,u) small (2^32)
    simp only [edge.1.isLt,↓reduceIte] at h
    change s.size+1 + mass (fun k => if k = edge.1 then (low dv,u) else s.table k) (2^32)
      ≤ s.size + mass s.table (2^32)
    omega
  · simp [lt]

theorem edges_cost (u du : Node) (s : State Record) (edges : List (Node × Node)) :
    potential (edges.foldl (relax original u du) s) ≤ potential s := by
  induction edges generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (ih _) (relax_cost u du s e)

theorem enough (g : Graph) (dst : Node) (fuel : Nat) (s : State Record) (log : List W)
    (large : potential s < fuel) : (search original g dst fuel s log).reason ≠ .exhausted := by
  induction fuel generalizing s log with
  | zero => omega
  | succ fuel ih =>
    rcases s with ⟨n,a,f⟩
    cases n with
    | zero => simp [search]
    | succ n =>
      let next : State Record := ⟨n,original.sift a n 1 (a (n+1)),f⟩
      have le : potential next < fuel := by
        simp only [potential,next] at *
        omega
      rw [search]
      simp only
      split
      · exact ih next log le
      split
      · simp
      · exact ih _ _ (Nat.lt_of_le_of_lt (edges_cost _ _ next _) le)

theorem total_equiv (g : Graph) (src dst : Node) :
    ∃ fuel, ∀ budget ≥ fuel,
      let left := search original g dst budget (start original src) []
      let right := search candidate g dst budget (start candidate src) []
      left = right ∧ left.reason ≠ .exhausted ∧ right.reason ≠ .exhausted := by
  refine ⟨potential (start original src) + 1, ?_⟩
  intro budget le
  dsimp only
  rw [← london_equiv]
  exact ⟨rfl,enough _ _ _ _ _ le,enough _ _ _ _ _ le⟩

#print axioms total_equiv
end London.Quad
