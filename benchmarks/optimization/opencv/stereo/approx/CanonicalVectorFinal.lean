import CanonicalVectorPost

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def vectorFinalWords := (standardVectorWords.drop 31).take 18

def vectorKeepMask (s : Arm64.State) := compareGE (broadcast64 (s.regs.read 16))
  (fabsDiff (s.readVReg128 14) (s.mem.read128 (s.sp+144#64)))

def vectorOutputX (s : Arm64.State) := narrow (multiply (s.readVReg128 9) (widen (s.readVReg128 13)))
def vectorOutputY (s : Arm64.State) := narrow (multiply (s.readVReg128 9) (widen (s.readVReg128 10)))
def vectorOutputZ (s : Arm64.State) := bitSelect
  (low64 (xtnMask (~~~vectorKeepMask s) ||| xtnMask (~~~vectorKeepMask s)))
  (narrow (multiply (s.readVReg128 9) (s.readVReg128 11))) (broadcast32 (s.regs.read 17))

/-- Actual contiguous post-dot vector slice from the epsilon broadcast and
minimum stack load through both remaining coordinate multiplications and
mask-based depth selection. -/
theorem vector_final (s : Arm64.State) (ha : s.spAligned = true)
    (hr : s.mem.canRead (s.sp+144#64) 16 = true) :
    let t := execWords vectorFinalWords s
    t.readVReg128 26 = vectorOutputX s ∧ t.readVReg128 27 = vectorOutputY s ∧
    t.readVReg128 28 = vectorOutputZ s ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc+72#64 ∧
    t.readVReg128 10 = 0x0000000200000002 ∧ t.readVReg128 12 = s.readVReg128 12 := by
  let a := execWords [0x4e080e0f] s
  let b := execWords [0x3dc027fa] a
  let c := execWords vectorPostFirstWords b
  let u := execWords [0x0e040e2f] c
  let t := execWords vectorPostLastWords u
  have AE := vector_epsilon_broadcast s
  have AF : RegisterFrame s a [15] 4 := by rw [show a = _ by exact AE]; exact register_write_frame_no_flags _ _ _
  have a15 : a.readVReg128 15 = broadcast64 (s.regs.read 16) := by change (execWords [0x4e080e0f] s).readVReg128 15 = _; rw [AE]; rfl
  have ha' : a.spAligned = true := by unfold State.spAligned at *; rw [AF.sp]; exact ha
  have hr' : a.mem.canRead (a.sp+144#64) 16 = true := by rw [AF.mem,AF.sp]; exact hr
  have BE := vector_minimum_load a ha' hr'
  have BF : RegisterFrame a b [26] 4 := by rw [show b = _ by exact BE]; exact register_write_frame_no_flags _ _ _
  have b26 : b.readVReg128 26 = s.mem.read128 (s.sp+144#64) := by
    change (execWords [0x3dc027fa] a).readVReg128 26 = _
    rw [BE]; change a.mem.read128 (a.sp+144#64) = _; rw [AF.mem,AF.sp]
  have C := vector_post_first b
  dsimp only at C
  change c.readVReg128 14 = _ ∧ c.readVReg128 10 = _ ∧ c.readVReg128 13 = _ ∧ c.readVReg128 11 = _ ∧ c.readVReg128 9 = _ at C
  rw [BF.live 15 (by decide),a15,b26,BF.live 14 (by decide),AF.live 14 (by decide),
    BF.live 10 (by decide),AF.live 10 (by decide),BF.live 13 (by decide),AF.live 13 (by decide),
    BF.live 11 (by decide),AF.live 11 (by decide),BF.live 9 (by decide),AF.live 9 (by decide)] at C
  have CF := postFirstFrame b
  have UE := vector_sentinel_broadcast c
  have UF : RegisterFrame c u [15] 4 := by rw [show u = _ by exact UE]; exact register_write_frame_no_flags _ _ _
  have u15 : u.readVReg128 15 = broadcast32 (s.regs.read 17) := by
    change (execWords [0x0e040e2f] c).readVReg128 15 = _
    rw [UE]
    change broadcast32 (c.regs.read 17) = _
    rw [CF.regs,BF.regs,AF.regs]
  have T := vector_post_last u
  dsimp only at T
  change t.readVReg128 26 = _ ∧ t.readVReg128 27 = _ ∧ t.readVReg128 28 = _ ∧ t.readVReg128 10 = _ at T
  rw [UF.live 9 (by decide),UF.live 13 (by decide),UF.live 10 (by decide),UF.live 14 (by decide),UF.live 11 (by decide),u15,
    C.1,C.2.1,C.2.2.1,C.2.2.2.1,C.2.2.2.2] at T
  have TF := postLastFrame u
  have H : execWords vectorFinalWords s = t := by
    rw [show vectorFinalWords = [0x4e080e0f] ++ [0x3dc027fa] ++ vectorPostFirstWords ++ [0x0e040e2f] ++ vectorPostLastWords by decide,
      exec_append,exec_append,exec_append,exec_append]
  dsimp only
  rw [H]
  refine ⟨T.1,T.2.1,T.2.2.1,TF.regs.trans (UF.regs.trans (CF.regs.trans (BF.regs.trans AF.regs))),
    TF.mem.trans (UF.mem.trans (CF.mem.trans (BF.mem.trans AF.mem))),
    TF.sp.trans (UF.sp.trans (CF.sp.trans (BF.sp.trans AF.sp))),
    TF.status.trans (UF.status.trans (CF.status.trans (BF.status.trans AF.status))),?_,T.2.2.2,?_⟩
  · rw [TF.pc,UF.pc,CF.pc,BF.pc,AF.pc]; bv_omega
  · exact (TF.live 12 (by decide)).trans ((UF.live 12 (by decide)).trans ((CF.live 12 (by decide)).trans ((BF.live 12 (by decide)).trans (AF.live 12 (by decide)))))

theorem vector_final_live (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+144#64) 16=true) (r : BitVec 5)
    (h15 : r≠15) (h26 : r≠26)
    (hfirst : r ∉ postFirstPairs.map Prod.snd) (hlast : r ∉ postLastPairs.map Prod.snd) :
    (execWords vectorFinalWords s).readVReg128 r=s.readVReg128 r := by
  let a := execWords [0x4e080e0f] s
  let b := execWords [0x3dc027fa] a
  let c := execWords vectorPostFirstWords b
  let u := execWords [0x0e040e2f] c
  have AE := vector_epsilon_broadcast s
  have AF : RegisterFrame s a [15] 4 := by rw [show a = _ by exact AE]; exact register_write_frame_no_flags _ _ _
  have ha' : a.spAligned = true := by unfold State.spAligned at *; rw [AF.sp]; exact ha
  have hr' : a.mem.canRead (a.sp+144#64) 16 = true := by rw [AF.mem,AF.sp]; exact hr
  have BE := vector_minimum_load a ha' hr'
  have BF : RegisterFrame a b [26] 4 := by rw [show b = _ by exact BE]; exact register_write_frame_no_flags _ _ _
  have CF := postFirstFrame b
  have UE := vector_sentinel_broadcast c
  have UF : RegisterFrame c u [15] 4 := by rw [show u = _ by exact UE]; exact register_write_frame_no_flags _ _ _
  rw [show vectorFinalWords=[0x4e080e0f]++[0x3dc027fa]++vectorPostFirstWords++[0x0e040e2f]++vectorPostLastWords by decide,
    exec_append,exec_append,exec_append,exec_append]
  exact ((postLastFrame u).live r hlast).trans
    ((UF.live r (by simpa only [List.mem_singleton] using h15)).trans
      ((CF.live r hfirst).trans ((BF.live r (by simpa only [List.mem_singleton] using h26)).trans
        (AF.live r (by simpa only [List.mem_singleton] using h15)))))

end StereoApprox.Canonical
