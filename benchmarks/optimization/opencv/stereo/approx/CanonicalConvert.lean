import CanonicalMinimum
import CanonicalELF

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! Measured cv::cpu_baseline::cvtScale16s32f arithmetic. The actual
conversion uses FMA with the caller's float scale and positive-zero bias. -/
def convertScalarWords : List (BitVec 32) := [0x1e2201e4,0x1f000484]
def convertScalarLoopWords : List (BitVec 32) := [0x78f2780f, 0x1e2201e4, 0x1f000484, 0xbc327884, 0x91000652, 0xeb12017f, 0x54ffff41]

def convertFunctionSetupWords : List (BitVec 32) := [0x2a1f03e9,0x6d4004e0,0x1e624000,0xd341fc2d,0x1e624021,0x4e040422,0xd342fcae,0x510020ca,0x93407ccb,0x9100400c,0x4e040423,0xd37ff9ad,0xd37ef5ce,0x14000007]

def convertRowEntryWords : List (BitVec 32) := [0x710004df,0x5400034b,0x2a1f03ef,0x14000011]

def convertVectorEntryWords : List (BitVec 32) := [0x2a0f03f0,0x937f7e0f,0x3cef6804]

def convertVectorStoreWords : List (BitVec 32) := [0x8b30c88f,0xad001de6]

def convertVectorControlWords : List (BitVec 32) := [0x1100220f,0x6b0601ff,0x5400012a,0x6b0a01ff,0x54fffded,0x340000cf,0xeb04001f,0x2a0a03f0,0x54fffd81,0x14000002]

def convertVectorWords : List (BitVec 32) := [0x0f10a485,0x4e21d8a5,0x4f10a484,0x4e21d884,
  0x4ea21c46,0x4ea21c47,0x4f8010a6,0x4f801087]

theorem convert_fma_exact : ∀ d : Fin 65536,
    fpFma32 0 (evalIntToFp32_32 false ((BitVec.ofNat 16 d.val).signExtend 32)) 0x3d800000 =
      disparity32 (BitVec.ofNat 16 d.val) := by
  native_decide

theorem convert_scalar_arithmetic (s : Arm64.State) (d : Fin 65536)
    (hd : (s.regs.read 15).truncate 32=(BitVec.ofNat 16 d.val).signExtend 32)
    (ha : s.readVReg32 0=0x3d800000) (hb : s.readVReg32 1=0) :
    let t := execWords convertScalarWords s
    t.readVReg32 4=disparity32 (BitVec.ofNat 16 d.val) ∧ t.mem=s.mem := by
  let a := ((s.writeVReg32 4 (evalIntToFp32_32 false ((s.regs.read 15).truncate 32))).orFpsr
    (evalIntToFpFlags32_32 false ((s.regs.read 15).truncate 32))).advancePC
  have A : execWords [0x1e2201e4] s=a := rfl
  have B : execWords [0x1f000484] a =
    ((a.writeVReg32 4 (fpFma32 (a.readVReg32 1) (a.readVReg32 4) (a.readVReg32 0))).orFpsr
      (fpFma32Flags (a.readVReg32 1) (a.readVReg32 4) (a.readVReg32 0))).advancePC := rfl
  dsimp only
  rw [convertScalarWords,exec_cons,A,B]
  refine ⟨?_,rfl⟩
  change ((fpFma32 (s.readVReg32 1) (((evalIntToFp32_32 false ((s.regs.read 15).truncate 32)).zeroExtend 128).truncate 32)
    (s.readVReg32 0)).zeroExtend 128).truncate 32 = _
  rw [hd,ha,hb]
  have H (v : BitVec 32) : (v.zeroExtend 128).truncate 32=v := by simp
  rw [H,H]
  exact convert_fma_exact d

end StereoApprox.Canonical
