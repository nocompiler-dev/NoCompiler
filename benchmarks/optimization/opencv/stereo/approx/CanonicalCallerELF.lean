import RowELF

namespace StereoApprox.Canonical

/-! Measured projectCanonical caller in the AArch64 benchmark ELF. -/
def callerFallbackWords : List (BitVec 32) := [
  0x12003d8c, 0x13003d8c, 0x1e620182, 0x1e6d0843, 0xbd400164, 0x1e22c084, 0x6e180424, 0x1e6319c3, 0x4fc39084, 0x0e616884, 0x9e6702a5, 0x1e650863, 0x1e624063, 0x1e622000, 0x91000718, 0xfc1f8124, 0x1e270322, 0x1e230c42, 0xbd000122
]

def callerFallbackControlWords : List (BitVec 32) := [
  0x91003129, 0x9100116b, 0xf1000508, 0x54ffe140, 0x78c0254c, 0x5100418d, 0x713fc1bf, 0x54fffcc8, 0x1e630182, 0x1e622000, 0x54fffec1, 0x17ffffe2
]

def callerScalarGuardWords : List (BitVec 32) := [
  0x78c0256a, 0x5100414d, 0x1e230141, 0x1e630142, 0x1e290821, 0x1e622000, 0x12003daa, 0x7a541142, 0x1e2a3c21, 0xbc004581, 0xf1000529, 0x54fffea1
]

def callerVectorGuardWords : List (BitVec 32) := [
  0x6d7f8d62, 0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3, 0xad3f8d82, 0xf10021ad, 0x9100818c, 0x9100416b, 0x54fffba1
]

def callerVectorTailWords : List (BitVec 32) := [0xeb09015f, 0x540002e0]

def callerOuterAdvanceWords : List (BitVec 32) := [0x9100079c,0xb9800ac8,0xeb08039f,0x54001faa]

def callerRowSourceSetupWords : List (BitVec 32) := [0xf9400aca,0xf94026c9,0xf9400129,0xa9072be9]

def callerRowOutputSetupWords : List (BitVec 32) := [0xf9400b6a,0xf9402769,0x7100047f,0xf9400129,0xa9062be9,0x540009cb]

def callerRowMinimumWords : List (BitVec 32) := [0xfc5c83a0]

def callerWDispatchWords : List (BitVec 32) := [0x2a0303e9, 0x7100207f, 0x540000c2]

def callerWSmallWords : List (BitVec 32) := [0xaa1f03ea, 0x14000032]

def callerWVectorSetupWords : List (BitVec 32) := [0xa9472beb, 0x9b1c296b, 0x927d6d2a, 0x9100216b, 0x4e080401, 0xf94027ec, 0xaa0a03ed, 0xad414bf3]

def callerScalarSetupWords : List (BitVec 32) := [
  0xa94733eb, 0x9b1c7d6b, 0x8b0a056b, 0x8b0b018b, 0x8b0a0aec, 0xcb0a0129,
  0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f
]

def callerXAxisCenterWords : List (BitVec 32) := [0x1e03fe80]

def callerXDispatchWords : List (BitVec 32) := [0x710022bf, 0x540000e2]

def callerXSmallWords : List (BitVec 32) := [0xaa1f03e8, 0x14000020]

def callerXVectorSetupWords : List (BitVec 32) := [0x927d6e88, 0x4e040401, 0xd0fffec9, 0x3dc14d22, 0x91004269, 0x4f000483, 0x4f000504, 0xaa0803ea, 0xd503201f, 0xd503201f, 0xd503201f]

def callerXIndexConstant : List (BitVec 32) := [0x00000000, 0x00000001, 0x00000002, 0x00000003]

def callerXVectorWords : List (BitVec 32) := [0x6e21d845, 0x4ea38446, 0x6e21d8c6, 0x4ea1d4a5, 0x4ea1d4c6, 0xad3f9925, 0x4ea48442, 0xf100214a, 0x91008129, 0x54fffee1]

def callerXVectorTailWords : List (BitVec 32) := [0xeb14011f, 0x54000160]

def callerXScalarPadWords : List (BitVec 32) := [0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f]

def callerXScalarWords : List (BitVec 32) := [0x1e230101, 0x1e203821, 0xbc287a61, 0x91000508, 0xeb08029f, 0x54ffff61]

def callerYSetupWords : List (BitVec 32) := [0x1e230380, 0xa94627ea, 0x9b1c2542, 0x1e220101, 0x1e280821, 0x1e212800]

def callerModeWords : List (BitVec 32) := [0x71000b5f,0xf9002fe2,0x3d8023e0,0x540001a1]

def callerCallWords : List (BitVec 32) := [
  0x52a88f48, 0x1e270101, 0xaa1303e0, 0xaa1703e1, 0xf9402be8, 0xd63f0100
]

/-- Actual post-kernel return and fallback entry sequence for the FP64 mode. -/
def callerReturnWords : List (BitVec 32) := [0xb9400ec3,0x1400005c]

def callerFallbackSetupWords : List (BitVec 32) := [
  0x7100047f,0x54ffe56b,0xfc5c83a0,0x3dc023e1,0x1e22c021,
  0x2a0303e8,0xf9402fe9,0x91002129,0xa9472beb,0x9b1c296a,0xaa1303eb,0x14000018
]

end StereoApprox.Canonical
