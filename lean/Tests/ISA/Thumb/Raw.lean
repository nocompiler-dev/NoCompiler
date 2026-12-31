import NoCompiler.ISA.Thumb.Model.Raw

namespace Tests.ISA.Thumb.Raw
open NoCompiler.ISA.Thumb

private def s : State := {
  regs := fun r => if r == 13 then 0x1000 else if r == 12 then 42 else 4
  pc := 0x100
  mem := fun a => if a == 0x108 then 3 else 0
  flagN := false, flagZ := false, flagC := false, flagV := false, flagQ := false
  itState := 0 }

private def branch : Code := ⟨0x100, #[0xe8df,0xf000]⟩
private def store : Code := ⟨0x100, #[0xe96d,0xce04]⟩

example : (Raw.tbbNext s 0).pc = 0x10a := by decide
example {P : Perm32} (read : P.canRead (Raw.tableByte s 0) 1) : Raw.Tbb branch P 0 s (Raw.tbbNext s 0) :=
  ⟨by decide,by decide,rfl,rfl,read,rfl⟩
example (t : State) (P : Perm32) : ¬ Raw.Tbb branch P 1 s t := by
  rintro ⟨_,fetch,_⟩
  revert fetch
  decide
example (t : State) : ¬ Raw.Tbb branch ⟨[],[]⟩ 0 s t := by
  rintro ⟨_,_,_,_,read,_⟩
  obtain ⟨_,h,_⟩ := read 0 (by decide)
  cases h

private def t := Raw.strdNext s 12 14 4
example : t.pc = 0x104 ∧ t.reg 13 = 0xff0 ∧ read32 t.mem 0xff0 = 42 ∧
    read32 t.mem 0xff4 = 4 := by decide
example {P : Perm32} (write : P.canWrite 0xff0 8) : Raw.StrdPre store P 12 14 4 s t :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide,write,rfl⟩
example (P : Perm32) : ¬ Raw.StrdPre store P 12 14 3 s t := by
  rintro ⟨_,_,_,_,fetch,_⟩
  revert fetch
  decide

end Tests.ISA.Thumb.Raw
