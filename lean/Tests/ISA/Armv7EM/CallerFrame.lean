import NoCompiler.ISA.Armv7EM.Model.CallerFrame

open NoCompiler.ISA.Armv7EM

-- Adjacent stack and output regions, and read-only aliasing.
example : separatesWords ⟨[⟨100,4⟩],[⟨44,56⟩,⟨104,8⟩]⟩ [100] = true := by decide
-- Only the last byte of the second word is writable.
example : separatesWords ⟨[],[⟨44,56⟩,⟨108,1⟩]⟩ [100,105] = false := by decide
-- Both the read and the permitted write may cross address zero.
example : separatesWords ⟨[],[⟨0,1⟩]⟩ [0xfffffffd] = false := by decide
example : separatesWords ⟨[],[⟨0xffffffff,2⟩]⟩ [0] = false := by decide
example : separatesWords ⟨[],[⟨0xffffffff,0⟩]⟩ [0xfffffffd] = true := by decide
