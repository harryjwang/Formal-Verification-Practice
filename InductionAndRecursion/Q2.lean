-----------------------------------------------------------------------
-- **Q1**
-----------------------------------------------------------------------

import ECE208

/-
 * Complete the proof below
 -/

variable (Ty : Type)
variable (p q r s u : Ty → Prop)
variable (g : Ty → Ty)

abbrev Q1 := Proof
  Asm 1: (∃ (x : Ty), p x) ∧ (∃ (x:Ty), r x)
  Asm 2: ∀ (x : Ty), r x → q (g x)
  Asm 3: ∃ ( x : Ty), ¬ (p x) ∨ q x
  Asm 5: ∀ (x: Ty), q (g x) → ∃ (x : Ty), q x
  ⊢ ∀ (x : Ty), p x → ∃ (y: Ty), q y
  By Elims Goal
  Asm 6: Var (x : Ty)
  Asm 7: p x
  ⊢ ∃ (y: Ty), q y
  By AndElim Asm 1
  Asm 8: (∃ (x : Ty), p x)
  Asm 9: (∃ (x:Ty), r x)
  By ExistsElim Asm 9
  Asm 10: Var (x1:Ty)
  Asm 11: r x1
  By Elims Asm 2 Using x=x1, Asm 11
  Asm 12: q (g x1)
  By ExistsElim Goal Using x= g x1
  ⊢ q (g x1)
  QED Asm 12
