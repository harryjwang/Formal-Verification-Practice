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
  Asm 1: ∃ (x : Ty), p x
  Asm 2: ∀ (x : Ty), q x → p x
  Asm 3: ∃ ( x : Ty), ¬ (p x)
  Asm 4: (∀ (z : Ty), p z) → (∀ (z : Ty), q z)
  Asm 5: ∀ (y : Ty), p y → ∃ (x : Ty), q (g x)
  ⊢ ∃ (y : Ty), p y ∧ q y
  By ExistsElim Asm 1
  Asm 6: Var (x : Ty)
  Asm 7: p x
  By Elims Asm 5 Using y=x, Asm 7
  Asm 8: ∃ (x : Ty), q (g x)
  By ExistsElim Asm 8
  Asm 9: Var (x1 : Ty)
  Asm 10: q (g x1)
  By Elims Asm 2 Using x = g x1, Asm 10
  Asm 11: p ( g x1)
  By ExistsElim Goal Using y = g x1
  ⊢ p (g x1) ∧ q (g x1)
  By AndIntro Asm 11, Asm 10
  Asm 12: p (g x1) ∧  q (g x1)
  QED Asm 12
