-----------------------------------------------------------------------
-- **Q3**
-----------------------------------------------------------------------

import ECE208

/-
 * Complete the proof below
 -/

variable (Ty : Type)
variable (p q r s u : Ty → Prop)
variable (g : Ty → Ty)

abbrev Q3 := Proof
  Asm 1: ∀ (x : Ty), q (g ( g x)) → r x
  Asm 2: ∀ (x : Ty), p x → q x
  Asm 3: ∀ (x : Ty), q x → q (g x)
  Asm 5: ∀ (x : Ty), q x → (∃ (x : Ty), q (g x))
  Asm 6: ∃ (x : Ty), q ( g x)  -- corrected asm number
  Asm 7: ∃ ( x : Ty), r x
  Asm 8: ∀ (x : Ty), p x ∨ q x
  Asm 9: ∀ (x : Ty), r x → r (g x)
  ⊢ ∀ (x : Ty), p x → r x
  By Elims Goal
  Asm 10: Var (x:Ty)
  Asm 11: p x
  ⊢ r x
  By Elims Asm 2 Using x = x, Asm 11
  Asm 12: q x
  By Elims Asm 3 Using x=x, Asm 12
  Asm 13: q (g x)
  By Elims Asm 3 Using x = g x, Asm 13
  Asm 14: q (g (g x) )
  By Elims Asm 1 Using x = x, Asm 14
  Asm 15: r x
  QED Asm 15
