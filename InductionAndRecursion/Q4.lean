-----------------------------------------------------------------------
-- **Q4**
-----------------------------------------------------------------------

import ECE208

/-
 * Complete the proof below
 -/

variable (Ty : Type)
variable (p q r s u : Ty → Prop)

abbrev Q4 := Proof
  Asm 1: ∀ (x : Ty), r x → p x
  Asm 2: (∃ (x : Ty), r x) → (∃ (x : Ty), s x)
  Asm 3: ∃ (x: Ty), r x ∧ ¬(s x)
  Asm 4: ∀ (x : Ty), p x → ¬ (q x)
  Asm 5: (∃ (x : Ty), ¬ (q x)) ∨ (∃ (x : Ty), r x)
  Asm 6: (∃ (x : Ty), ¬ (q x)) → (∃ (y : Ty), ¬(s y))
  Asm 7: ∀ (x : Ty), q x ∨ r x
  Asm 8: (∃ (x : Ty), ¬(r x)) ∨ (∀ (y : Ty), ¬(u y))
  Asm 9: ∃ (y : Ty), ¬(s y) ∧ u y
  Asm 10: (∃ (x : Ty), s x) → (∃ (x : Ty), ¬ (s x))
  Asm 11: ∃ (x : Ty), p x
  Asm 12: ∃ (x : Ty), ¬(r x)
  ⊢ ∃ (x : Ty), s x ∨ ¬(u x)
  By ExistsElim Asm 11
  Asm 13: Var (x : Ty)
  Asm 14: p x
  By Elims Asm 4 Using x=x, Asm 14
  Asm 15: ¬(q x)
  By Elims Asm 7 Using x=x
  Asm 16: q x ∨ r x
  By OrElimRight Asm 16 Using Asm 15
  Asm 17: r x
  By ImplElim Asm 2
  { Subproof 1: "lhs of →"
    ⊢ ∃ (x : Ty), r x
    By ExistsElim Goal Using x=x
    ⊢ r x
    QED Asm 17
    -----------------------------
    Subproof 2: "rhs of →"
    Asm 2/1: ∃ (x : Ty), s x
    By ExistsElim Asm 2/1
    Asm 2/2: Var (x1 : Ty)
    Asm 2/3: s x1
    By ExistsElim Goal Using x=x1
    ⊢ s x1
    QED Asm 2/3
  }
