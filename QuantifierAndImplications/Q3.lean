-----------------------------------------------------------------------
-- **Q3**
-----------------------------------------------------------------------

import ECE208

/-
 * Complete the proof below to prove that the formula below is a tautology
 * (s → u ∧ p) → (u ∨ ¬ w) → ¬ u → (r ∧ s) → ¬ w
 -/

variable (p r s u w: Prop)

abbrev Q1 := Proof
  Asm 1: s → u ∧ p
  Asm 2: u ∨ ¬ w
  Asm 3: ¬ u
  Asm 4: r ∧ s
  ⊢ ¬ w
  By AndElim Asm 4
  Asm 5: r
  Asm 6: s
  By ImplElim Asm 1 Using Asm 6
  Asm 7: u ∧ p
  By AndElim Asm 7
  Asm 8: u
  Asm 9: p
  By OrElim Asm 2
  { Subproof 1: "lhs of ∨ "
    Asm 1/1: u
    QED Contradiction Asm 3, Asm 1/1
    ------------------------
    Subproof 2: "rhs of ∨"
    Asm 2/1: ¬ w
    QED Asm 2/1
  }
