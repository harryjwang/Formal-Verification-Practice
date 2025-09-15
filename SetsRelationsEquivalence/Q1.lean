import ECE208

/-
 **Q1: Healthy Counterexample**
 -/

namespace prob_stmt
/-
 - namespace keeps definitions local, so that we can
 - redefine the variables and types in the answer
 -/

/-
 * Find a counterexample to the partially completed proof below.
 *
 * NOTE: Submit your answer as a PDF or scanned image.
 * You may use this Lean file to check your answer, but it will *not* be
 * marked.
 -/

variable (Person Veg : Type)
variable (has : Person → Veg → Prop)
variable (buy : Person → Veg → Prop)

abbrev Q1 := Proof
  Asm 1: ∀ (p : Person) (v : Veg), has p v → ¬(buy p v)
  Asm 2: ∀ (p : Person), ∃ (v : Veg), has p v
  Asm 3: ∀ (p : Person), ∃ (v : Veg), ¬(has p v) ∧ buy p v
  ⊢ ∀ (p : Person) (v : Veg), ¬(has p v ∨ buy p v)
  QED Asm 0 -- QED Asm 0 used to make the proof syntactially legal,
            -- so that we can catch syntax and type errors.

end prob_stmt

-----------------------------------------------------------------------
namespace answer

inductive Person where
  | Ali

open Person

inductive Veg where
  | radish
  | spinach

open Veg

abbrev has : Person → Veg → Prop
  | Ali, radish => true
  | Ali, spinach => false

abbrev buy : Person → Veg → Prop
  | Ali, radish  => false
  | Ali, spinach => true

variable (p : Person)
variable (v : Veg)

abbrev asm1 := has p v → ¬(buy p v)
abbrev asm2 := has p v
abbrev asm3 := ¬(has p v) ∧ buy p v
abbrev goal := ¬(has p v ∨ buy p v)

-- asm1: test all people and vegetables
#eval asm1 Ali radish
#eval asm1 Ali spinach

-- asm2: ∀ p, ∃ v
#eval asm2 Ali radish

-- asm3: ∀ p, ∃ v
#eval asm3 Ali spinach

-- goal: ∀ p, ∀ v, so find one instantiation that makes goal false
#eval goal Ali radish

end answer
