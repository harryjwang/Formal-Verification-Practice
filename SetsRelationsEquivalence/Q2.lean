import ECE208

/-
 **Q1: Studious Counterexample**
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

variable (Person Book : Type)

variable (student : Person → Prop)
variable (reads : Person → Book → Prop)

abbrev Q2 := Proof
  Asm 1: ∀ (p : Person), (∃ (b : Book), reads p b) → student p
  Asm 2: ∃ (p : Person) (b: Book), reads p b
  Asm 3: ∃ (p : Person), ∀ (b : Book), reads p b → ¬(student p)
  ⊢ ∀ (p : Person), student p
  QED Asm 0 -- QED Asm 0 used to make the proof syntactially legal,
            -- so that we can catch syntax and type errors.


end prob_stmt

-----------------------------------------------------------------------
namespace answer

inductive Person
  | Chi
  | Dina

open Person

inductive Book where
  | HumblePi

open Book

abbrev student : Person → Prop
  | Chi => true
  | Dina => false

abbrev reads : Person → Book → Prop
  | Chi , HumblePi => true
  | Dina, HumblePi => false

variable (p : Person)
variable (b : Book)

abbrev asm1 := reads p b → student p
abbrev asm2 := reads p b
abbrev asm3 := reads p b → ¬(student p)
abbrev goal := student p

-- asm1: ∀ p, (∃ b) ... → ... is equivalent to ∀ p ∀ b ... → ...
-- test all people and books
#eval asm1 Chi HumblePi
#eval asm1 Dina HumblePi

-- asm2: ∃ p, ∃ b --- find one
#eval asm2 Chi HumblePi

-- asm3: ∃ p, ∀ b
#eval asm3 Dina HumblePi

-- goal: find one person who is not a student
#eval goal Dina

end answer
