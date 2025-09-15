/-
 **Q4: Formal Education**
 -/

/-
 * Define an environment for the scenario described in the
 * requirements below, then formalize each of the requirements.
 -/


variable (Person : Type)  -- people
variable (Course : Type)  -- courses
variable (isInstr : Person → Prop)         -- the person is an instructor
variable (isStu : Person → Prop)           -- the person is a student
variable (isFam : Person → Person → Prop)    -- two people are in the same family
variable (instr : Course → Person)         -- the instructor of a course
variable (take : Person → Course → Prop)   -- the person takes the course
/-
 * Q4b: Formalize the requirement:
 * Every instructor shall teach at least two courses.
 -/

abbrev Q4b :=
  ∀ (p : Person), isInstr p →
    (∃ (c1: Course) (c2:Course), c1 ≠ c2 ∧ p = instr c1 ∧ p = instr c2)

/-
 * Q4c: Formalize the requirement:
 * Every course shall have exactly one instructor.
 -/

abbrev Q4c := false
-- satisfied by teach being a function

/-
 * Q4d: Formalize the requirement:
 * Every student shall take at least one course.
 -/

abbrev Q4d :=
  ∀ (p : Person), isStu p → ∃ (c : Course), take p c

/-
 * Q4e: Formalize the requirement:
 *  A student shall not take a course for which one their family members
 *  is the instructor.
 -/

abbrev Q4e :=
  ∀ (p : Person), isStu p → ∀ (c : Course), take p c → ¬(isFam p (instr c) )

/-
 * Q4f: Formalize the requirement:
 * An instructor shall not take a course from someone who is a student
 * in a course that they teach.
 -/

abbrev Q4f :=
  ∀ (p : Person), isInstr p →
    ∀ (c1:Course), take p c1 →
      ¬(∃ (c2:Course), p = instr c2 ∧ take (instr c1) c2)

/-
 * Q4g: Formalize the requirement:
 * All members of the same family who are are students shall take the
 * same courses.
 -/

abbrev Q4g :=
  ∀ (p1 : Person) (p2 : Person), isFam p1 p2 → isStu p1 → isStu p2 →
    ∀ (c : Course), take p1 c ↔ take p2 c
