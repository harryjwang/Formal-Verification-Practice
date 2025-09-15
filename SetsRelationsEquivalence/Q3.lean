/-
 **Q3: Formal Process**
 -/

/-
 * Define an environment for the scenario described in the
 * requirements below, then formalize each of the requirements.
 *
 * NOTE: The only quantifiers you may use are ∃ and ∀
 *       You shall *not* use ∃! or any other symbol to mean "exists one".
 -/

/-
 * Q4a: Environment
 * Define the environment for the scenario .
 -/

variable (Proc : Type) -- processes
variable (Pid  : Type) -- process id
variable (toPid : Proc → Pid) -- mapping from Process to Process id
variable (isActive : Pid → Prop) -- the process id is active

/-
 * Q4b: Formalize the requirement:
 * Each process uses exactly one process id.
-/

abbrev Q4b := false
-- satisfied trivially because toPid is a function

/-
 * Q4c: Formalize the requirement:
 * Each active process id is used by exactly one process.
 -/

abbrev Q3c :=
  ∀ (pid : Pid), isActive pid →
    (∃ (p : Proc), pid = toPid p ) ∧
    (∀ (p1 : Proc) (p2:Proc), pid = toPid p1 → pid = toPid p2 → p1 = p2)

-- alternative solution
-- this solution is probably more awkward to use in a proof, because it is
-- more difficult to reason about ≠ than about =

abbrev Q3c2 :=
  ∀ (pid : Pid), isActive pid →
    (∃ (p : Proc), pid = toPid p ) ∧
    (∀ (p1 : Proc) (p2:Proc), (p1 ≠ p2) → (pid ≠ toPid p1 ∨ pid ≠ toPid p2))

 /-
  * Q4d: Formalize the requirement:
  * Each inactive process id is not used by any process.
  -/

abbrev Q3d :=
  ∀ (pid: Pid), ¬(isActive pid) → (∀ (p:Proc), pid ≠ toPid p)
