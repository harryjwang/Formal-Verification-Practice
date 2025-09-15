
variable ( replace_this_variable_with_your_answer  : Prop )

-----------------------------------------------------------------------
-- *Q3: Formalization*
--
-- Formalize each of the sentences below

-- *Q3a:* "If the supply voltage exceeds 5V for more than 30 seconds
--        while the system is runnning, then the system shall shutdown."

variable (exceed run shutdown : Prop)
--

abbrev Q3a := exceed ∧ run → shutdown

-- *Q3b:* "When the system is in supervisor mode, it shall throw an
--        exception only if a segmentation fault occurs and the user
--        process is not pending.

variable ( super exn fault user : Prop )

abbrev Q3b := super → ( exn → (fault ∧ ¬ user))

-- *Q3c:* "If main() calls foo() implies that the variable i is a
--        prime number, then the variable j must be odd or k is even."

variable ( call iprime jodd keven : Prop )

abbrev Q3c := (call → iprime) → (jodd ∨ keven)

-- *Q3d:* "If main() calls foo() implies that the variable i is a
--        prime number, then the variable j must be odd when k is even."

abbrev Q3d := (call → iprime) → (keven → jodd)

-- *Q3e:* "The system being in user mode while no exceptions are being
--        processed is sufficient for the user process to have 100%
--        of the CPU cycles."

variable (cpu : Prop)
abbrev Q3e := user ∧ ¬ exn → cpu
