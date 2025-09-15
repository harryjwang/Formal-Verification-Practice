-----------------------------------------------------------------------
-- **Q4: From logic to English**
--
-- Translate the propositions below into English
-- For full marks, your sentence must have the same structure as
-- the proposition and use the English words that are make the sentence
-- as easy to understand as possible.

variable (user sup alarm mem shutdown)

-- user     := the user process is running
-- sup      := the supervisor process is running
-- alarm    := the system activates the alarm
-- mem      := memory is full
-- shutdown := the system shall shutdown

abbrev Q4 := user ∧ (alarm → mem) → ¬ sup ∨ shutdown

/-
 * If the user process is running and, the memory is full when the system activates the alarm,
 * then the supervisor process not running or the system shall shutdown.
 *
 * NOTE: the commas around "the memory is full when the system activates the alarm"
 * are needed because implication (when) binds looser than and.
-/
