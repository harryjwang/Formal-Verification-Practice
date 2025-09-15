import ECE208

variable {Ty : Type}
variable (P Q R : Prop)
variable (p q r : Ty → Prop)
variable (h : Ty → Ty)
/-
 **Q1: Apply one proof rule**
 *
 * In each sub-question, apply one proof rule.
 * Show the rule that you apply and the result of applying the rule.
 *
 * If multiple rules may be applied, choose the rule that makes maximum
 * progress toward completing the proof.
 *
 * If there is ambiguity in which rule will make maximum progress, write a
 * *brief* comment justifying your choice.
 *
 * If there is no proof rule that will make progress, write a
 * *brief* comment justifying your answer.
 -/

abbrev Q1a := Proof
  Asm 1: ∀ (x : Ty), p x → q x
  Asm 2: ∃ (x : Ty), p x → q x
  Asm 3: ∃ (x : Ty), p x
  ⊢ ∃ (x : Ty), q x
  By ExistsElim Asm 3
  Asm 4: Var (x : Ty)
  Asm 5: p x


abbrev Q1b := Proof
  Asm 1: Var (x : Ty)
  Asm 1: p x
  Asm 2: ∀ (x : Ty), p (h x)
  ⊢ ∀ (x : Ty), p x

-- No rule will make progress.  We need to do ForallElim Goal,
-- which will introduce a fresh variable `x1`.  We can use
-- Asm 2 to prove `p (h x1)`, but that doesn't help us prove `p x1`.
-- If `h x := true`, knowing `p (h x1)` is true does not mean
-- that `p x1` is true.


abbrev Q1c := Proof
  Asm 1: P ↔ Q
  Asm 2: Q
  Asm 3: ¬ P
  ⊢ P
  By ImplElimRev Asm 1 Using Asm 2
  Asm 4: P

-- alternative
  By ImplElimRev Asm 1 Using Goal
  ⊢ Q


abbrev Q1d := Proof
  Asm 1: p ∧ q → r
  Asm 2: p
  Asm 3: q
  ⊢ r
  By ImplElim Asm 1 Using Goal
  ⊢ p ∧ q

-- alternative
  By AndIntro Asm 2, Asm 3
  Asm 4: p ∧ q

/-
 marking rules
 - 4 marks each
      - 2 marks for the rule
      - 2 marks for the resulting proof state
-/
