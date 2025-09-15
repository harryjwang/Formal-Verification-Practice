import ECE208

/-
 * Finish the proof below.
 -/

abbrev countMod : (n:Nat) → (k:Nat) → Nat
  | 0, k => 0
  | n+1, k =>
    -- orig: let x := if n % k = 0 then 1 else 0
    -- corrected is below
    let x := if (n+1) % k = 0 then 1 else 0
    x + countMod n k

-- test a few values on countMod
#eval countMod  9 3
#eval countMod 10 3

-----------------------------------------------------------------------
-- a potentially useful lemma
abbrev incModDiv :=
  ∀ (n  k : Nat), (n+1)%k = 0 → (n+1)/k = n/k + 1

-- another potentially useful lemma
abbrev noIncModDiv :=
  ∀ (n  k : Nat), (n+1)%k ≠ 0 → (n+1)/k = n/k

-----------------------------------------------------------------------
-- some example code showing how to test expressions
abbrev testIncModDiv (n k : ℕ) := (n+1)%k = 0 → (n+1)/k = n/k + 1

#eval testIncModDiv 8 4
#eval testIncModDiv 9 4
#eval testIncModDiv 7 4

abbrev testNoIncModDiv (n k : ℕ) := (n+1)%k ≠ 0 → (n+1)/k = n/k

#eval testNoIncModDiv 8 4
#eval testNoIncModDiv 9 4
#eval testNoIncModDiv 7 4

-----------------------------------------------------------------------
-- the proof
abbrev Q3 := Proof
  ⊢ ∀ (n k : Nat), countMod n k = n / k
  By InductNat
  { Subproof 1: "base case"
      ⊢ ∀ (k : Nat), countMod 0 k = 0 / k
      By ForallElim Goal
      Asm 1/1: Var (k : Nat)
      ⊢ countMod 0 k = 0 / k
      By Subst countMod Into Goal
      ⊢ 0 = 0 / k
      QED Arith
    Subproof 2: "inductive case"
      Asm 2/1: Var (n : Nat)
      Asm 2/2: ∀ (k:Nat), countMod n k = n / k
      ⊢ ∀ (k:Nat), countMod (n+1) k = (n+1) / k
      By ForallElim Goal
      Asm 2/3: Var (k:Nat)
      ⊢ countMod (n+1) k = (n+1)/k
      By Cases ((n+1) % k = 0), ((n+1) % k ≠ 0);
      { Subproof 2/1: "completeness"
          ⊢ (n+1) % k = 0 ∨ (n+1) % k ≠ 0
          QED Logic
        Subproof 2/2: "case 1"
          Asm 2/2/1: (n+1) % k = 0
          By Subst countMod Into Goal Using Asm 2/2/1
          ⊢ 1 + countMod n k = (n+1)/k
          By Subst Asm 2/2 Into Goal
          ⊢ 1 + n/k = (n+1)/k
          By Subst incModDiv Into Goal Using Asm 2/2/1
          -- may also be done in two steps with
          -- Assert Asm 2/2/2 By incModDiv Using n=n, k=k, Asm 2/3/1
          ⊢ 1 + n/k = n/k + 1
          QED Logic
        Subproof 2/3: "case 2"
          Asm 2/3/1: (n+1) % k ≠ 0
          By Subst coundMod Into Goal Using Asm 2/3/1
          ⊢ countMod n k = (n+1)/k
          By Subst Asm 2/2 Into Goal
          ⊢ n/k = (n+1)/k
          By Subst noIncModDiv Into Goal Using Asm 2/3/1
          -- may also be done in two steps with
          -- Assert Asm 2/3/2 By noIncModDiv Using n=n, k=k, Asm 2/3/1
          ⊢ n/k = n/k
          QED Logic
      }

  }
