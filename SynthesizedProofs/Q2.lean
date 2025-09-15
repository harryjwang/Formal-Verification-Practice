import ECE208

/-
 * Finish the two proofs below

 -/
abbrev countEven : ℕ → ℕ
  | 0 => 1
  | n+1 => (1 - ((n+1) % 2)) + countEven n

abbrev countOdd : ℕ → ℕ
  | 0 => 0
  | n+1 => ((n+1) % 2) + countOdd n

#eval countEven 4

#eval countOdd 4

abbrev Q2a := Proof
  ⊢ ∀ (n : ℕ), ((n+1) % 2) = 1 → countOdd (n+1) = countOdd n + 1
  By Elims Goal
  Asm 1: Var (n:ℕ)
  Asm 2: (n+1) % 2 = 1
  ⊢ countOdd (n+1) = countOdd n + 1
  By Subst countOdd Into Goal
  ⊢ ((n+1) % 2) + countOdd n = countOdd n + 1
  By Subst Asm 2 Into Goal
  ⊢ 1 + countOdd n = countOdd n + 1
  QED Arith


abbrev Q2b := Proof
  ⊢ ∀ (n:ℕ), countEven n = countOdd n + (1-n%2)
  By InductNat
  { Subproof 1: "base case"
      ⊢ countEven 0 = countOdd 0 + 1 - 0%2
      By Subst countEven Into Goal
      ⊢ 1 = countOdd 0 + 1 - 0%2
      By Subst countOdd Into Goal
      ⊢ 1 = 0 + 1 - 0%2
      QED Arith
    Subproof 2: "inductvive case"
      Asm 2/1: Var (n:ℕ)
      Asm 2/2: countEven n = countOdd n + (1-n%2)
      ⊢ countEven (n+1) = countOdd (n+1) + (1-(n+1)%2)
      By Subst countEven Into Goal
      ⊢ 1 - ((n+1) % 2) + countEven n = countOdd (n+1) + (1-(n+1)%2)
      By Subst countOdd Into Goal
      ⊢ 1 - ((n+1) % 2) + countEven n = ((n+1) % 2) + countOdd n + (1-(n+1)%2)
      By Assert Goal By Arith
      ⊢ countEven n = ((n+1) % 2) + countOdd n
      By Subst Asm 2/2 Into Goal
      ⊢ countOdd n + (1-n%2) = ((n+1) % 2) + countOdd n
      By Assert Goal By Arith
      ⊢ 1 - n%2 = (n+1)%2
      QED Arith
  }
