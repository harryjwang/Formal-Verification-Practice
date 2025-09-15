import ECE208

-- recursively XOR down a list
abbrev xorList : List Bool → Bool
  | [] => False
  | x::xs => x ^^ xorList xs

------------------------------------------------------------------------
-- lemmas
------------------------------------------------------------------------

-- convert from bool to nat, then nat to bool is the identity function
abbrev b2n2b := ∀ (b : Bool), n2b (b2n b) = b

-- b2n preserves equality
abbrev b2nIffEq := ∀ (b1 b2 : Bool), (b2n b1 = b2n b2)  ↔  b1 = b2

-- convert between b2n and n2b
abbrev b2nMod2IffN2b := ∀ (n : ℕ) (b : Bool), (n % 2 = b2n b)  ↔  n2b (n%2) = b

-- increment mod 2 is equivalent to negation
abbrev n2bMod2Inc := ∀ (n : ℕ), n2b ((n+1) % 2) = ¬(n2b (n%2))

-- xor of true is negation
abbrev xorTrue :=
  ∀ (b:Bool), true ^^ b = ¬b

-- xor of false is identity
abbrev xorFalse :=
  ∀ (b:Bool), false ^^ b = b

------------------------------------------------------------------------
-- functions
------------------------------------------------------------------------

-- count the number of bits that are true
abbrev count : List Bool → ℕ
  | []    => 0
  | x::xs => b2n x + count xs

-- theorem to prove:
-- In English: xorList returns true iff
-- there are an odd number of trues in the list.
--
-- Hint: sketch out a proof before applying proof rules.
--
-- There are multiple correct ways to approach this proof.
-- Some strategies will lead to short proofs, some to long
-- proofs.
--
-- Some of the lemmas above are not needed.
--

abbrev Q1 := Proof
  ⊢ ∀ (xs: List Bool), count xs % 2 = b2n (xorList xs)
  By Subst b2nMod2IffN2b Into Goal
  ⊢ ∀ (xs: List Bool), n2b (count xs % 2) = xorList xs
  By InductList
  { Subproof 1: "base"
      ⊢ n2b (count [] % 2) = xorList []
      By Subst count Into Goal
      ⊢ n2b (0 % 2) = xorList []
      By Subst xorList Into Goal
      ⊢ n2b (0 % 2) = false
      By Subst n2b Into Goal
      ⊢ false = false
      QED Logic
    Subproof 2: "inductive"
      Asm 2/1: Var (xs : List Bool)
      Asm 2/2: n2b (count xs % 2) = xorList xs
      Asm 2/3: Var (x:Bool)
      ⊢ n2b (count (x::xs) % 2) = xorList (x::xs)
      By Subst count Into Goal
      ⊢ n2b ((b2n x + count xs) % 2) = xorList (x::xs)
      By Subst xorList Into Goal
      ⊢ n2b ((b2n x + count xs) % 2) = x ^^ xorList xs
      By Cases x, ¬ x;
      { Subproof 2/1: "completeness"
          ⊢ x ∨ ¬ x
          QED Logic
        Subproof 2/2: "case 1"
          Asm 2/2/1: x
          By Subst b2n Into Goal Using Asm 2/2/1
          ⊢ n2b ((1 + count xs) % 2) = x ^^ xorList xs
          By Subst n2bMod2Inc Into Goal
          ⊢ ¬(n2b ((count xs) % 2)) = x ^^ xorList xs
          By Subst xorTrue Into Goal Using Asm 2/2/1
          ⊢ ¬(n2b ((count xs) % 2)) = ¬(xorList xs)
          By Subst Asm 2/2 Into Goal
          ⊢ ¬(xorList xs) = ¬(xorList xs)
          QED Logic
        Subproof 2/3: "case 2"
          Asm 2/3/1: ¬ x
          By Subst b2n Into Goal Using Asm 2/3/1
          ⊢ n2b ((0 + count xs) % 2) = x ^^ xorList xs
          By Assert Goal By Arith
          ⊢ n2b ((count xs) % 2) = x ^^ xorList xs
          By Subst xorFalse Into Goal Using Asm 2/3/1
          ⊢ n2b ((count xs) % 2) = xorList xs
          QED Asm 2/2
      }
  }
