import ECE208

open List

------------------------------------------------------------------------
-- functions
------------------------------------------------------------------------

-- duplicate a value n times to make a list
abbrev dup : Ty → ℕ → List Ty
  | x, 0 => []
  | x, n+1 => x :: (dup x n)

-- shift a bit vector left by n bits
abbrev shl bv n := splice bv (dup false n)

-- define bv << n to be shl bv n
infixl:75 " << " => shl

-- test left shifting
#eval [true] << 0
#eval [true] << 1
#eval [true] << 2

------------------------------------------------------------------------
-- some lemmas and theorems
------------------------------------------------------------------------

-- a bit vector of falses is 0
abbrev bv2nDupFalseEq0 := ∀ (n : ℕ), bv2n (dup false n) = 0

-- a bit vector with false as the msb is the same as the bit vector
abbrev bv2nFalseInd := ∀ (bv : List Bool), bv2n (false::bv) = bv2n bv

-- shift left by n is multiply by 2^n
abbrev shlThm := ∀ (bv: List Bool) (n : ℕ), bv2n (bv << n) = bv2n bv * 2^n

------------------------------------------------------------------------
-- adder functions used to implement a multiplier
------------------------------------------------------------------------

-- full adder (fa) function
abbrev faFun (a b ci : Bool) : (Bool × Bool) :=
  let co := (a && b) || (b && ci) || (ci && a)
  let s  := (a ^^ (b ^^ ci))
  (co,s)

-- ripple carry adder as a function with carry in and carry out
-- This requires that the two input vectors are the same size.
-- If they have different sizes, it returns an empty list.
abbrev addFunCarry : (List Bool) → (List Bool) → Bool → (Bool × List Bool)
  | [], [], ci => (ci, [])
  | (a::av), (b::bv), ci =>
      let (cx,sv) := addFunCarry av bv ci
      let (co,s)  := faFun a b cx
      (co, s::sv)
  | _, _, ci => (ci,[])

-- ripple carry adder with the carry out pushed on the front of the
-- sum bit vector
abbrev addFun (av bv : List Bool) :=
  let (co,sv) := addFunCarry av bv false
  co :: sv

-- correctness of ripple carry adder
abbrev addFunThm := ∀ (av bv : List Bool), bv2n (addFun av bv) = bv2n av + bv2n bv

-- test the ripple carry adder
#eval (addFun [true] [true])
#eval (addFun [true,false] [false,true])

------------------------------------------------------------------------
-- multiplier
------------------------------------------------------------------------

-- this is a shift-add multiplier algorithm see samul.pdf for an explanation
abbrev mulFun : List Bool → List Bool → List Bool
  | av, []        => dup false (size av)
  | av, true::bv  => addFun (av << size bv) (mulFun av bv)
  | av, false::bv => false :: mulFun av bv

-- test the multiplier
#eval (mulFun [true] [true])
#eval bv2n (mulFun [false,true,true] [false,true,false])

-- prove the theorem
abbrev Q2 := Proof
  ⊢ ∀ (av bv : List Bool), bv2n (mulFun av bv) = bv2n av * bv2n bv
  By ForallElim Goal
  Asm 1: Var (av : List Bool)
  ⊢ ∀ (bv : List Bool), bv2n (mulFun av bv) = bv2n av * bv2n bv
  By InductList
  { Subproof 1: "base"
      ⊢ bv2n (mulFun av []) = bv2n av * bv2n []
      By Subst mulFun Into Goal
      ⊢ bv2n (dup false (size av)) = bv2n av * bv2n []
      By Subst bv2n Into Goal
      ⊢ bv2n (dup false (size av)) = bv2n av * 0
      By Subst bv2nDupFalseEq0 Into Goal
      ⊢ 0 = bv2n av * 0
      QED Arith
    Subproof 2: "inductive"
      Asm 2/1: Var (bv : List Bool)
      Asm 2/2: bv2n (mulFun av bv) = bv2n av * bv2n bv
      Asm 2/3: Var (b:Bool)
      ⊢ bv2n (mulFun av (b::bv)) = bv2n av * bv2n (b::bv)
      By Cases ¬ b, b
      { Subproof 2/1: "completeness"
          ⊢ b ∨ ¬ b
          QED Logic
        Subproof 2/2: "¬ b"
          Asm 2/1/1: ¬ b
          By Subst mulFun Into Goal Using Asm 2/1/1
          ⊢ bv2n (false :: mulFun av bv) = bv2n av * bv2n (b::bv)
          By Subst bv2nFalseInd Into Goal
          ⊢ bv2n (mulFun av bv) = bv2n av * bv2n (b::bv)
          By Subst bv2n Into Goal Using Asm 2/1/1
          ⊢ bv2n (mulFun av bv) = bv2n av * bv2n bv
          QED Asm 2/2
        Subproof 2/2: "b"
          Asm 2/1/2: b
          By Subst mulFun Into Goal Using Asm 2/1/2
          ⊢ bv2n (addFun (av << size bv) (mulFun av bv))  =  bv2n av * bv2n (b::bv)
          By Subst addFunThm Into Goal
          ⊢ bv2n (av << size bv) + bv2n (mulFun av bv)    =  bv2n av * bv2n (b::bv)
          By Subst bv2n Into Goal Using Asm 2/1/2
          ⊢ bv2n (av << size bv)  +  bv2n (mulFun av bv)  =  bv2n av * (2^(size bv) + bv2n bv)
          By Assert Goal By Arith
          ⊢ bv2n (av << size bv)  +  bv2n (mulFun av bv)  =  bv2n av * 2^(size bv)  +  bv2n av * bv2n bv
          By Subst Asm 2/2 Into Goal
          ⊢ bv2n (av << size bv)  +  bv2n av * bv2n bv    =  bv2n av * 2^(size bv)  +  bv2n av * bv2n bv
          By Assert Goal By Arith
          ⊢ bv2n (av << size bv) = bv2n av * 2^(size bv)
          By Subst shlThm Into Goal
          ⊢ bv2n av * 2^(size bv) = bv2n av * 2^(size bv)
          QED Logic
      }
  }
