import ECE208
open Set
variable {Ty : Type}

/-
 * **NOTE:**
 * 1. Ignore the [BEq Ty] expressions below.  They do not affect the
 *    proof.  They are needed for technical reasons within Lean.  I'm
 *    trying to find a way to remove them, but haven't yet.
 * 2. The expression `size ∅` requires that we declare the type of the
 *    empty set.  So, we have to write `size (∅:Set Ty)`.
 -/


----------------------------------------------------------------------
-- **lemmas**
----------------------------------------------------------------------
-- intersection

abbrev memInter                   := ∀ (x:Ty) (s1 s2 : Set Ty), x ∈ (s1 ∩ s2)  ↔  x ∈ s1  ∧  x ∈ s2

abbrev interEmpty [BEq Ty]        := ∀ (s : Set Ty), ∅ ∩ s = ∅

abbrev interCommute [BEq Ty]      := ∀ (s1 s2 : Set Ty), s1 ∩ s2 = s2 ∩ s1

abbrev interAssoc [BEq Ty]        := ∀ (s1 s2 s3 : Set Ty), (s1 ∩ s2) ∩ s3 = s1 ∩ (s2 ∩ s3)

abbrev interMem [BEq Ty]          := ∀ (x : Ty) (s : Set Ty), x ∈ s    → ({x} ∩ s) = {x}

abbrev interNotMem [BEq Ty]       := ∀ (x : Ty) (s : Set Ty), ¬(x ∈ s) → ({x} ∩ s) = ∅

abbrev interEq [BEq Ty]           := ∀ (s1 s2 : Set Ty), (s1 = s2)  →  s1 ∩ s2 = s1

-- union

abbrev memUnion                   := ∀ (x:Ty) (s1 s2 : Set Ty), x ∈ (s1 ∪ s2)  ↔  x ∈ s1  ∨  x ∈ s2

abbrev unionEmpty [BEq Ty]        := ∀ (s : Set Ty), ∅ ∪ s = s

abbrev unionCommute [BEq Ty]      := ∀ (s1 s2 : Set Ty), s1 ∪ s2 = s2 ∪ s1

abbrev unionAssoc [BEq Ty]        := ∀ (s1 s2 s3 : Set Ty), (s1 ∪ s2) ∪ s3 = s1 ∪ (s2 ∪ s3)

abbrev unionMem [BEq Ty]          := ∀ (x : Ty) (s : Set Ty), x ∈ s → ({x} ∪ s) = s

abbrev unionEq [BEq Ty]           := ∀ (s1 s2 : Set Ty), (s1 = s2)  →  s1 ∪ s2 = s1

-- intersection and union

abbrev interUnionDistrib [BEq Ty] := ∀ (s1 s2 s3 : Set Ty), s1 ∩ (s2 ∪ s3) = (s1 ∩ s2) ∪ (s1 ∩ s3)

abbrev interMemUnion [BEq Ty]     := ∀ (x : Ty) (s1 s2 : Set Ty), x ∈ s2    → ({x} ∪ s1) ∩ s2 = {x} ∪ (s1 ∩ s2)

abbrev interNotMemUnion [BEq Ty]  := ∀ (x : Ty) (s1 s2 : Set Ty), ¬(x ∈ s2) → ({x} ∪ s1) ∩ s2 = s1 ∩ s2

abbrev unionMemUnion [BEq Ty]     := ∀ (x : Ty) (s1 s2 : Set Ty), x ∈ s2    → ({x} ∪ s1) ∪ s2 = s1 ∪ s2

-- size
abbrev sizeEmpty [BEq Ty]         := size (∅ : Set Ty) = 0

-- size and union

abbrev sizeUnionNotMem [BEq Ty]   := ∀ (x : Ty) (s : Set Ty), ¬(x ∈ s) → size ({x} ∪ s) = 1 + size s

abbrev sizeUnionMem [BEq Ty]      := ∀ (x : Ty) (s : Set Ty), x ∈ s    → size ({x} ∪ s) = size  s

----------------------------------------------------------------------
-- **proof**
----------------------------------------------------------------------

abbrev Q1 [BEq Ty] := Proof
  ⊢ ∀ (s1 s2 : Set Ty), size (s1 ∪ s2) = size s1 + size s2 - size (s1 ∩ s2)
  By Assert Goal By Logic
  ⊢ ∀ (s2 s1 : Set Ty), size (s1 ∪ s2) = size s1 + size s2 - size (s1 ∩ s2)
  By ForallElim Goal
  Asm 1: Var (s2 : Set Ty)
  ⊢ ∀ (s1 : Set Ty), size (s1 ∪ s2) = size s1 + size s2 - size (s1 ∩ s2)
  By InductSet
  { Subproof 1: "base"
      ⊢ size (∅ ∪ s2) = size (∅:Set Ty) + size s2 - size (∅ ∩ s2)
      By Subst unionEmpty Into Goal
      ⊢ size s2 = size (∅ : Set Ty) + size s2 - size (∅ ∩ s2)
      By Subst interEmpty Into Goal
      ⊢ size s2 = size (∅ : Set Ty) + size s2 - size (∅ : Set Ty)
      By Subst sizeEmpty Into Goal
      ⊢ size s2 = 0 + size s2 - 0
      QED Arith
    Subproof 2: "inductive"
      Asm 2/1: Var (s1 : Set Ty)
      Asm 2/2: size (s1 ∪ s2) = size s1 + size s2 - size (s1 ∩ s2)
      Asm 2/3: Var (x : Ty)
      Asm 2/4: ¬( x ∈ s1)
      ⊢ size (({x} ∪ s1) ∪ s2) = size ({x} ∪ s1) + size s2 - size (({x} ∪ s1) ∩ s2)
      By Subst sizeUnionNotMem Into Goal Using Asm 2/4
      ⊢ size (({x} ∪ s1) ∪ s2) = 1 + size s1 + size s2 - size (({x} ∪ s1) ∩ s2)
      By Cases (x ∈ s2), ¬(x ∈ s2);
      { Subproof 2/1: "completeness"
          ⊢ x ∈ s2 ∨ ¬(x ∈ s2)
          QED Logic
        Subproof 2/2: "case 1"
          Asm 2/2/1: x ∈ s2
          By Subst unionMemUnion Into Goal Using Asm 2/2/1
          ⊢ size (s1 ∪ s2) = 1 + size s1 + size s2 - size (({x} ∪ s1) ∩ s2)
          By Subst interMemUnion Into Goal Using Asm 2/2/1
          ⊢ size (s1 ∪ s2) = 1 + size s1 + size s2 - size ({x} ∪ (s1 ∩ s2))
          By Assert ¬( x ∈ (s1 ∩ s2));
          { Subproof 2/2/1: "prove assert"
              ⊢ ¬( x ∈ (s1 ∩ s2))
              By NotElim Goal
              Asm 2/2/1/1: x ∈ s1 ∩ s2
              ⊢ false
              By Elims memInter Using Asm 2/2/1/1
              Asm 2/2/1/2: x ∈ s1
              Asm 2/2/1/3: x ∈ s2
              QED Contradiction Asm 2/4, Asm 2/2/1/2
            Subproof 2/2/2: "use assert"
              Asm 2/2/2/1: ¬( x ∈ (s1 ∩ s2))
              By Subst sizeUnionNotMem Into Goal Using Asm 2/2/2/1
              ⊢ size (s1 ∪ s2) = 1 + size s1 + size s2 - (1 + size (s1 ∩ s2))
              By Assert Goal By Arith
              ⊢ size (s1 ∪ s2) = size s1 + size s2 - size (s1 ∩ s2)
              QED Asm 2/2
          }
        Subproof 2/3: "case 2"
          Asm 2/3/1: ¬(x ∈ s2)
          By Subst unionAssoc Into Goal
          ⊢ size ({x} ∪ (s1 ∪ s2)) = 1 + size s1 + size s2 - size (({x} ∪ s1) ∩ s2)
          By Assert ¬( x ∈ (s1 ∪ s2));
          { Subproof 2/3/1: "prove assert"
              ⊢ ¬( x ∈ (s1 ∪ s2))
              By NotElim Goal
              Asm 2/3/1/1: x ∈ s1 ∪ s2
              ⊢ false
              By Elims memUnion Using x=x, s1=s1, s2=s2, Asm 2/2/1/1
              Asm 2/3/1/2: x ∈ s1 ∨ x ∈ s2
              By OrElimRight Asm 2/3/1/2 Using Asm 2/4
              Asm 2/3/1/3: x ∈ s2
              QED Contradiction Asm 2/3/1
            Subproof 2/3/2: "use assert"
              Asm 2/3/2/1: ¬( x ∈ (s1 ∪ s2))
              By Subst sizeUnionNotMem Into Goal Using Asm 2/3/2/1
              ⊢ 1 + size (s1 ∪ s2) = 1 + size s1 + size s2 - size (({x} ∪ s1) ∩ s2)
              By Subst interNotMemUnion Into Goal Using Asm 2/3/1
              ⊢ 1 + size (s1 ∪ s2) = 1 + size s1 + size s2 - size (s1 ∩ s2)
              By Assert Goal By Arith
              ⊢ size (s1 ∪ s2) = size s1 + size s2 - size (s1 ∩ s2)
              QED Asm 2/2
          }
      }
  }
