import ECE208

open Graph

/-
 **Q3** Prove the theorem below
 * NOTES:
 *  1. When doing Elims on an assumption or lemma of form `∀ ... p1 → ... → pn → q`
 *     Your Using clause may skip the instantiations of the universally quantified variables.
 *     Your Using clause shall list all of the justifications for the antecedents `p1 ... pn`.
 *
 *  2. Potentially useful lemmas are listed in Init/Lemmas.lean
 -/

abbrev treeNumEdges := Proof
⊢ ∀ (g : Graph), isTree g →
    size (edges g) = size (vertices g) - 1
By InductStrongVertices
{ Subproof 1: "base"
      ⊢ isTree emptyGraph → size (edges emptyGraph) = size (vertices emptyGraph) - 1
    By Elims Goal
      Asm 1/1: isTree emptyGraph
    By Elims emptyNotTree
      Asm 1/2: ¬(isTree emptyGraph)
    QED Contradiction Asm 1/1, Asm 1/2
  Subproof 2: "induct"
      Asm 2/1: Var (g : Graph)
      Asm 2/2: ∀ (g1 : Graph), subgraphV g1 g → isTree g1 → size (edges g1) = size (vertices g1) - 1
      ⊢ isTree g → size (edges g) = size (vertices g) - 1
    By Elims Goal
      Asm 2/3: isTree g
      ⊢ size (edges g) = size (vertices g) - 1
    By Elims treeHasRoot Using g=g, Asm 2/3
      Asm 2/4: ∃ (r : Vertex), isRoot r g
    By ExistsElim Asm 2/4
      Asm 2/5: Var (r : Vertex)
      Asm 2/6: isRoot r g
    By SubstRev descrRootEqTree Into Goal Using Asm 2/3, Asm 2/6
      ⊢ size (edges (desc r g)) = size (vertices (desc r g)) - 1
    By Subst descNumVertices Into Goal Using Asm 2/3
      ⊢ size (edges (desc r g)) = (Sum c ∈ next r g, size (vertices (desc c g))) + 1 - 1
    By Assert Goal By Arith
      ⊢ size (edges (desc r g)) = (Sum c ∈ next r g, size (vertices (desc c g)))
    By Subst descrNumEdges Into Goal Using Asm 2/3
      ⊢ (Sum c ∈ next r g, size (edges (desc c g))) + size (next r g) =
        (Sum c ∈ next r g, size (vertices (desc c g)))
    By Elims impSumEq Using Goal
      ⊢ ∀ (c : Vertex), c ∈ next r g → size (edges (desc c g)) + 1 = size (vertices (desc c g))
    By Elims Goal
      Asm 2/7: Var (c : Vertex)
      Asm 2/8: c ∈ next r g
      ⊢ size (edges (desc c g)) + 1 = size (vertices (desc c g))
    By Elims rootInVertices Using Asm 2/6
      Asm 2/9: r ∈ vertices g
    By Elims descNextIsSubgraph Using Asm 2/3, Asm 2/7, Asm 2/8
      Asm 2/10: subgraphV (desc c g) g
    By Elims treeIsGraph Using Asm 2/3
      Asm 2/11: isGraph g
    By Elims nextInVertices Using Asm 2/11, Asm 2/9, Asm 2/8
      Asm 2/12: c ∈ vertices g
    By Elims descIsTree Using Asm 2/3, Asm 2/12
      Asm 2/13: isTree (desc c g)
    By Subst Asm 2/2 Into Goal Using Asm 2/10, Asm 2/13
      ⊢  size (vertices (desc c g)) - 1 + 1 = size (vertices (desc c g))
    QED Arith
}
