import ECE208

open Graph

/-
 **Q2: Graph Formalization**
 *
 * Write predicate is8Graph that takes a graph as an argument and returns
 * true iff the edges of the graph form a figure 8.
 *
 * You may use the definitions and predicates from Init/Graph.lean
 *
 * Marking will be based on:
 *  1. correctness
 *  2. clarity (easy to understand)
 *  3. concision (short)
 -/

/-
 * There are many possible formalizations
 -/

----------------------------------------------------------------------
-- option 1
/-
 * `r` is the vertex at the intersection of the 2 cycles for the figure 8.
 * There are two outgoing edges from `r`.
 * Every other vertex has exactly one outgoing edge.
 * There is exactly one simple path between any pair of nodes.
 * The "one simple path" prevents DAGs, because a DAG will have multiple paths.
 * Saying that a path exists between any pair of nodes requires cycles.
 * We don't need a `v1≠v2` antecedent, because `[v]` is a path.
 -/

abbrev is8Graph (g : Graph) : Prop :=
  isGraph g ∧
  ∃! (r : Vertex), r ∈ vertices g ∧
   size (next r g) = 2 ∧
   (∀ (v : Vertex), v ∈ vertices g → v ≠ r → size (next v g) = 1) ∧
   (∀ (v1 v2 : Vertex), {v1,v2} ⊆ vertices g →
     ∃! (p : List Vertex), isSimplePathFromTo v1 v2 p g )

----------------------------------------------------------------------
-- option 2
/-
 * `r` is the vertex at the intersection of the 2 cycles for the figure 8.
 * There are two outgoing edges from `r`.
 * Every other vertex has exactly one outgoing edge.
 * There are two cycles.
 * The vertex `r` is in both cycles.
 * Every vertex except `r` is in exactly one cycle.
 * To make the cycles, we check for exactly one simple path from r to
 * the end vertex of the cycle and an edge from the end vertex back to `r`
 * The "one simple path" prevents DAGs, because a DAG will have multiple paths.
 -/

abbrev is8Graph (g : Graph) : Prop :=
  isGraph g ∧
  ∃! (r : Vertex), r ∈ vertices g ∧
   size (next r g) = 2 ∧
   (∀ (v : Vertex), v ∈ vertices g → v ≠ r → size (next v g) = 1) ∧
   (∃ (v1 v2 : Vertex),
     v1 ∈ vertices g ∧
     v2 ∈ vertices g ∧
     v1 ≠ v2 ∧
     ∃! (p1 : List Vertex), ∃! (p2 : List Vertex),
        inter p1 p2 = [r]
        isSimplePathFromTo r v1 p1 g ∧
        isSimplePathFromTo r v2 p2 g ∧
        (v1,r) ∈ edges g  ∧
        (v2,r) ∈ edges g  ∧
        (∀ (v : Vertex), v ∈ vertices g → mem v p1 ∨ mem v p2)

/-
Marking rules:
8 marks: correctness
    - is8Graph is true for all figure 8 graphs
    - is8Graph is false for all non figure 8 graphs
    - 2 cycles
    - the only vertex in both cycles is the centre/root
    - every vertex is in a cycle
    - every edge is in a cycle
8 marks: clarity
    - 8: very easy to understand
    - 6: had to draw a picture to understand
    - 4: difficult to understand even with a picture
    - 2: ambiguous
4 marks: concision
    - 4: no obvious way to make it more concise
    - 2: could be shortened
-/
