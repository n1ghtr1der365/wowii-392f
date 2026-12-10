module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-!
# Advertised Statement: `WrittenOnTheWallII.GraphConjecture392f.conjecture392f.variants.minDegree_ge_two`

For every finite simple graph $G$ with minimum degree $\delta(G) \ge 2$,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A_\delta)| = 1\}|,$$
where $\gamma_2(G)$ is the 2-domination number, $\mu(H)$ is the matching number of $H$,
$N(S)$ is the set of vertices adjacent to a vertex of $S$, $A_2$ is the set of vertices
of degree $2$, and $A_\delta$ is the set of vertices of minimum degree.

This statement matches `WrittenOnTheWallII.GraphConjecture392f.conjecture392f` in
`google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean`)
under the hypothesis `2 ≤ G.minDegree` (without even requiring `G.Connected` or `2 < Fintype.card α`),
with `SimpleGraph.IsKDominating`, `SimpleGraph.kDominationNumber`, and `SimpleGraph.matchingNumber`
reproduced verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Domination,Matching}.lean`.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture392f

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 392f](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
for graphs of minimum degree at least 2:

For any finite simple graph $G$ with $\delta(G) \ge 2$,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A_\delta)| = 1\}|.$$
-/
theorem conjecture392f.variants.minDegree_ge_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392f
