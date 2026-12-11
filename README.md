# Formal Proof of WOWII Conjecture 392f for $\delta(G) \ge 2$

This repository contains a complete, self-contained, kernel-verified Lean 4 (`v4.35.0-rc2`) formal proof of **Written on the Wall II — Conjecture 392f** (`WrittenOnTheWallII.GraphConjecture392f` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean)) for **all finite simple graphs with minimum degree $\delta(G) \ge 2$**:

```lean
theorem conjecture392f.variants.minDegree_ge_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card
```

In standard graph-theoretic notation, for every finite simple graph $G$ with $\delta(G) \ge 2$:

$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + \left|\{v \in V(G) : |N(v) \cap N(A_\delta)| = 1\}\right|,$$

where $\gamma_2(G)$ is the 2-domination number, $\mu(H)$ is the matching number, $A_2 = \{v : \deg(v) = 2\}$, $A_\delta = \{v : \deg(v) = \delta(G)\}$, and $N(S) = \bigcup_{u \in S} N(u)$.

Note that this proof does not even require `G.Connected` or `2 < Fintype.card α`, and strictly strengthens the $\delta(G) \ge 3$ case (where $\gamma_2(G) \le \mu(G)$ already follows from Tutte–Berge + maximum cut) to all $\delta(G) \ge 2$. The $\delta(G) = 1$ case of the full conjecture remains open.

## Verification

```bash
lake exe cache get
lake build
```

`GraphConjecture392f.lean` and `Solution.lean` compile with **0 errors, 0 warnings, 0 `sorry`**, zero linter suppressions, and zero `maxHeartbeats` overrides. `#print axioms` reports only the standard Lean/Mathlib axioms:

```text
'WrittenOnTheWallII.GraphConjecture392f.conjecture392f.variants.minDegree_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Overview (and How We Got Here)

See [`PROOF.md`](PROOF.md) for the full mathematical exposition and discovery story. In short:

1. **Self-contained Tutte–Berge formula (`tutte_berge`):** Formalized from scratch following L. Lovász's short inductive proof (*"Three short proofs in graph theory"*, *J. Combin. Theory Ser. B* 19(3):269–271, 1975, [doi:10.1016/0095-8956(75)90089-1](https://doi.org/10.1016/0095-8956(75)90089-1)). This yields a Tutte–Berge barrier $S \subseteq V(G)$ such that
   $$\mu(G) = |S| + \sum_{C \in \mathcal{C}(G - S)} \left\lfloor \frac{|C|}{2} \right\rfloor.$$
2. **Why $\delta \ge 3$ is easy, and where $\delta = 2$ breaks:** For $\delta(G) \ge 3$, a standard maximum-cut bipartition $(P, Q)$ of each component $C$ of $G - S$ forces every vertex to have $\ge 2$ neighbors in $S$ or the opposite side, giving $\gamma_2(G) \le |S| + \sum_C \lfloor |C|/2 \rfloor = \mu(G)$. At $\delta(G) = 2$, degree-2 vertices inside $C$ can sit on the wrong side of a max-cut with only 1 neighbor on the other side.
3. **Maximum-matching reduction on $N(A_2) \cap C$:** Inside each component $C$ of $G - S$, take a maximum matching $M_C$ of $G[N(A_2) \cap C]$ and remove its endpoints $V(M_C)$ (putting $V(M_C)$ directly into our 2-dominating set, at net cost $|M_C|$ above $\lfloor |V(M_C)|/2 \rfloor = |M_C|$). The remaining set $W = C \setminus V(M_C)$ has $N(A_2) \cap W$ **independent** in $G$.
4. **$\Phi$-maximizing constrained partition (`phi_partition_bound`):** Set $s(v) = |N_G(v) \cap (S \cup V(M_C))|$ and first discard $A_{2,\text{sat}} = \{v \in A_2 \cap (C \setminus V(M_C)) : s(v) = 2\}$ (degree-2 vertices already 2-dominated by $S \cup V(M_C)$). On $H = G[(C \setminus V(M_C)) \setminus A_{2,\text{sat}}]$, every $u \in A_2' = A_2 \cap V(H)$ has $\deg_H(u) \ge 1$ and hence a neighbor in $I = N(A_2) \cap V(H)$ (which is independent in $H$), ensuring $A_2' \cap I = \emptyset$. Setting $W = V(H) \setminus (A_2' \cup I)$, partition $V(H)$ into $P = I \cup W_0$ and $Q = A_2' \cup (W \setminus W_0)$ by choosing $W_0 \subseteq W$ to maximize the lexicographic potential
   $$\Phi(W_0) = (|V(H)|^2 + 1)\,\mathrm{sat}(W_0) + e_H(I \cup W_0,\; A_2' \cup (W \setminus W_0)),$$
   where $\mathrm{sat}(W_0)$ counts vertices $x \in I$ with $\deg_{A_2'}(x) + s(x) = 1$ that have at least one neighbor in $W \setminus W_0$. By maximality of $\Phi$:
   - Every vertex in $P$ has $\ge 2$ neighbors in $S \cup V(M_C) \cup Q$, so $Q$ is a valid 2-dominating complement.
   - Every vertex in $Q$ has $\ge 2$ neighbors in $S \cup V(M_C) \cup P$, **except** possibly a set $W_{\text{bad}} \subseteq W \setminus W_0$ of vertices with $s(w) = 0$ and $|N_H(w) \cap I| = 1$ — which forces $W_{\text{bad}} \subseteq X \cap C$!
5. **Averaging the two 2-dominating complements:** Taking the smaller of $Q$ and $P \cup W_{\text{bad}}$ gives a component 2-dominating set $D_C$ of size at most
   $$|V(M_C)| + \left\lfloor \frac{|V(H)| + |W_{\text{bad}}|}{2} \right\rfloor \le \left\lfloor \frac{|C|}{2} \right\rfloor + |M_C| + |X \cap C|.$$
   Summing over all components $C$ of $G - S$ and adding $S$ yields
   $$\gamma_2(G) \le \left(|S| + \sum_C \left\lfloor \frac{|C|}{2} \right\rfloor\right) + \sum_C |M_C| + \sum_C |X \cap C| \le \mu(G) + \mu(G[N(A_2)]) + |X|.$$

## Repository Structure

- `Challenge.lean` — Advertised theorem statement and verbatim definitions (`IsKDominating`, `kDominationNumber`, `matchingNumber`) for Palomar Comparator.
- `GraphConjecture392f.lean` — Complete self-contained Lean 4 proof (Tutte–Berge + $\Phi$-partition + component bound + main theorem).
- `Solution.lean` — Exports the proved declarations matching `Challenge.lean`.
- `PROOF.md` — Full human-readable mathematical proof and notes on the remaining $\delta(G) = 1$ case.
- `comparator.json`, `formalization.yaml` — Palomar Registry verification metadata.

## License

Apache-2.0
