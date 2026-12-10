# Written on the Wall II — Conjecture 392f (`δ(G) ≥ 2`) in Lean 4

A complete, self-contained, 0-`sorry` Lean 4 proof of **Written on the Wall II Conjecture 392f** for all finite simple graphs with minimum degree $\delta(G) \ge 2$ (strictly strengthening the $\delta(G) \ge 3$ case in PR `#10155` and requiring neither connectivity nor $n > 2$).

## Theorem Proved

For every finite simple graph $G$ on vertex type $\alpha$ with $\delta(G) \ge 2$:
$$\gamma_2(G) \le \mu(G) + \mu\bigl(G[N(A_2)]\bigr) + \bigl|\{v \in V(G) : |N_G(v) \cap N(A_\delta)| = 1\}\bigr|,$$
where:
- $\gamma_2(G)$ is the 2-domination number (`kDominationNumber G 2`),
- $\mu(H)$ is the matching number (`matchingNumber H`),
- $A_\delta = \{v : \deg_G(v) = \delta(G)\}$, $A_2 = \{v : \deg_G(v) = 2\}$,
- $N(S) = \{v : \exists u \in S,\; G.\mathrm{Adj}\; u\; v\}$.

## Proof Overview

1. **Tutte–Berge Formula (`tutte_berge`):** Self-contained Lean 4 formalization of Lovász's (1975) induction proof, yielding $S \subseteq V(G)$ with
   $$|S| + \sum_{C \in \operatorname{comp}(G - S)} \left\lfloor \frac{|C|}{2} \right\rfloor \le \mu(G).$$
2. **Per-Component Maximum-Matching Reduction (`component_dom_bound`):** For each component $C$ of $G - S$, take a maximum matching $M_C$ of $G[N(A_2) \cap C]$, put $V(M_C)$ into $D$, and remove isolated $A_2$-vertices already 2-dominated by $S \cup V(M_C)$. On the remaining induced subgraph $H$, $I = N(A_2) \cap V(H)$ is an independent set disjoint from $A_2^H$.
3. **$\Phi$-Maximizing Constrained Partition (`phi_partition_bound`):** Pin $I \subseteq P$ and $A_2^H \subseteq Q$, and partition $W = V(H) \setminus (I \cup A_2^H) = W_0 \sqcup W_1$ to maximize
   $$\Phi(W_0, W_1) = M \cdot \bigl|\{x \in I_1 : \deg_{W_1}(x) \ge 1\}\bigr| + e_H(I \cup W_0,\; A_2^H \cup W_1).$$
   - $Q = A_2^H \cup W_1$ is always $(H, s)$-2-dominating.
   - $P \cup W_{\text{bad}}$ is always $(H, s)$-2-dominating, where every $w \in W_{\text{bad}}$ satisfies $\deg_I(w) = 1$ and $s(w) = 0$, implying $A_2 \neq \emptyset \Rightarrow \delta(G) = 2 \Rightarrow A_\delta = A_2 \Rightarrow W_{\text{bad}} \subseteq X \cap C$.
   - Choosing the smaller of $Q$ and $P \cup W_{\text{bad}}$ gives $|D_C| \le \lfloor |C|/2 \rfloor + |M_C| + |X \cap C|$.
4. **Global Assembly (`conjecture392f_of_minDegree_ge_two`):** Summing over disjoint components $C$ yields $\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |X|$.

## Files

- `GraphConjecture392f.lean` — Complete self-contained Lean 4 proof (Tutte–Berge + $\Phi$-maximization + main theorem + `#print axioms`).
- `TutteBerge.lean` — Standalone Tutte–Berge formalization module.

## Verification

Verified with Lean `v4.33.1` + Mathlib (0 errors, 0 warnings, 0 `sorry`):
```
'Wowii392f.conjecture392f_of_minDegree_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```
