# Mathematical Proof of WOWII Conjecture 392f for $\delta(G) \ge 2$

## Statement

Let $G = (V, E)$ be a finite simple graph with minimum degree $\delta(G) \ge 2$. Define:
- $\gamma_2(G)$: the **2-domination number** of $G$, i.e. the minimum cardinality of a set $D \subseteq V$ such that every $v \in V \setminus D$ has at least $2$ neighbors in $D$.
- $\mu(H)$: the **matching number** of a graph $H$ (maximum number of pairwise vertex-disjoint edges).
- $A_\delta = \{v \in V : \deg_G(v) = \delta(G)\}$ and $A_2 = \{v \in V : \deg_G(v) = 2\}$.
- $N(S) = \{v \in V : \exists u \in S,\; uv \in E\}$ for any $S \subseteq V$.
- $X = \{v \in V : |N_G(v) \cap N(A_\delta)| = 1\}$.

**Theorem (`conjecture392f.variants.minDegree_ge_two`).**
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |X|.$$

---

## How We Got Here

1. **Baseline ($\delta(G) \ge 3$):** By the Tutte–Berge formula, there exists a barrier $S \subseteq V$ such that $\mu(G) = |S| + \sum_{C} \lfloor |C|/2 \rfloor$, where $C$ ranges over the connected components of $G - S$. In any component $C$, taking a maximum-cut bipartition $(P, Q)$ ensures every vertex $v \in C$ has at least $\lceil \deg_C(v)/2 \rceil$ neighbors on the opposite side. If $\deg_G(v) \ge 3$, then either $v$ has neighbors in $S$ or $\deg_C(v) \ge 3$, so in all cases $v$ has at least $2$ neighbors outside its own side ($S \cup Q$ or $S \cup P$). Hence both $S \cup P$ and $S \cup Q$ are 2-dominating, giving $\gamma_2(G) \le |S| + \sum_C \lfloor |C|/2 \rfloor = \mu(G)$ without needing either correction term $\mu(G[N(A_2)])$ or $|X|$.
2. **The $\delta(G) = 2$ obstruction:** When $\delta(G) = 2$, a vertex $v \in A_2 \cap C$ with no neighbors in $S$ has $\deg_C(v) = 2$. In an arbitrary maximum cut $(P, Q)$, $v$ could end up with 1 neighbor in $P$ and 1 in $Q$, failing to be 2-dominated by $S \cup Q$ or $S \cup P$.
3. **Key breakthrough:** We must force every $v \in A_2 \cap C$ to have *both* neighbors on the opposite side — placing $A_2 \cap C$ in $Q$ and $N(A_2) \cap C$ in $P$. Two obstacles arise:
   - What if $N(A_2) \cap C$ has internal edges? Then we take a **maximum matching $M_C$ of $G[N(A_2) \cap C]$** and commit its $2|M_C|$ endpoints $U = V(M_C)$ directly into $D_C$! Each matched edge contributes $2 = \lfloor 2/2 \rfloor + 1$ vertices — paid for by $+1$ from $|M_C|$ in $\mu(G[N(A_2)])$.
   - After deleting $U$ and any degree-2 vertices $A_{2,\text{sat}} \subseteq A_2 \cap (C \setminus U)$ already 2-dominated by $S \cup U$, let $R = (C \setminus U) \setminus A_{2,\text{sat}}$ and $H = G[R]$. Then $I = N(A_2) \cap R$ is **independent** in $H$ and disjoint from $A_2' = A_2 \cap R$. Locking $I \subseteq P$ and $A_2' \subseteq Q$, we partition $W = R \setminus (A_2' \cup I)$ into $W_0 \sqcup W_1$ maximizing a lexicographic potential $\Phi(W_0)$ that first ensures every $x \in I$ with $\deg_{A_2'}(x) + s(x) = 1$ has a neighbor in $W_1$, and second maximizes the cut $e_H(P, Q)$.

---

## Detailed Proof

### Step 1: Tutte–Berge Barrier
By the Tutte–Berge formula — formalized in `GraphConjecture392f.lean` following L. Lovász, *"Three short proofs in graph theory"*, *Journal of Combinatorial Theory, Series B* 19(3):269–271 (1975), [doi:10.1016/0095-8956(75)90089-1](https://doi.org/10.1016/0095-8956(75)90089-1) (using induction on $|V(G)|$, hypomatchable / factor-critical graphs, and Gallai's lemma) — there exists $S \subseteq V$ such that
$$\mu(G) = |S| + \sum_{C \in \mathcal{C}(G - S)} \left\lfloor \frac{|C|}{2} \right\rfloor.$$
We construct $D = S \cup \bigcup_{C \in \mathcal{C}(G - S)} D_C$, where each $D_C \subseteq C$ is chosen independently per component $C$ so that:
1. Every $v \in C \setminus D_C$ has at least $2$ neighbors in $S \cup D_C$, and
2. $|D_C| \le \lfloor |C|/2 \rfloor + |M_C| + |X \cap C|$, where $M_C$ is a matching in $G[N(A_2) \cap C]$.

Since the components $C$ are pairwise disjoint, $\bigcup_C M_C$ is a valid matching in $G[N(A_2)]$, so $\sum_C |M_C| \le \mu(G[N(A_2)])$, and $\sum_C |X \cap C| \le |X|$. Summing over $C$ immediately yields $\gamma_2(G) \le |D| \le \mu(G) + \mu(G[N(A_2)]) + |X|$.

### Step 2: Maximum-Matching Reduction and Reduction to `phi_partition_bound`
Fix a component $C$ of $G - S$. Let $M_C$ be a maximum matching of $G[N(A_2) \cap C]$, let $U = V(M_C) \subseteq N(A_2) \cap C$ (so $|U| = 2|M_C|$), and for each $v \in C \setminus U$ let $s(v) = |N_G(v) \cap (S \cup U)|$ be its external domination count.

First remove the set $A_{2,\text{sat}} = \{v \in A_2 \cap (C \setminus U) : s(v) = 2\}$ of degree-2 vertices that are already 2-dominated by $S \cup U$ (so they never need to be added to $D_C$), and let $R = (C \setminus U) \setminus A_{2,\text{sat}}$ and $H = G[R]$.

Set $A_2' = A_2 \cap R$ and $I = N(A_2) \cap R$. (If $\delta(G) \ge 3$, then $A_2 = \emptyset$, $M_C = \emptyset$, $A_{2,\text{sat}} = A_2' = I = \emptyset$, and `phi_partition_bound` reduces directly to a standard maximum cut!)
- Because $M_C$ is maximum in $G[N(A_2) \cap C]$, $I$ is **independent** in $H$.
- Every $u \in A_2'$ has $\deg_G(u) = 2$ and $s(u) \le 1$, so $\deg_H(u) \ge 1$ (note that no neighbor of $u$ can lie in $A_{2,\text{sat}}$, since every vertex in $A_{2,\text{sat}}$ has both of its neighbors in $S \cup U$). Hence $u$ has a neighbor in $I$; since $I$ is independent, $u \notin I$. Therefore $A_2'$ and $I$ are **disjoint**, and every neighbor in $H$ of $u \in A_2'$ lies in $I$.
- Every $v \in R$ has $\deg_H(v) + s(v) = \deg_G(v) \ge 2$ (again because vertices of $A_{2,\text{sat}}$ have no neighbors in $R$), and every $v \in R \setminus A_2'$ has $\deg_H(v) + s(v) \ge 3$.
- Every $x \in I$ has a neighbor in $A_2$ (which lies in $A_2' \cup S \cup U$, since $A_{2,\text{sat}}$ has no neighbors in $R$), so $\deg_{A_2'}(x) + s(x) \ge 1$.

### Step 3: The $\Phi$-Maximizing Partition (`phi_partition_bound`)
Let $W = V(H) \setminus (A_2' \cup I)$, $I_1 = \{x \in I : \deg_{A_2'}(x) + s(x) = 1\}$, and $M = |V(H)|^2 + 1$.
For each $W_0 \subseteq W$, set $W_1 = W \setminus W_0$, $P = I \cup W_0$, $Q = A_2' \cup W_1$, and
$$\mathrm{sat}(W_0) = \left|\{x \in I_1 : N_H(x) \cap W_1 \neq \emptyset\}\right|, \qquad \Phi(W_0) = M \cdot \mathrm{sat}(W_0) + e_H(P, Q).$$
Choose $W_0 \subseteq W$ maximizing $\Phi(W_0)$.

1. **Every $x \in I_1$ has $\deg_W(x) \ge 2$:** Since $x \in I$ is disjoint from $A_2'$ and $I$ is independent, all neighbors of $x$ in $H$ lie in $A_2' \cup W$. Because $\deg_H(x) + s(x) \ge 3$ and $\deg_{A_2'}(x) + s(x) = 1$, we get $\deg_W(x) \ge 2$.
2. **$Q$ is $(H, s)$-2-dominating:**
   - If $x \in I \setminus I_1$, then $\deg_Q(x) + s(x) \ge \deg_{A_2'}(x) + s(x) \ge 2$.
   - If $x \in I_1$, then $x$ must have a neighbor in $W_1$ (otherwise moving any neighbor $w \in N_H(x) \cap W \subseteq W_0$ from $W_0$ to $W_1$ increases $\mathrm{sat}$ by at least $1$, increasing $\Phi$ by at least $M - |V(H)|^2 > 0$, contradicting maximality). Thus $\deg_Q(x) + s(x) \ge \deg_{A_2'}(x) + 1 + s(x) = 2$.
   - If $w \in W_0$, moving $w$ from $W_0$ to $W_1$ cannot decrease $\mathrm{sat}(W_0)$, so maximality of $\Phi$ forces $\deg_Q(w) \ge \deg_P(w)$. Since $w \notin A_2'$, $\deg_H(w) + s(w) \ge 3$, giving $\deg_Q(w) + s(w) \ge 2$.
3. **$P \cup W_{\text{bad}}$ is $(H, s)$-2-dominating, with $W_{\text{bad}} \subseteq X \cap C$:**
   - Every $u \in A_2'$ has all its $H$-neighbors in $I \subseteq P$, so $\deg_P(u) + s(u) = \deg_H(u) + s(u) \ge 2$.
   - For $w \in W_1$, suppose $\deg_P(w) + s(w) \le 1$. Since $\deg_H(w) + s(w) \ge 3$, we have $\deg_Q(w) \ge 2 > \deg_P(w)$, so moving $w$ from $W_1$ to $W_0$ strictly increases $e_H(P, Q)$. By maximality of $\Phi$, this move must strictly decrease $\mathrm{sat}(W_0)$, meaning $w$ is adjacent to some $x \in I_1 \subseteq I$. Together with $\deg_P(w) + s(w) \le 1$ and $I \subseteq P$, this forces:
     $$s(w) = 0 \qquad\text{and}\qquad |N_H(w) \cap I| = 1.$$
     Since $s(w) = 0$ means $w$ has no neighbors in $S \cup U$ (and $N(A_2) \cap C \subseteq U \cup I$), we have $|N_G(w) \cap N(A_2)| = |N_H(w) \cap I| = 1$. When $\delta(G) = 2$, $A_\delta = A_2$, so $w \in X \cap C$!
4. **Averaging the two dominating sets:** Set $W_{\text{bad}} = \{w \in W_1 : \deg_P(w) + s(w) < 2\} \subseteq X \cap C$. Both $D_1 = U \cup Q$ and $D_2 = U \cup P \cup W_{\text{bad}}$ 2-dominate $C$ together with $S$, and
   $$|D_1| + |D_2| = 2|U| + |V(H)| + |W_{\text{bad}}| = |C| + 2|M_C| + |W_{\text{bad}}|.$$
   Hence $D_C = \arg\min(|D_1|, |D_2|)$ satisfies
   $$|D_C| \le \left\lfloor \frac{|C|}{2} \right\rfloor + |M_C| + |W_{\text{bad}}| \le \left\lfloor \frac{|C|}{2} \right\rfloor + |M_C| + |X \cap C|.$$

---

## Status of the Remaining Case ($\delta(G) = 1$)

The full conjecture (`WrittenOnTheWallII.GraphConjecture392f.conjecture392f`) remains open for $\delta(G) = 1$ (graphs with leaves / pendant vertices). Extensive computational search (simulated annealing and exact $\gamma_2$ verification on $n \le 15$) found zero counterexamples, and the $\delta(G) = 1$ case reduces cleanly to graphs with $X = \emptyset$, but closing it requires a new argument since $A_\delta = A_1 \neq A_2$ and 2-domatic partitioning fails on general $\delta = 1$ graphs.
