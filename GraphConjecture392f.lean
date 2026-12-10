module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# Written on the Wall II - Conjecture 392f (Proof for `2 ≤ G.minDegree`)

This file gives a complete, self-contained, 0-`sorry` Lean 4 proof of
`WrittenOnTheWallII.GraphConjecture392f.conjecture392f.variants.minDegree_ge_two`:
for every finite simple graph `G` with minimum degree `δ(G) ≥ 2`,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A_\delta)| = 1\}|.$$

The proof combines:
1. A self-contained formalization of the Tutte–Berge formula (Lovász 1975).
2. A maximum-matching reduction on `G[N(A_2) ∩ C]` for each component `C` of `G - S`.
3. A `Φ`-maximizing constrained partition of the remaining vertices `W`, yielding two
   valid 2-dominating sets `Q` and `P ∪ W_bad` with `W_bad ⊆ X ∩ C`.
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

open Finset SimpleGraph

namespace Wowii392f

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma kDominationNumber_le_of_isKDominating (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} {D : Finset α} (hD : G.IsKDominating k D) : G.kDominationNumber k ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-! ## Part 2: Edge-Matchings & Tutte–Berge Formula (Lovász 1975) -/

def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

def IsCovered (M : Finset (Sym2 α)) (v : α) : Prop :=
  ∃ e ∈ M, v ∈ e

noncomputable def coveredSet (M : Finset (Sym2 α)) : Finset α :=
  by classical exact M.biUnion Sym2.toFinset

omit [Fintype α] in
lemma mem_coveredSet_iff (M : Finset (Sym2 α)) (v : α) :
    v ∈ coveredSet M ↔ IsCovered M v := by
  classical
  simp only [coveredSet, Finset.mem_biUnion, Sym2.mem_toFinset, IsCovered]

omit [Fintype α] in
lemma card_coveredSet (G : SimpleGraph α) {M : Finset (Sym2 α)} (hM : IsEdgeMatching G M) :
    (coveredSet M).card = 2 * M.card := by
  classical
  have hdisj : (M : Set (Sym2 α)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    rcases hM.2 e₁ he₁ e₂ he₂ with rfl | hdisj
    · exact hne rfl
    · exact hdisj v ⟨hv₁, hv₂⟩
  have hcard2 : ∀ e ∈ M, e.toFinset.card = 2 := by
    intro e he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 e he))
  rw [coveredSet, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard2,
    Finset.sum_const, smul_eq_mul]
  omega

lemma card_le_half_of_isEdgeMatching (G : SimpleGraph α) {M : Finset (Sym2 α)}
    (hM : IsEdgeMatching G M) : 2 * M.card ≤ Fintype.card α := by
  rw [← card_coveredSet G hM]
  exact Finset.card_le_univ _

noncomputable def matchingNumNat (G : SimpleGraph α) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = k}

lemma matchingNumNat_bddAbove (G : SimpleGraph α) :
    BddAbove {k : ℕ | ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = k} := by
  refine ⟨Fintype.card α, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have := card_le_half_of_isEdgeMatching G hM
  omega

omit [Fintype α] [DecidableEq α] in
lemma isEdgeMatching_empty (G : SimpleGraph α) : IsEdgeMatching G ∅ :=
  ⟨by simp, by simp⟩

omit [Fintype α] [DecidableEq α] in
lemma matchingNumNat_nonempty (G : SimpleGraph α) :
    ({k : ℕ | ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = k}).Nonempty :=
  ⟨0, ∅, isEdgeMatching_empty G, rfl⟩

lemma card_le_matchingNumNat (G : SimpleGraph α) {M : Finset (Sym2 α)}
    (hM : IsEdgeMatching G M) : M.card ≤ matchingNumNat G :=
  le_csSup (matchingNumNat_bddAbove G) ⟨M, hM, rfl⟩

lemma exists_max_matching (G : SimpleGraph α) :
    ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = matchingNumNat G :=
  Nat.sSup_mem (matchingNumNat_nonempty G) (matchingNumNat_bddAbove G)

omit [Fintype α] [DecidableEq α] in
lemma isEdgeMatching_subset (G : SimpleGraph α) {M M' : Finset (Sym2 α)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) : IsEdgeMatching G M' :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

omit [Fintype α] in
lemma isEdgeMatching_insert (G : SimpleGraph α) {M : Finset (Sym2 α)} {u v : α}
    (hM : IsEdgeMatching G M) (hadj : G.Adj u v)
    (hu : ¬ IsCovered M u) (hv : ¬ IsCovered M v) :
    IsEdgeMatching G (insert s(u, v) M) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heM
    · exact hadj
    · exact hM.1 e heM
  · intro e₁ he₁ e₂ he₂
    rcases Finset.mem_insert.mp he₁ with rfl | h₁ <;>
    rcases Finset.mem_insert.mp he₂ with rfl | h₂
    · exact Or.inl rfl
    · right; intro x ⟨hx1, hx2⟩
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl
      · exact hu ⟨e₂, h₂, hx2⟩
      · exact hv ⟨e₂, h₂, hx2⟩
    · right; intro x ⟨hx1, hx2⟩
      rcases Sym2.mem_iff.mp hx2 with rfl | rfl
      · exact hu ⟨e₁, h₁, hx1⟩
      · exact hv ⟨e₁, h₁, hx1⟩
    · exact hM.2 e₁ h₁ e₂ h₂

omit [Fintype α] [DecidableEq α] in
lemma exists_unique_partner (G : SimpleGraph α) {M : Finset (Sym2 α)} (hM : IsEdgeMatching G M)
    {v : α} (hv : IsCovered M v) :
    ∃! w : α, s(v, w) ∈ M := by
  rcases hv with ⟨e, heM, hve⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  refine ⟨w, heM, ?_⟩
  intro w' hw'
  rcases hM.2 s(v, w') hw' s(v, w) heM with heq | hdisj
  · exact (Sym2.eq_iff.mp heq).elim (fun h => h.2) (fun h => by
      have hne : v ≠ w := G.ne_of_adj (hM.1 s(v, w) heM)
      exact absurd h.1 hne)
  · exact absurd ⟨Sym2.mem_mk_left v w', Sym2.mem_mk_left v w⟩ (hdisj v)

/-- Bridge between `matchingNumNat` (over `Finset (Sym2 α)`) and `matchingNumber` (over `Subgraph G`). -/
lemma matchingNumNat_cast_le_matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] :
    (matchingNumNat G : ℝ) ≤ matchingNumber G := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_max_matching G
  let Msub : Subgraph G :=
    { verts := (coveredSet M : Set α)
      Adj := fun u v => s(u, v) ∈ M
      adj_sub := fun {u v} h => hM.1 s(u, v) h
      edge_vert := fun {u v} h => (mem_coveredSet_iff M u).mpr ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩ }
  have hMsub : Msub.IsMatching := by
    intro v hv
    have hcov : IsCovered M v := (mem_coveredSet_iff M v).mp hv
    obtain ⟨w, hvw, huniq⟩ := exists_unique_partner G hM hcov
    refine ⟨w, hvw, fun w' hvw' => huniq w' hvw'⟩
  have hedge_eq : Msub.edgeSet.toFinset = M := by
    ext e
    rw [Set.mem_toFinset]
    induction e using Sym2.ind with
    | _ u v => rfl
  have hbdd : BddAbove (Set.image (fun M' : Subgraph G => (M'.edgeSet.toFinset.card : ℝ))
      {M' : Subgraph G | M'.IsMatching}) := by
    refine ⟨(Fintype.card (Sym2 α) : ℝ), ?_⟩
    rintro _ ⟨M', _, rfl⟩
    change (M'.edgeSet.toFinset.card : ℝ) ≤ (Fintype.card (Sym2 α) : ℝ)
    exact_mod_cast Finset.card_le_univ M'.edgeSet.toFinset
  rw [← hcard, ← hedge_eq]
  exact le_csSup hbdd ⟨Msub, hMsub, rfl⟩

lemma alternating_flip_of_covered_not_covered (G : SimpleGraph α)
    {M₁ M₂ : Finset (Sym2 α)} (hM₁ : IsEdgeMatching G M₁) (hM₂ : IsEdgeMatching G M₂)
    {z : α} (hz₁ : IsCovered M₁ z) (hz₂ : ¬ IsCovered M₂ z) :
    ∃ M₂' : Finset (Sym2 α), IsEdgeMatching G M₂' ∧
      (M₂'.card = M₂.card + 1 ∨
        (M₂'.card = M₂.card ∧ (M₁ ∩ M₂).card < (M₁ ∩ M₂').card ∧
          ∀ w : α, w ≠ z → ¬ IsCovered M₂ w → ¬ IsCovered M₂' w)) := by
  classical
  suffices ∀ (k : ℕ) (M₁ M₂ : Finset (Sym2 α)), M₁.card + M₂.card ≤ k →
      IsEdgeMatching G M₁ → IsEdgeMatching G M₂ →
      ∀ z : α, IsCovered M₁ z → ¬ IsCovered M₂ z →
      ∃ M₂' : Finset (Sym2 α), IsEdgeMatching G M₂' ∧
        (∀ e ∈ M₂', e ∈ M₁ ∨ e ∈ M₂) ∧
        (M₂'.card = M₂.card + 1 ∨
          (M₂'.card = M₂.card ∧ (M₁ ∩ M₂).card < (M₁ ∩ M₂').card ∧
            ∀ w : α, w ≠ z → ¬ IsCovered M₂ w → ¬ IsCovered M₂' w)) by
    obtain ⟨M₂', h1, _, h3⟩ := this (M₁.card + M₂.card) M₁ M₂ le_rfl hM₁ hM₂ z hz₁ hz₂
    exact ⟨M₂', h1, h3⟩
  intro k
  induction k with
  | zero =>
    intro M₁ M₂ hk _ _ z hz₁ _
    rcases hz₁ with ⟨e, he, _⟩
    have : 1 ≤ M₁.card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  | succ k ih =>
    intro M₁ M₂ hk hM₁ hM₂ z hz₁ hz₂
    obtain ⟨a, hza, _⟩ := exists_unique_partner G hM₁ hz₁
    have hadj_za : G.Adj z a := hM₁.1 s(z, a) hza
    have hne_za : z ≠ a := G.ne_of_adj hadj_za
    have hza_not_M₂ : s(z, a) ∉ M₂ := fun h => hz₂ ⟨s(z, a), h, Sym2.mem_mk_left z a⟩
    by_cases ha₂ : IsCovered M₂ a
    · obtain ⟨b, hab, _⟩ := exists_unique_partner G hM₂ ha₂
      have hadj_ab : G.Adj a b := hM₂.1 s(a, b) hab
      have hne_ab : a ≠ b := G.ne_of_adj hadj_ab
      have hne_zb : z ≠ b := fun h => hz₂ ⟨s(a, b), hab, h ▸ Sym2.mem_mk_right a b⟩
      have hab_not_M₁ : s(a, b) ∉ M₁ := by
        intro h
        rcases hM₁.2 s(z, a) hza s(a, b) h with heq | hdisj
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_za h1
          · exact hne_zb h1
        · exact hdisj a ⟨Sym2.mem_mk_right z a, Sym2.mem_mk_left a b⟩
      let M₁' := M₁.erase s(z, a)
      let M₂_er := M₂.erase s(a, b)
      have hM₁' : IsEdgeMatching G M₁' := isEdgeMatching_subset G hM₁ (Finset.erase_subset _ _)
      have hM₂_er : IsEdgeMatching G M₂_er := isEdgeMatching_subset G hM₂ (Finset.erase_subset _ _)
      have hpos1 : 1 ≤ M₁.card := Finset.card_pos.mpr ⟨s(z, a), hza⟩
      have hpos2 : 1 ≤ M₂.card := Finset.card_pos.mpr ⟨s(a, b), hab⟩
      have hcard_lt : M₁'.card + M₂_er.card ≤ k := by
        have h1 : M₁'.card = M₁.card - 1 := Finset.card_erase_of_mem hza
        have h2 : M₂_er.card = M₂.card - 1 := Finset.card_erase_of_mem hab
        omega
      have hz_not_M₂_er : ¬ IsCovered M₂_er z := fun ⟨e, he, hze⟩ =>
        hz₂ ⟨e, Finset.mem_of_mem_erase he, hze⟩
      have ha_not_M₂_er : ¬ IsCovered M₂_er a := by
        rintro ⟨e, he, hae⟩
        rcases hM₂.2 e (Finset.mem_of_mem_erase he) s(a, b) hab with rfl | hdisj
        · exact (Finset.mem_erase.mp he).1 rfl
        · exact hdisj a ⟨hae, Sym2.mem_mk_left a b⟩
      have hb_not_M₂_er : ¬ IsCovered M₂_er b := by
        rintro ⟨e, he, hbe⟩
        rcases hM₂.2 e (Finset.mem_of_mem_erase he) s(a, b) hab with rfl | hdisj
        · exact (Finset.mem_erase.mp he).1 rfl
        · exact hdisj b ⟨hbe, Sym2.mem_mk_right a b⟩
      have hz_not_M₁' : ¬ IsCovered M₁' z := by
        rintro ⟨e, he, hze⟩
        rcases hM₁.2 e (Finset.mem_of_mem_erase he) s(z, a) hza with rfl | hdisj
        · exact (Finset.mem_erase.mp he).1 rfl
        · exact hdisj z ⟨hze, Sym2.mem_mk_left z a⟩
      have ha_not_M₁' : ¬ IsCovered M₁' a := by
        rintro ⟨e, he, hae⟩
        rcases hM₁.2 e (Finset.mem_of_mem_erase he) s(z, a) hza with rfl | hdisj
        · exact (Finset.mem_erase.mp he).1 rfl
        · exact hdisj a ⟨hae, Sym2.mem_mk_right z a⟩
      have hinter_eq : M₁' ∩ M₂_er = M₁ ∩ M₂ := by
        ext e
        simp only [M₁', M₂_er, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨?_, h1⟩, ⟨?_, h2⟩⟩
          · rintro rfl; exact hza_not_M₂ h2
          · rintro rfl; exact hab_not_M₁ h1
      by_cases hb₁ : IsCovered M₁' b
      · obtain ⟨M₂_rec, hrec_m, hrec_sub, hrec_res⟩ :=
          ih M₁' M₂_er hcard_lt hM₁' hM₂_er b hb₁ hb_not_M₂_er
        have hz_not_rec : ¬ IsCovered M₂_rec z := by
          rintro ⟨e, he, hze⟩
          rcases hrec_sub e he with h1 | h2
          · exact hz_not_M₁' ⟨e, h1, hze⟩
          · exact hz_not_M₂_er ⟨e, h2, hze⟩
        have ha_not_rec : ¬ IsCovered M₂_rec a := by
          rintro ⟨e, he, hae⟩
          rcases hrec_sub e he with h1 | h2
          · exact ha_not_M₁' ⟨e, h1, hae⟩
          · exact ha_not_M₂_er ⟨e, h2, hae⟩
        have hza_not_rec : s(z, a) ∉ M₂_rec :=
          fun h => hz_not_rec ⟨s(z, a), h, Sym2.mem_mk_left z a⟩
        refine ⟨insert s(z, a) M₂_rec,
          isEdgeMatching_insert G hrec_m hadj_za hz_not_rec ha_not_rec, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he_rec
          · exact Or.inl hza
          · rcases hrec_sub e he_rec with h1 | h2
            · exact Or.inl (Finset.mem_of_mem_erase h1)
            · exact Or.inr (Finset.mem_of_mem_erase h2)
        · rcases hrec_res with hcard_inc | ⟨hcard_eq, hrec_inter, hrec_uncov⟩
          · left
            rw [Finset.card_insert_of_notMem hza_not_rec, hcard_inc, Finset.card_erase_of_mem hab]
            omega
          · right
            refine ⟨?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hza_not_rec, hcard_eq, Finset.card_erase_of_mem hab]
              omega
            · have hsub_inter : M₁' ∩ M₂_rec ⊆ M₁ ∩ insert s(z, a) M₂_rec := by
                intro e he
                rw [Finset.mem_inter] at he ⊢
                exact ⟨Finset.mem_of_mem_erase he.1, Finset.mem_insert_of_mem he.2⟩
              have hza_in : s(z, a) ∈ M₁ ∩ insert s(z, a) M₂_rec :=
                Finset.mem_inter.mpr ⟨hza, Finset.mem_insert_self _ _⟩
              have hza_not_in : s(z, a) ∉ M₁' ∩ M₂_rec :=
                fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
              have hlt : (M₁' ∩ M₂_rec).card < (M₁ ∩ insert s(z, a) M₂_rec).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_inter, fun heq =>
                  hza_not_in (heq ▸ hza_in)⟩)
              rw [← hinter_eq]
              omega
            · intro w hwz hw₂
              rintro ⟨e, he, hwe⟩
              rcases Finset.mem_insert.mp he with rfl | he_rec
              · rcases Sym2.mem_iff.mp hwe with h1 | h2
                · exact hwz h1
                · exact hw₂ ⟨s(a, b), hab, h2 ▸ Sym2.mem_mk_left a b⟩
              · have hwb : w ≠ b := fun h => hw₂ ⟨s(a, b), hab, h ▸ Sym2.mem_mk_right a b⟩
                have hw_er : ¬ IsCovered M₂_er w := fun ⟨e', he', hwe'⟩ =>
                  hw₂ ⟨e', Finset.mem_of_mem_erase he', hwe'⟩
                exact hrec_uncov w hwb hw_er ⟨e, he_rec, hwe⟩
      · have hza_not_er : s(z, a) ∉ M₂_er :=
          fun h => hz_not_M₂_er ⟨s(z, a), h, Sym2.mem_mk_left z a⟩
        refine ⟨insert s(z, a) M₂_er,
          isEdgeMatching_insert G hM₂_er hadj_za hz_not_M₂_er ha_not_M₂_er, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he_er
          · exact Or.inl hza
          · exact Or.inr (Finset.mem_of_mem_erase he_er)
        · right
          refine ⟨?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hza_not_er, Finset.card_erase_of_mem hab]
            omega
          · have hsub_inter : M₁' ∩ M₂_er ⊆ M₁ ∩ insert s(z, a) M₂_er := by
              intro e he
              rw [Finset.mem_inter] at he ⊢
              exact ⟨Finset.mem_of_mem_erase he.1, Finset.mem_insert_of_mem he.2⟩
            have hza_in : s(z, a) ∈ M₁ ∩ insert s(z, a) M₂_er :=
              Finset.mem_inter.mpr ⟨hza, Finset.mem_insert_self _ _⟩
            have hza_not_in : s(z, a) ∉ M₁' ∩ M₂_er :=
              fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
            rw [← hinter_eq]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_inter, fun heq =>
              hza_not_in (heq ▸ hza_in)⟩)
          · intro w hwz hw₂
            rintro ⟨e, he, hwe⟩
            rcases Finset.mem_insert.mp he with rfl | he_er
            · rcases Sym2.mem_iff.mp hwe with h1 | h2
              · exact hwz h1
              · exact hw₂ ⟨s(a, b), hab, h2 ▸ Sym2.mem_mk_left a b⟩
            · exact hw₂ ⟨e, Finset.mem_of_mem_erase he_er, hwe⟩
    · refine ⟨insert s(z, a) M₂, isEdgeMatching_insert G hM₂ hadj_za hz₂ ha₂, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM₂
        · exact Or.inl hza
        · exact Or.inr heM₂
      · left
        exact Finset.card_insert_of_notMem hza_not_M₂

lemma half_card_le_matchingNumNat_of_every_vertex_missable (G : SimpleGraph α)
    (hconn : G.Connected)
    (hmiss : ∀ w : α, ∃ M : Finset (Sym2 α),
      IsEdgeMatching G M ∧ M.card = matchingNumNat G ∧ ¬ IsCovered M w) :
    Fintype.card α / 2 ≤ matchingNumNat G := by
  classical
  by_contra hlt
  push Not at hlt
  have hgap : 2 * matchingNumNat G + 2 ≤ Fintype.card α := by omega
  have htwo : ∀ M : Finset (Sym2 α), IsEdgeMatching G M → M.card = matchingNumNat G →
      ∃ u v : α, u ≠ v ∧ ¬ IsCovered M u ∧ ¬ IsCovered M v := by
    intro M hM hcard
    have hcov : (coveredSet M).card = 2 * matchingNumNat G := by
      rw [card_coveredSet G hM, hcard]
    have hcompl : 2 ≤ (Finset.univ \ coveredSet M).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcov]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ coveredSet M).card)
    rw [Finset.mem_sdiff, mem_coveredSet_iff] at hu hv
    exact ⟨u, v, huv, hu.2, hv.2⟩
  let P : ℕ → Prop := fun d =>
    ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = matchingNumNat G ∧
      ∃ u v : α, u ≠ v ∧ ¬ IsCovered M u ∧ ¬ IsCovered M v ∧ G.dist u v = d
  have hP_ex : ∃ d, P d := by
    obtain ⟨M, hM, hcard⟩ := exists_max_matching G
    obtain ⟨u, v, huv, hu, hv⟩ := htwo M hM hcard
    exact ⟨G.dist u v, M, hM, hcard, u, v, huv, hu, hv, rfl⟩
  let d := Nat.find hP_ex
  obtain ⟨M, hM, hcardM, u, v, huv, huM, hvM, hdist⟩ := Nat.find_spec hP_ex
  have hd_min : ∀ d' < d, ¬ P d' := fun d' hd' => Nat.find_min hP_ex hd'
  have hreach : G.Reachable u v := hconn u v
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : G.dist u v = 0 := by omega
    exact huv ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right (not_not.mpr hreach))
  have hnot_adj : ¬ G.Adj u v := by
    intro hadj
    have hM' := isEdgeMatching_insert G hM hadj huM hvM
    have hnotmem : s(u, v) ∉ M := fun h => huM ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
    have hle := card_le_matchingNumNat G hM'
    rw [Finset.card_insert_of_notMem hnotmem, hcardM] at hle
    omega
  obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
  rw [hdist] at hp_len
  cases p with
  | nil => simp at hp_len; omega
  | @cons _ w _ hadj_uw q =>
    simp only [Walk.length_cons] at hp_len
    have hw_ne_u : w ≠ u := (G.ne_of_adj hadj_uw).symm
    have hw_ne_v : w ≠ v := by
      rintro rfl
      exact hnot_adj hadj_uw
    have hdist_uw : G.dist u w < d := by
      have h1 : G.dist u w ≤ 1 := by
        have := G.dist_le (Walk.cons hadj_uw Walk.nil)
        simpa using this
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt2
        have hd1 : d = 1 := by omega
        have hq0 : q.length = 0 := by omega
        cases q with
        | nil => exact hnot_adj hadj_uw
        | cons _ _ => simp at hq0
      omega
    have hdist_wv : G.dist w v < d := by
      have h1 : G.dist w v ≤ q.length := G.dist_le q
      omega
    let S_miss : Finset (Finset (Sym2 α)) :=
      Finset.univ.filter fun M' =>
        IsEdgeMatching G M' ∧ M'.card = matchingNumNat G ∧ ¬ IsCovered M' w
    have hS_ne : S_miss.Nonempty := by
      obtain ⟨M₀, hM₀, hcard₀, hw₀⟩ := hmiss w
      exact ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀, hcard₀, hw₀⟩⟩
    obtain ⟨M', hM'_mem, hM'_max⟩ := S_miss.exists_max_image (fun M' => (M ∩ M').card) hS_ne
    rw [Finset.mem_filter] at hM'_mem
    obtain ⟨_, hM', hcardM', hwM'⟩ := hM'_mem
    have huM' : IsCovered M' u := by
      by_contra hnu
      exact hd_min (G.dist u w) hdist_uw
        ⟨M', hM', hcardM', u, w, hw_ne_u.symm, hnu, hwM', rfl⟩
    have hvM' : IsCovered M' v := by
      by_contra hnv
      exact hd_min (G.dist w v) hdist_wv
        ⟨M', hM', hcardM', w, v, hw_ne_v, hwM', hnv, rfl⟩
    have hcard_eq : (coveredSet M).card = (coveredSet M').card := by
      rw [card_coveredSet G hM, card_coveredSet G hM', hcardM, hcardM']
    have hcard_sdiff_eq : (coveredSet M \ coveredSet M').card = (coveredSet M' \ coveredSet M).card := by
      have h1 := Finset.card_sdiff_add_card_inter (coveredSet M) (coveredSet M')
      have h2 := Finset.card_sdiff_add_card_inter (coveredSet M') (coveredSet M)
      rw [Finset.inter_comm] at h2
      omega
    have huB : u ∈ coveredSet M' \ coveredSet M := by
      rw [Finset.mem_sdiff, mem_coveredSet_iff, mem_coveredSet_iff]
      exact ⟨huM', huM⟩
    have hvB : v ∈ coveredSet M' \ coveredSet M := by
      rw [Finset.mem_sdiff, mem_coveredSet_iff, mem_coveredSet_iff]
      exact ⟨hvM', hvM⟩
    have hB_ge2 : 2 ≤ (coveredSet M' \ coveredSet M).card := by
      have hsub : ({u, v} : Finset α) ⊆ coveredSet M' \ coveredSet M := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huB
        · rcases Finset.mem_singleton.mp hx' with rfl; exact hvB
      have := Finset.card_le_card hsub
      rw [Finset.card_pair huv] at this
      exact this
    have hA_ge2 : 2 ≤ (coveredSet M \ coveredSet M').card := by omega
    obtain ⟨z, hzA, hzw⟩ : ∃ z ∈ coveredSet M \ coveredSet M', z ≠ w := by
      obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (coveredSet M \ coveredSet M').card)
      by_cases h1 : z₁ = w
      · exact ⟨z₂, hz₂, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨z₁, hz₁, h1⟩
    rw [Finset.mem_sdiff, mem_coveredSet_iff, mem_coveredSet_iff] at hzA
    obtain ⟨M₂', hM₂', hres⟩ :=
      alternating_flip_of_covered_not_covered G hM hM' hzA.1 hzA.2
    rcases hres with hinc | ⟨heq, hinter_lt, huncov⟩
    · have hle := card_le_matchingNumNat G hM₂'
      omega
    · have hwM₂' : ¬ IsCovered M₂' w := huncov w hzw.symm hwM'
      have hM₂'_in : M₂' ∈ S_miss :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₂', heq.trans hcardM', hwM₂'⟩
      have hle := hM'_max M₂' hM₂'_in
      omega

def sym2Emb {β : Type u} {G' : SimpleGraph β} {G : SimpleGraph α} (f : G' ↪g G) :
    Sym2 β ↪ Sym2 α :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

omit [Fintype α] [DecidableEq α] in
lemma isEdgeMatching_map_emb {β : Type u} [Fintype β] [DecidableEq β]
    {G' : SimpleGraph β} {G : SimpleGraph α} (f : G' ↪g G)
    {M : Finset (Sym2 β)} (hM : IsEdgeMatching G' M) :
    IsEdgeMatching G (M.map (sym2Emb f)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ x y =>
      simpa [sym2Emb] using (f.map_rel_iff.mpr (hM.1 s(x, y) he'))
  · intro e₁ he₁ e₂ he₂
    rcases Finset.mem_map.mp he₁ with ⟨e₁', he₁', rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨e₂', he₂', rfl⟩
    rcases hM.2 e₁' he₁' e₂' he₂' with rfl | hdisj
    · exact Or.inl rfl
    · right
      intro v ⟨hv1, hv2⟩
      rcases Sym2.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
      rcases Sym2.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
      have hx : x₁ = x₂ := f.injective heq.symm
      exact hdisj x₁ ⟨hx₁, hx ▸ hx₂⟩

def compEquiv {β : Type u} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} (e : G₁ ≃g G₂) :
    G₁.ConnectedComponent ≃ G₂.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv C := by
    induction C using ConnectedComponent.ind with
    | h v => simp
  right_inv C := by
    induction C using ConnectedComponent.ind with
    | h v => simp

open scoped Classical in
theorem tutte_berge (G : SimpleGraph α) :
    ∃ S : Finset α,
      S.card + ∑ C : (G.induce ((↑S : Set α)ᶜ)).ConnectedComponent,
        (Finset.univ.filter fun v => (G.induce ((↑S : Set α)ᶜ)).connectedComponentMk v = C).card / 2
        ≤ matchingNumNat G := by
  suffices ∀ (n : ℕ) (β : Type u) [Fintype β] [DecidableEq β] (G : SimpleGraph β),
      Fintype.card β = n →
      ∃ S : Finset β,
        S.card + ∑ C : (G.induce ((↑S : Set β)ᶜ)).ConnectedComponent,
          (Finset.univ.filter fun v => (G.induce ((↑S : Set β)ᶜ)).connectedComponentMk v = C).card / 2
          ≤ matchingNumNat G by
    exact this (Fintype.card α) α G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β _ _ G hn
    by_cases hne : IsEmpty β
    · refine ⟨∅, ?_⟩
      simp
    have : Nonempty β := not_isEmpty_iff.mp hne
    by_cases huniv : ∃ v : β, ∀ M : Finset (Sym2 β),
        IsEdgeMatching G M → M.card = matchingNumNat G → IsCovered M v
    · obtain ⟨v, hv⟩ := huniv
      let β' := {x : β // x ≠ v}
      let G' : SimpleGraph β' := G.induce {x : β | x ≠ v}
      have hcard' : Fintype.card β' < n := by
        rw [← hn]
        simp only [β', Fintype.card_subtype_compl, Fintype.card_unique]
        have : 0 < Fintype.card β := Fintype.card_pos
        omega
      have hmu_lt : matchingNumNat G' + 1 ≤ matchingNumNat G := by
        obtain ⟨M', hM', hcardM'⟩ := exists_max_matching G'
        let emb : G' ↪g G := SimpleGraph.Embedding.induce {x : β | x ≠ v}
        let M_lift := M'.map (sym2Emb emb)
        have hM_lift : IsEdgeMatching G M_lift := isEdgeMatching_map_emb emb hM'
        have hle : M_lift.card ≤ matchingNumNat G := card_le_matchingNumNat G hM_lift
        have hnotcov : ¬ IsCovered M_lift v := by
          rintro ⟨e, he, hve⟩
          rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
          rcases Sym2.mem_map.mp hve with ⟨x, _, hxv⟩
          exact x.2 hxv
        have hne_eq : M_lift.card ≠ matchingNumNat G := fun heq =>
          hnotcov (hv M_lift hM_lift heq)
        rw [Finset.card_map, hcardM'] at hle hne_eq
        omega
      obtain ⟨S', hS'⟩ := ih (Fintype.card β') hcard' β' G' rfl
      let S : Finset β := insert v (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hv_not_S' : v ∉ S'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        rintro ⟨x, _, hxv⟩
        exact x.2 hxv
      have hScard : S.card = S'.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_S', Finset.card_map]
      have hiso : G.induce ((↑S : Set β)ᶜ) ≃g G'.induce ((↑S' : Set β')ᶜ) :=
        { toFun := fun x => ⟨⟨x.1, fun h => x.2 (by simp [S, h])⟩, fun h => x.2 (by
            simp only [S, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image]
            exact Or.inr ⟨⟨x.1, _⟩, h, rfl⟩)⟩
          invFun := fun y => ⟨y.1.1, by
            simp only [S, Finset.coe_insert, Finset.coe_map, Set.mem_compl_iff,
              Set.mem_insert_iff, Set.mem_image, not_or]
            refine ⟨y.1.2, ?_⟩
            rintro ⟨z, hz, hzy⟩
            have : z = y.1 := Subtype.ext hzy
            exact y.2 (this ▸ hz)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by intro a b; rfl }
      have hsum_eq :
          ∑ C : (G.induce ((↑S : Set β)ᶜ)).ConnectedComponent,
            (Finset.univ.filter fun x => (G.induce ((↑S : Set β)ᶜ)).connectedComponentMk x = C).card / 2 =
          ∑ C' : (G'.induce ((↑S' : Set β')ᶜ)).ConnectedComponent,
            (Finset.univ.filter fun y => (G'.induce ((↑S' : Set β')ᶜ)).connectedComponentMk y = C').card / 2 := by
        refine Fintype.sum_equiv (compEquiv hiso) _ _ fun C => ?_
        congr 1
        refine Finset.card_bij (fun x _ => hiso x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hx.2]
          rfl
        · intro x₁ _ x₂ _ h
          exact hiso.injective h
        · intro y hy
          rw [Finset.mem_filter] at hy
          refine ⟨hiso.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hiso.apply_symm_apply y⟩
          apply (compEquiv hiso).injective
          have h1 : compEquiv hiso ((G.induce ((↑S : Set β)ᶜ)).connectedComponentMk (hiso.symm y)) =
              (G'.induce ((↑S' : Set β')ᶜ)).connectedComponentMk y := by
            simp [compEquiv]
          exact h1.trans hy.2
      refine ⟨S, ?_⟩
      rw [hScard, hsum_eq]
      have h1 : S'.card + 1 +
          ∑ C' : (G'.induce ((↑S' : Set β')ᶜ)).ConnectedComponent,
            (Finset.univ.filter fun y => (G'.induce ((↑S' : Set β')ᶜ)).connectedComponentMk y = C').card / 2
          = (S'.card + ∑ C' : (G'.induce ((↑S' : Set β')ᶜ)).ConnectedComponent,
            (Finset.univ.filter fun y => (G'.induce ((↑S' : Set β')ᶜ)).connectedComponentMk y = C').card / 2) + 1 := by
        omega
      rw [h1]
      exact (Nat.add_le_add_right hS' 1).trans hmu_lt
    push Not at huniv
    by_cases hconn : G.Connected
    · have hhalf := half_card_le_matchingNumNat_of_every_vertex_missable G hconn huniv
      refine ⟨∅, ?_⟩
      have hiso : G.induce ((↑(∅ : Finset β) : Set β)ᶜ) ≃g G :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      have hHconn : (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).Connected :=
        hiso.connected_iff.mpr hconn
      obtain ⟨v₀⟩ := hHconn.nonempty
      let C₀ := (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).connectedComponentMk v₀
      have huniq : ∀ C : (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).ConnectedComponent, C = C₀ := by
        intro C
        induction C using ConnectedComponent.ind with
        | h v => exact ConnectedComponent.sound (hHconn v v₀)
      have hsum_single :
          ∑ C : (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).ConnectedComponent,
            (Finset.univ.filter fun v => (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).connectedComponentMk v = C).card / 2 =
          (Finset.univ.filter fun v => (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).connectedComponentMk v = C₀).card / 2 := by
        rw [Finset.sum_eq_single C₀]
        · intro C _ hne; exact absurd (huniq C) hne
        · intro h; exact absurd (Finset.mem_univ C₀) h
      rw [Finset.card_empty, zero_add, hsum_single]
      have hfilter_eq : (Finset.univ.filter fun v : {x : β // x ∈ (↑(∅ : Finset β) : Set β)ᶜ} =>
          (G.induce ((↑(∅ : Finset β) : Set β)ᶜ)).connectedComponentMk v = C₀) = Finset.univ := by
        ext v; simp [huniq]
      rw [hfilter_eq, Finset.card_univ, Fintype.card_congr hiso.toEquiv]
      exact hhalf
    · have hcomp_lt : ∀ C : G.ConnectedComponent,
          Fintype.card {x : β // G.connectedComponentMk x = C} < n := by
        intro C
        rw [← hn]
        have hnot_all : ∃ y : β, G.connectedComponentMk y ≠ C := by
          by_contra hall
          push Not at hall
          apply hconn
          refine ⟨fun u v => ?_⟩
          have : G.connectedComponentMk u = G.connectedComponentMk v := by
            rw [hall u, hall v]
          exact ConnectedComponent.exact this
        obtain ⟨y, hy⟩ := hnot_all
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
          have : y ∈ Finset.univ.filter (fun x : β => G.connectedComponentMk x = C) := by
            rw [heq]; exact Finset.mem_univ y
          exact hy (Finset.mem_filter.mp this).2⟩)
      let Gc (C : G.ConnectedComponent) : SimpleGraph {x : β // G.connectedComponentMk x = C} :=
        G.induce {x : β | G.connectedComponentMk x = C}
      have hIH : ∀ C : G.ConnectedComponent,
          ∃ Sc : Finset {x : β // G.connectedComponentMk x = C},
            Sc.card + ∑ K : ((Gc C).induce ((↑Sc : Set {x : β // G.connectedComponentMk x = C})ᶜ)).ConnectedComponent,
              (Finset.univ.filter fun v => ((Gc C).induce ((↑Sc : Set _)ᶜ)).connectedComponentMk v = K).card / 2
              ≤ matchingNumNat (Gc C) :=
        fun C => ih _ (hcomp_lt C) _ (Gc C) rfl
      choose Sc hSc using hIH
      have hmu_sum : ∑ C : G.ConnectedComponent, matchingNumNat (Gc C) ≤ matchingNumNat G := by
        choose Mc hMc_m hMc_card using fun C => exists_max_matching (Gc C)
        let emb (C : G.ConnectedComponent) : Gc C ↪g G :=
          SimpleGraph.Embedding.induce {x : β | G.connectedComponentMk x = C}
        let liftM (C : G.ConnectedComponent) : Finset (Sym2 β) :=
          (Mc C).map (sym2Emb (emb C))
        let M_all : Finset (Sym2 β) := Finset.univ.biUnion liftM
        have hdisj : ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint liftM := by
          intro C₁ _ C₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro e he₁ he₂
          rcases Finset.mem_map.mp he₁ with ⟨e₁, _, rfl⟩
          rcases Finset.mem_map.mp he₂ with ⟨e₂, _, heq⟩
          induction e₁ using Sym2.ind with
          | _ x₁ y₁ =>
            have hx_mem : x₁.1 ∈ Sym2.map (emb C₂) e₂ := by
              change x₁.1 ∈ (sym2Emb (emb C₂)) e₂
              rw [heq]; exact Sym2.mem_mk_left _ _
            rcases Sym2.mem_map.mp hx_mem with ⟨x₂, _, hx12⟩
            change x₂.1 = x₁.1 at hx12
            exact hne (by rw [← x₁.2, ← hx12, x₂.2])
        have hM_all : IsEdgeMatching G M_all := by
          refine ⟨?_, ?_⟩
          · intro e he
            rcases Finset.mem_biUnion.mp he with ⟨C, _, heC⟩
            exact (isEdgeMatching_map_emb (emb C) (hMc_m C)).1 e heC
          · intro e₁ he₁ e₂ he₂
            rcases Finset.mem_biUnion.mp he₁ with ⟨C₁, _, h1⟩
            rcases Finset.mem_biUnion.mp he₂ with ⟨C₂, _, h2⟩
            by_cases hC : C₁ = C₂
            · subst hC
              exact (isEdgeMatching_map_emb (emb C₁) (hMc_m C₁)).2 e₁ h1 e₂ h2
            · right; intro v ⟨hv1, hv2⟩
              rcases Finset.mem_map.mp h1 with ⟨e₁', _, rfl⟩
              rcases Finset.mem_map.mp h2 with ⟨e₂', _, rfl⟩
              rcases Sym2.mem_map.mp hv1 with ⟨x₁, _, rfl⟩
              rcases Sym2.mem_map.mp hv2 with ⟨x₂, _, hx12⟩
              change x₂.1 = x₁.1 at hx12
              exact hC (by rw [← x₁.2, ← hx12, x₂.2])
        have hcard_all : M_all.card = ∑ C : G.ConnectedComponent, matchingNumNat (Gc C) := by
          rw [Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.card_map, hMc_card C]
        rw [← hcard_all]
        exact card_le_matchingNumNat G hM_all
      let liftS (C : G.ConnectedComponent) : Finset β :=
        (Sc C).map ⟨Subtype.val, Subtype.val_injective⟩
      let S : Finset β := Finset.univ.biUnion liftS
      have hS_disj : ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint liftS := by
        intro C₁ _ C₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨x₂, _, heq⟩
        change x₂.1 = x₁.1 at heq
        exact hne (by rw [← x₁.2, ← heq, x₂.2])
      have hS_card : S.card = ∑ C : G.ConnectedComponent, (Sc C).card := by
        rw [Finset.card_biUnion hS_disj]
        refine Finset.sum_congr rfl fun C _ => Finset.card_map _
      have hmemS_iff : ∀ x : β, x ∈ S ↔ (⟨x, rfl⟩ : {y : β // G.connectedComponentMk y = G.connectedComponentMk x}) ∈ Sc (G.connectedComponentMk x) := by
        intro x
        simp only [S, liftS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨C, ⟨y, hy⟩, hyS, rfl⟩
          subst hy
          exact hyS
        · intro hxS
          exact ⟨G.connectedComponentMk x, ⟨x, rfl⟩, hxS, rfl⟩
      let toSig : {x : β // x ∈ (↑S : Set β)ᶜ} ≃
          Σ C : G.ConnectedComponent, {y : {x : β // G.connectedComponentMk x = C} // y ∈ (↑(Sc C) : Set _)ᶜ} :=
        { toFun := fun x =>
            ⟨G.connectedComponentMk x.1, ⟨⟨x.1, rfl⟩, fun h => x.2 ((hmemS_iff x.1).mpr h)⟩⟩
          invFun := fun ⟨C, ⟨⟨x, hxC⟩, hxSc⟩⟩ =>
            ⟨x, fun hxS => by
              have h := (hmemS_iff x).mp hxS
              subst hxC
              exact hxSc h⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨C, ⟨⟨x, hxC⟩, _⟩⟩ => by subst hxC; rfl }
      have hwalk_comp : ∀ {u v : {x : β // x ∈ (↑S : Set β)ᶜ}},
          (G.induce ((↑S : Set β)ᶜ)).Reachable u v →
          G.connectedComponentMk u.1 = G.connectedComponentMk v.1 := by
        intro u v h
        exact ConnectedComponent.sound (h.map (SimpleGraph.Embedding.induce ((↑S : Set β)ᶜ)).toHom)
      have hwalk_lift : ∀ {C : G.ConnectedComponent}
          {u v : {y : {x : β // G.connectedComponentMk x = C} // y ∈ (↑(Sc C) : Set _)ᶜ}},
          (G.induce ((↑S : Set β)ᶜ)).Reachable (toSig.symm ⟨C, u⟩) (toSig.symm ⟨C, v⟩) →
          ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).Reachable u v := by
        intro C u v h
        rcases h with ⟨p⟩
        suffices ∀ (a b : {x : β // x ∈ (↑S : Set β)ᶜ}) (p : (G.induce ((↑S : Set β)ᶜ)).Walk a b)
            (ha : G.connectedComponentMk a.1 = C),
            ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).Reachable
              ⟨⟨a.1, ha⟩, fun h => by
                have := (hmemS_iff a.1).mpr (by subst ha; exact h)
                exact a.2 this⟩
              ⟨⟨b.1, (hwalk_comp ⟨p⟩).symm.trans ha⟩, fun h => by
                have hb := (hwalk_comp ⟨p⟩).symm.trans ha
                have := (hmemS_iff b.1).mpr (by subst hb; exact h)
                exact b.2 this⟩ by
          have := this (toSig.symm ⟨C, u⟩) (toSig.symm ⟨C, v⟩) p u.1.2
          simpa [toSig] using this
        intro a b p
        induction p with
        | nil => intro ha; exact Reachable.refl _
        | @cons a m b hadj q ihp =>
          intro ha
          have hadjG : G.Adj a.1 m.1 := hadj
          have hm : G.connectedComponentMk m.1 = C :=
            (ConnectedComponent.sound hadjG.reachable).symm.trans ha
          have hadjHc : ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).Adj
              ⟨⟨a.1, ha⟩, fun h => a.2 ((hmemS_iff a.1).mpr (by subst ha; exact h))⟩
              ⟨⟨m.1, hm⟩, fun h => m.2 ((hmemS_iff m.1).mpr (by subst hm; exact h))⟩ := hadjG
          exact Reachable.trans hadjHc.reachable (ihp hm)
      have hmk_out : ∀ {γ : Type u} {H₀ : SimpleGraph γ} (K : H₀.ConnectedComponent),
          H₀.connectedComponentMk K.out = K := fun K => Quot.out_eq K
      have hnotSc : ∀ (x : {w : β // w ∈ (↑S : Set β)ᶜ}) {C : G.ConnectedComponent}
          (hC : G.connectedComponentMk x.1 = C),
          (⟨x.1, hC⟩ : {w : β // G.connectedComponentMk w = C}) ∉ Sc C := by
        intro x C hC
        subst hC
        exact fun h => x.2 ((hmemS_iff x.1).mpr h)
      let liftH (C : G.ConnectedComponent) :
          (Gc C).induce ((↑(Sc C) : Set _)ᶜ) →g G.induce ((↑S : Set β)ᶜ) :=
        { toFun := fun y => toSig.symm ⟨C, y⟩
          map_rel' := fun {_ _} h => h }
      let invComp : (G.induce ((↑S : Set β)ᶜ)).ConnectedComponent →
          (Σ C : G.ConnectedComponent, ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).ConnectedComponent) :=
        fun K =>
          ⟨G.connectedComponentMk K.out.1,
            ((Gc (G.connectedComponentMk K.out.1)).induce
              ((↑(Sc (G.connectedComponentMk K.out.1)) : Set _)ᶜ)).connectedComponentMk (toSig K.out).2⟩
      let eComp : (Σ C : G.ConnectedComponent,
          ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).ConnectedComponent) ≃
          (G.induce ((↑S : Set β)ᶜ)).ConnectedComponent :=
        { toFun := fun ⟨C, K'⟩ => K'.map (liftH C)
          invFun := invComp
          left_inv := fun ⟨C, K'⟩ => by
            dsimp only [invComp]
            set x := (K'.map (liftH C)).out
            have hreach : (G.induce ((↑S : Set β)ᶜ)).Reachable x (liftH C K'.out) := by
              apply ConnectedComponent.exact
              have h1 : (G.induce ((↑S : Set β)ᶜ)).connectedComponentMk x = K'.map (liftH C) :=
                hmk_out (K'.map (liftH C))
              have h2 : (G.induce ((↑S : Set β)ᶜ)).connectedComponentMk (liftH C K'.out) =
                  (((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).connectedComponentMk K'.out).map (liftH C) := rfl
              rw [h1, h2, hmk_out K']
            have hC : G.connectedComponentMk x.1 = C := (hwalk_comp hreach).trans K'.out.1.2
            refine Sigma.ext hC ?_
            have hreach' : (G.induce ((↑S : Set β)ᶜ)).Reachable
                (toSig.symm ⟨C, ⟨⟨x.1, hC⟩, hnotSc x hC⟩⟩)
                (toSig.symm ⟨C, K'.out⟩) := by
              simpa [toSig, liftH] using hreach
            have hK'eq : ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).connectedComponentMk
                ⟨⟨x.1, hC⟩, hnotSc x hC⟩ = K' := by
              rw [← hmk_out K']
              exact ConnectedComponent.sound (hwalk_lift hreach')
            have hheq : ∀ (y : {w : β // w ∈ (↑S : Set β)ᶜ}) {C₁ : G.ConnectedComponent}
                (hC₁ : G.connectedComponentMk y.1 = C₁),
                HEq (((Gc (G.connectedComponentMk y.1)).induce
                  ((↑(Sc (G.connectedComponentMk y.1)) : Set _)ᶜ)).connectedComponentMk (toSig y).2)
                  (((Gc C₁).induce ((↑(Sc C₁) : Set _)ᶜ)).connectedComponentMk ⟨⟨y.1, hC₁⟩, hnotSc y hC₁⟩) := by
              intro y C₁ hC₁
              subst hC₁
              rfl
            rw [← hK'eq]
            exact hheq x hC
          right_inv := fun K => by
            dsimp only [invComp]
            change (G.induce ((↑S : Set β)ᶜ)).connectedComponentMk
              (toSig.symm ⟨G.connectedComponentMk K.out.1, (toSig K.out).2⟩) = K
            have : toSig.symm ⟨G.connectedComponentMk K.out.1, (toSig K.out).2⟩ = K.out :=
              toSig.symm_apply_apply K.out
            rw [this, hmk_out K] }
      have hcomp_sum :
          ∑ K : (G.induce ((↑S : Set β)ᶜ)).ConnectedComponent,
            (Finset.univ.filter fun v => (G.induce ((↑S : Set β)ᶜ)).connectedComponentMk v = K).card / 2 =
          ∑ C : G.ConnectedComponent,
            ∑ K' : ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).ConnectedComponent,
              (Finset.univ.filter fun v => ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).connectedComponentMk v = K').card / 2 := by
        rw [← Fintype.sum_sigma (f := fun p : (C : G.ConnectedComponent) ×
            ((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).ConnectedComponent =>
            (Finset.univ.filter fun v => ((Gc p.1).induce ((↑(Sc p.1) : Set _)ᶜ)).connectedComponentMk v = p.2).card / 2)]
        refine (Fintype.sum_equiv eComp _ _ fun ⟨C, K'⟩ => ?_).symm
        congr 1
        refine Finset.card_bij (fun y _ => liftH C y) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          change (((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).connectedComponentMk y).map (liftH C) = K'.map (liftH C)
          rw [hy.2]
        · intro y₁ _ y₂ _ h
          have := toSig.symm.injective h
          exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hreach : (G.induce ((↑S : Set β)ᶜ)).Reachable x (liftH C K'.out) := by
            apply ConnectedComponent.exact
            rw [hx.2]
            change K'.map (liftH C) =
              (((Gc C).induce ((↑(Sc C) : Set _)ᶜ)).connectedComponentMk K'.out).map (liftH C)
            rw [hmk_out K']
          have hC : G.connectedComponentMk x.1 = C := (hwalk_comp hreach).trans K'.out.1.2
          let y : {z : {w : β // G.connectedComponentMk w = C} // z ∈ (↑(Sc C) : Set _)ᶜ} :=
            ⟨⟨x.1, hC⟩, hnotSc x hC⟩
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [← hmk_out K']
          apply ConnectedComponent.sound
          exact hwalk_lift (by simpa [toSig, liftH, y] using hreach)
      refine ⟨S, ?_⟩
      rw [hS_card, hcomp_sum, ← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun C _ => hSc C).trans hmu_sum

/-! ## Part 3: Cut-Change Helper & `Φ`-Maximization Lemma -/

section PhiPartition

variable {γ : Type u} [Fintype γ] [DecidableEq γ]

/-- Directed count of edges from `P` to `Q` in `H`. -/
def cutSize (H : SimpleGraph γ) [DecidableRel H.Adj] (P Q : Finset γ) : ℕ :=
  ∑ u ∈ P, (Q.filter (H.Adj u)).card

omit [Fintype γ] [DecidableEq γ] in
lemma cutSize_symm (H : SimpleGraph γ) [DecidableRel H.Adj] (P Q : Finset γ) :
    cutSize H P Q = cutSize H Q P := by
  simp only [cutSize, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : H.Adj u v
  · simp [h, H.adj_symm h]
  · have h' : ¬ H.Adj v u := fun hv => h (H.adj_symm hv)
    simp [h, h']

omit [Fintype γ] in
lemma cutSize_move_from_P (H : SimpleGraph γ) [DecidableRel H.Adj]
    {P Q : Finset γ} {w : γ} (hwP : w ∈ P) (hdisj : Disjoint P Q) :
    cutSize H (P.erase w) (insert w Q) + (Q.filter (H.Adj w)).card =
      cutSize H P Q + (P.filter (H.Adj w)).card := by
  have hwQ : w ∉ Q := Finset.disjoint_left.mp hdisj hwP
  have h1 : cutSize H P Q = cutSize H (P.erase w) Q + (Q.filter (H.Adj w)).card := by
    simp only [cutSize]
    rw [← Finset.add_sum_erase _ _ hwP, add_comm]
  have h2 : cutSize H (P.erase w) (insert w Q) =
      cutSize H (P.erase w) Q + ((P.erase w).filter (H.Adj w)).card := by
    simp only [cutSize]
    have hsplit : ∀ u ∈ P.erase w,
        ((insert w Q).filter (H.Adj u)).card =
          (Q.filter (H.Adj u)).card + if H.Adj u w then 1 else 0 := by
      intro u _
      rw [Finset.filter_insert]
      split_ifs with hadj
      · rw [Finset.card_insert_of_notMem (fun h => hwQ (Finset.mem_filter.mp h).1)]
      · simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : H.Adj u w
    · simp [h, H.adj_symm h]
    · have h' : ¬ H.Adj w u := fun hv => h (H.adj_symm hv)
      simp [h, h']
  have h3 : (P.erase w).filter (H.Adj w) = P.filter (H.Adj w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, huP⟩, hadj⟩; exact ⟨huP, hadj⟩
    · rintro ⟨huP, hadj⟩; exact ⟨⟨(H.ne_of_adj hadj).symm, huP⟩, hadj⟩
  rw [h1, h2, h3]
  omega

omit [Fintype γ] in
lemma cutSize_move_from_Q (H : SimpleGraph γ) [DecidableRel H.Adj]
    {P Q : Finset γ} {w : γ} (hwQ : w ∈ Q) (hdisj : Disjoint P Q) :
    cutSize H (insert w P) (Q.erase w) + (P.filter (H.Adj w)).card =
      cutSize H P Q + (Q.filter (H.Adj w)).card := by
  rw [cutSize_symm H (insert w P) (Q.erase w), cutSize_symm H P Q]
  exact cutSize_move_from_P H hwQ hdisj.symm

/-- **Component-Wise `Φ`-Maximization Lemma:**
Given a finite graph `H`, external domination count `s`, and disjoint sets `A2, I` where
`I` is independent, every `u ∈ A2` has all neighbors in `I`, every `v ∉ A2` has `deg + s ≥ 3`,
and every `x ∈ I` has `deg_{A2}(x) + s(x) ≥ 1`, there exists an `(H, s)`-2-dominating set `D`
of size at most `|V(H)| / 2 + |{w ∉ A2 ∪ I : deg_I(w) = 1 ∧ s(w) = 0}|`. -/
lemma phi_partition_bound (H : SimpleGraph γ) [DecidableRel H.Adj]
    (s : γ → ℕ) (A2 I : Finset γ)
    (hdisj_AI : Disjoint A2 I)
    (hdeg2 : ∀ v : γ, 2 ≤ H.degree v + s v)
    (hdeg3 : ∀ v : γ, v ∉ A2 → 3 ≤ H.degree v + s v)
    (hA2_nb : ∀ u ∈ A2, ∀ v : γ, H.Adj u v → v ∈ I)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y)
    (hI_dom : ∀ x ∈ I, 1 ≤ (A2.filter (H.Adj x)).card + s x) :
    ∃ D : Finset γ,
      (∀ v ∉ D, 2 ≤ (D.filter (H.Adj v)).card + s v) ∧
      D.card ≤ Fintype.card γ / 2 +
        (Finset.univ.filter fun w : γ =>
          w ∉ A2 ∧ w ∉ I ∧ (I.filter (H.Adj w)).card = 1 ∧ s w = 0).card := by
  let W : Finset γ := Finset.univ \ (A2 ∪ I)
  let I1 : Finset γ := I.filter fun x => (A2.filter (H.Adj x)).card + s x = 1
  let M : ℕ := Fintype.card γ * Fintype.card γ + 1
  -- Objective `Φ(W0)` over `W0 ⊆ W`.
  let sat (W0 : Finset γ) : ℕ :=
    (I1.filter fun x => ((W \ W0).filter (H.Adj x)).Nonempty).card
  let Φ (W0 : Finset γ) : ℕ :=
    M * sat W0 + cutSize H (I ∪ W0) (A2 ∪ (W \ W0))
  have hpow_ne : W.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset W⟩
  obtain ⟨W0, hW0_mem, hW0_max⟩ := W.powerset.exists_max_image Φ hpow_ne
  have hW0_sub : W0 ⊆ W := Finset.mem_powerset.mp hW0_mem
  let W1 : Finset γ := W \ W0
  let P : Finset γ := I ∪ W0
  let Q : Finset γ := A2 ∪ W1
  have hdisj_IW0 : Disjoint I W0 := by
    rw [Finset.disjoint_left]; intro x hxI hxW0
    have := Finset.mem_sdiff.mp (hW0_sub hxW0)
    exact this.2 (Finset.mem_union_right _ hxI)
  have hdisj_A2W1 : Disjoint A2 W1 := by
    rw [Finset.disjoint_left]; intro x hxA hxW1
    have := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxW1).1
    exact this.2 (Finset.mem_union_left _ hxA)
  have hdisj_PQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro v hvP hvQ
    rcases Finset.mem_union.mp hvP with hvI | hvW0 <;>
    rcases Finset.mem_union.mp hvQ with hvA | hvW1
    · exact Finset.disjoint_left.mp hdisj_AI hvA hvI
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvW1).1).2 (Finset.mem_union_right _ hvI)
    · exact (Finset.mem_sdiff.mp (hW0_sub hvW0)).2 (Finset.mem_union_left _ hvA)
    · exact (Finset.mem_sdiff.mp hvW1).2 hvW0
  have hunion_PQ : P ∪ Q = Finset.univ := by
    ext v
    simp only [P, Q, W1, W, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hvI : v ∈ I
    · exact Or.inl (Or.inl hvI)
    · by_cases hvA : v ∈ A2
      · exact Or.inr (Or.inl hvA)
      · by_cases hvW0 : v ∈ W0
        · exact Or.inl (Or.inr hvW0)
        · exact Or.inr (Or.inr ⟨by tauto, hvW0⟩)
  have hcard_PQ : P.card + Q.card = Fintype.card γ := by
    rw [← Finset.card_union_of_disjoint hdisj_PQ, hunion_PQ, Finset.card_univ]
  have hdeg_split : ∀ v : γ, H.degree v = (P.filter (H.Adj v)).card + (Q.filter (H.Adj v)).card := by
    intro v
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_PQ),
      ← Finset.filter_union, hunion_PQ]
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1; ext u; simp
  -- Step 1: Every `x ∈ I1` has `2 ≤ (W.filter (H.Adj x)).card`.
  have hI1_degW : ∀ x ∈ I1, 2 ≤ (W.filter (H.Adj x)).card := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxI, hx1⟩ := hx
    have hnotA2 : x ∉ A2 := Finset.disjoint_right.mp hdisj_AI hxI
    have h3 : 3 ≤ H.degree x + s x := hdeg3 x hnotA2
    have hsub : H.neighborFinset x ⊆ A2.filter (H.Adj x) ∪ W.filter (H.Adj x) := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hyA : y ∈ A2
      · exact Or.inl ⟨hyA, hy⟩
      · have hyI : y ∉ I := fun h => hI_indep x hxI y h hy
        exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyA, hyI]⟩, hy⟩
    have hle := Finset.card_le_card hsub
    have hcard_u : (A2.filter (H.Adj x) ∪ W.filter (H.Adj x)).card ≤
        (A2.filter (H.Adj x)).card + (W.filter (H.Adj x)).card := Finset.card_union_le _ _
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  -- Step 2: `Q` is `(H, s)`-2-dominating!
  have hQ_dom : ∀ v ∉ Q, 2 ≤ (Q.filter (H.Adj v)).card + s v := by
    intro v hvQ
    have hvP : v ∈ P := by
      have : v ∈ P ∪ Q := by rw [hunion_PQ]; exact Finset.mem_univ v
      exact (Finset.mem_union.mp this).resolve_right hvQ
    rcases Finset.mem_union.mp hvP with hvI | hvW0
    · -- `v ∈ I`
      by_cases hvI1 : v ∈ I1
      · -- Show `((W \ W0).filter (H.Adj v)).Nonempty` by maximality of `Φ(W0)`!
        have hW1_ne : (W1.filter (H.Adj v)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          -- Since `2 ≤ (W.filter (H.Adj v)).card` and `W1.filter (H.Adj v) = ∅`, pick `w ∈ W0` adj to `v`.
          have hsub_W0 : W.filter (H.Adj v) ⊆ W0.filter (H.Adj v) := by
            intro w hw
            rw [Finset.mem_filter] at hw ⊢
            refine ⟨?_, hw.2⟩
            by_contra hw0
            have : w ∈ W1.filter (H.Adj v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hw0⟩, hw.2⟩
            rw [hempty] at this
            exact Finset.notMem_empty w this
          have hW0_pos : 0 < (W0.filter (H.Adj v)).card := by
            have := hI1_degW v hvI1
            have := Finset.card_le_card hsub_W0
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hW0_pos
          rw [Finset.mem_filter] at hw
          obtain ⟨hwW0, hadj_vw⟩ := hw
          let W0' := W0.erase w
          have hW0'_mem : W0' ∈ W.powerset :=
            Finset.mem_powerset.mpr ((Finset.erase_subset w W0).trans hW0_sub)
          have hW1'_eq : W \ W0' = insert w W1 := by
            ext u
            simp only [W0', W1, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨huW, hnot⟩
              by_cases huw : u = w
              · exact Or.inl huw
              · exact Or.inr ⟨huW, fun hu0 => hnot ⟨huw, hu0⟩⟩
            · rintro (rfl | ⟨huW, hu0⟩)
              · exact ⟨hW0_sub hwW0, fun h => h.1 rfl⟩
              · exact ⟨huW, fun h => hu0 h.2⟩
          have hsat_lt : sat W0 < sat W0' := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              refine ⟨hx.1, ?_⟩
              obtain ⟨y, hy⟩ := hx.2
              rw [Finset.mem_filter] at hy
              exact ⟨y, Finset.mem_filter.mpr ⟨by rw [hW1'_eq]; exact Finset.mem_insert_of_mem hy.1, hy.2⟩⟩
            · intro heq
              have hv_in : v ∈ I1.filter fun x => ((W \ W0').filter (H.Adj x)).Nonempty :=
                Finset.mem_filter.mpr ⟨hvI1, ⟨w, Finset.mem_filter.mpr ⟨by
                  rw [hW1'_eq]; exact Finset.mem_insert_self w W1, hadj_vw⟩⟩⟩
              rw [← heq, Finset.mem_filter] at hv_in
              obtain ⟨y, hy⟩ := hv_in.2
              change y ∈ W1.filter (H.Adj v) at hy
              rw [hempty] at hy
              exact Finset.notMem_empty y hy
          have hcut_le : cutSize H (I ∪ W0) (A2 ∪ (W \ W0)) ≤ Fintype.card γ * Fintype.card γ := by
            calc cutSize H (I ∪ W0) (A2 ∪ (W \ W0))
                = ∑ u ∈ I ∪ W0, ((A2 ∪ (W \ W0)).filter (H.Adj u)).card := rfl
              _ ≤ ∑ _u ∈ I ∪ W0, Fintype.card γ :=
                  Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
              _ = (I ∪ W0).card * Fintype.card γ := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ Fintype.card γ * Fintype.card γ :=
                  Nat.mul_le_mul_right _ (Finset.card_le_univ _)
          have hmax := hW0_max W0' hW0'_mem
          have : Φ W0 < Φ W0' := by
            dsimp only [Φ]
            have hM_mul : M * sat W0 + M ≤ M * sat W0' := by
              have : sat W0 + 1 ≤ sat W0' := hsat_lt
              calc M * sat W0 + M = M * (sat W0 + 1) := by ring
                _ ≤ M * sat W0' := Nat.mul_le_mul_left M this
            omega
          omega
        -- Now `v ∈ I1` has `1 ≤ (W1.filter (H.Adj v)).card` and `(A2.filter (H.Adj v)).card + s v = 1`.
        have hdisj_nb : Disjoint (A2.filter (H.Adj v)) (W1.filter (H.Adj v)) :=
          Finset.disjoint_filter_filter hdisj_A2W1
        have hQ_split : (Q.filter (H.Adj v)).card =
            (A2.filter (H.Adj v)).card + (W1.filter (H.Adj v)).card := by
          rw [← Finset.card_union_of_disjoint hdisj_nb, ← Finset.filter_union]
        have h1 : (A2.filter (H.Adj v)).card + s v = 1 := (Finset.mem_filter.mp hvI1).2
        have h2 : 1 ≤ (W1.filter (H.Adj v)).card := Finset.card_pos.mpr hW1_ne
        omega
      · -- `v ∈ I \ I1`: `2 ≤ (A2.filter (H.Adj v)).card + s v`.
        have h1 := hI_dom v hvI
        have hne1 : (A2.filter (H.Adj v)).card + s v ≠ 1 := fun h =>
          hvI1 (Finset.mem_filter.mpr ⟨hvI, h⟩)
        have hsub : A2.filter (H.Adj v) ⊆ Q.filter (H.Adj v) :=
          Finset.filter_subset_filter _ Finset.subset_union_left
        have hle := Finset.card_le_card hsub
        omega
    · -- `v ∈ W0`: moving `v` from `W0` to `W1` does not decrease `sat`, so `deg_P v ≤ deg_Q v`.
      let W0' := W0.erase v
      have hW0'_mem : W0' ∈ W.powerset :=
        Finset.mem_powerset.mpr ((Finset.erase_subset v W0).trans hW0_sub)
      have hW1'_eq : W \ W0' = insert v W1 := by
        ext u
        simp only [W0', W1, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨huW, hnot⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨huW, fun hu0 => hnot ⟨huv, hu0⟩⟩
        · rintro (rfl | ⟨huW, hu0⟩)
          · exact ⟨hW0_sub hvW0, fun h => h.1 rfl⟩
          · exact ⟨huW, fun h => hu0 h.2⟩
      have hsat_le : sat W0 ≤ sat W0' := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        obtain ⟨y, hy⟩ := hx.2
        rw [Finset.mem_filter] at hy
        exact ⟨y, Finset.mem_filter.mpr ⟨by rw [hW1'_eq]; exact Finset.mem_insert_of_mem hy.1, hy.2⟩⟩
      have hP'_eq : I ∪ W0' = P.erase v := by
        ext u
        simp only [P, W0', Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (huI | ⟨huv, hu0⟩)
          · exact ⟨fun h => Finset.disjoint_left.mp hdisj_IW0 (h ▸ huI) hvW0, Or.inl huI⟩
          · exact ⟨huv, Or.inr hu0⟩
        · rintro ⟨huv, huI | hu0⟩
          · exact Or.inl huI
          · exact Or.inr ⟨huv, hu0⟩
      have hQ'_eq : A2 ∪ (W \ W0') = insert v Q := by
        rw [hW1'_eq]
        ext u
        simp only [Q, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      have hcut_le : cutSize H (P.erase v) (insert v Q) ≤ cutSize H P Q := by
        have hmax : M * sat W0' + cutSize H (P.erase v) (insert v Q) ≤ M * sat W0 + cutSize H P Q := by
          have h0 := hW0_max W0' hW0'_mem
          dsimp only [Φ] at h0
          rw [hP'_eq, hQ'_eq] at h0
          exact h0
        have hmul : M * sat W0 ≤ M * sat W0' := Nat.mul_le_mul_left M hsat_le
        omega
      have hmove := cutSize_move_from_P H hvP hdisj_PQ
      have hdeg_le : (P.filter (H.Adj v)).card ≤ (Q.filter (H.Adj v)).card := by omega
      have hv_notA2 : v ∉ A2 := fun h => (Finset.mem_sdiff.mp (hW0_sub hvW0)).2 (Finset.mem_union_left _ h)
      have h3 := hdeg3 v hv_notA2
      have hsp := hdeg_split v
      omega
  -- Step 3: Define `W_bad := W1.filter (fun w => (P.filter (H.Adj w)).card + s w < 2)`.
  let W_bad : Finset γ := W1.filter fun w => (P.filter (H.Adj w)).card + s w < 2
  have hPbad_dom : ∀ v ∉ P ∪ W_bad, 2 ≤ ((P ∪ W_bad).filter (H.Adj v)).card + s v := by
    intro v hv
    rw [Finset.mem_union, not_or] at hv
    have hvQ : v ∈ Q := by
      have : v ∈ P ∪ Q := by rw [hunion_PQ]; exact Finset.mem_univ v
      exact (Finset.mem_union.mp this).resolve_left hv.1
    rcases Finset.mem_union.mp hvQ with hvA2 | hvW1
    · -- `v ∈ A2`: all neighbors of `v` lie in `I ⊆ P ⊆ P ∪ W_bad`.
      have hsub : H.neighborFinset v ⊆ (P ∪ W_bad).filter (H.Adj v) := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (hA2_nb v hvA2 u hu)), hu⟩
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
      have h2 := hdeg2 v
      omega
    · -- `v ∈ W1 \ W_bad`
      have hge : 2 ≤ (P.filter (H.Adj v)).card + s v := by
        by_contra hlt
        push Not at hlt
        exact hv.2 (Finset.mem_filter.mpr ⟨hvW1, hlt⟩)
      have hle : (P.filter (H.Adj v)).card ≤ ((P ∪ W_bad).filter (H.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
      omega
  -- Step 4: Every `w ∈ W_bad` satisfies `w ∉ A2 ∧ w ∉ I ∧ (I.filter (H.Adj w)).card = 1 ∧ s w = 0`.
  have hWbad_sub : W_bad ⊆ Finset.univ.filter fun w : γ =>
      w ∉ A2 ∧ w ∉ I ∧ (I.filter (H.Adj w)).card = 1 ∧ s w = 0 := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    obtain ⟨hwW1, hwlt⟩ := hw
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hwW1).1
    have hw_notA2 : w ∉ A2 := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left _ h)
    have hw_notI : w ∉ I := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_right _ h)
    have hP_split : (P.filter (H.Adj w)).card =
        (I.filter (H.Adj w)).card + (W0.filter (H.Adj w)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_IW0),
        ← Finset.filter_union]
    -- Show `(I.filter (H.Adj w)).card ≠ 0` by maximality of `Φ(W0)`.
    have hI_pos : 0 < (I.filter (H.Adj w)).card := by
      by_contra h0
      have hI0 : (I.filter (H.Adj w)).card = 0 := by omega
      let W0' := insert w W0
      have hW0'_mem : W0' ∈ W.powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset hwW hW0_sub)
      have hW1'_eq : W \ W0' = W1.erase w := by
        ext u
        simp only [W0', W1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hsat_eq : sat W0 ≤ sat W0' := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        obtain ⟨y, hy⟩ := hx.2
        rw [Finset.mem_filter] at hy
        have hyw : y ≠ w := by
          intro heq
          have hxI : x ∈ I := (Finset.mem_filter.mp hx.1).1
          have : x ∈ I.filter (H.Adj w) := Finset.mem_filter.mpr ⟨hxI, H.adj_symm (heq ▸ hy.2)⟩
          have : 0 < (I.filter (H.Adj w)).card := Finset.card_pos.mpr ⟨x, this⟩
          omega
        exact ⟨y, Finset.mem_filter.mpr ⟨by rw [hW1'_eq]; exact Finset.mem_erase.mpr ⟨hyw, hy.1⟩, hy.2⟩⟩
      have hP'_eq : I ∪ W0' = insert w P := by
        ext u
        simp only [P, W0', Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      have hQ'_eq : A2 ∪ (W \ W0') = Q.erase w := by
        rw [hW1'_eq]
        ext u
        simp only [Q, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (huA | ⟨huw, hu1⟩)
          · exact ⟨fun h => hw_notA2 (h ▸ huA), Or.inl huA⟩
          · exact ⟨huw, Or.inr hu1⟩
        · rintro ⟨huw, huA | hu1⟩
          · exact Or.inl huA
          · exact Or.inr ⟨huw, hu1⟩
      have hcut_le : cutSize H (insert w P) (Q.erase w) ≤ cutSize H P Q := by
        have hmax : M * sat W0' + cutSize H (insert w P) (Q.erase w) ≤ M * sat W0 + cutSize H P Q := by
          have h0 := hW0_max W0' hW0'_mem
          dsimp only [Φ] at h0
          rw [hP'_eq, hQ'_eq] at h0
          exact h0
        have hmul : M * sat W0 ≤ M * sat W0' := Nat.mul_le_mul_left M hsat_eq
        omega
      have hmove : cutSize H (insert w P) (Q.erase w) + (P.filter (H.Adj w)).card =
          cutSize H P Q + (Q.filter (H.Adj w)).card :=
        cutSize_move_from_Q H (Finset.mem_union_right A2 hwW1) hdisj_PQ
      have hdeg_le : (Q.filter (H.Adj w)).card ≤ (P.filter (H.Adj w)).card := by omega
      have h3 := hdeg3 w hw_notA2
      have hsp := hdeg_split w
      omega
    exact ⟨Finset.mem_univ w, hw_notA2, hw_notI, by omega, by omega⟩
  -- Step 5: Pick the smaller of `Q` and `P ∪ W_bad`.
  by_cases hQ_le : Q.card ≤ Fintype.card γ / 2
  · exact ⟨Q, hQ_dom, by omega⟩
  · refine ⟨P ∪ W_bad, hPbad_dom, ?_⟩
    have hP_le : P.card ≤ Fintype.card γ / 2 := by omega
    have h1 : (P ∪ W_bad).card ≤ P.card + W_bad.card := Finset.card_union_le P W_bad
    have h2 : W_bad.card ≤ (Finset.univ.filter fun w : γ =>
        w ∉ A2 ∧ w ∉ I ∧ (I.filter (H.Adj w)).card = 1 ∧ s w = 0).card :=
      Finset.card_le_card hWbad_sub
    omega

end PhiPartition

/-! ## Part 4: Main Theorem — `GraphConjecture392f` for `2 ≤ G.minDegree` -/

open scoped Classical in
/-- Per-component 2-domination bound for a component `VC` of `G - S`. -/
private lemma component_dom_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) (S VC : Finset α)
    (hdisj_S : Disjoint S VC)
    (hno_cross : ∀ v ∈ VC, ∀ u : α, G.Adj v u → u ∈ S ∨ u ∈ VC) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun T => Finset.univ.filter fun v => ∃ u ∈ T, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    ∃ (MC : Finset (Sym2 α)) (DC : Finset α),
      IsEdgeMatching G MC ∧
      (∀ e ∈ MC, ∀ v ∈ e, v ∈ N A2 ∧ v ∈ VC) ∧
      DC ⊆ VC ∧
      (∀ v ∈ VC, v ∉ DC → 2 ≤ ((S ∪ DC).filter (G.Adj v)).card) ∧
      DC.card ≤ VC.card / 2 + MC.card + (X ∩ VC).card := by
  intro Ad A2 N X
  have hdeg_ge2 : ∀ v : α, 2 ≤ G.degree v := fun v => hδ.trans (G.minDegree_le_degree v)
  let NA2C : Finset α := N A2 ∩ VC
  let GNA2C := G.induce (↑NA2C : Set α)
  obtain ⟨MC_sub, hMC_sub, hMC_card⟩ := exists_max_matching GNA2C
  let emb_NA2C : GNA2C ↪g G := SimpleGraph.Embedding.induce (↑NA2C : Set α)
  let MC : Finset (Sym2 α) := MC_sub.map (sym2Emb emb_NA2C)
  have hMC : IsEdgeMatching G MC := isEdgeMatching_map_emb emb_NA2C hMC_sub
  have hMC_verts : ∀ e ∈ MC, ∀ v ∈ e, v ∈ N A2 ∧ v ∈ VC := by
    intro e he v hve
    rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.mp hve with ⟨x, _, rfl⟩
    exact Finset.mem_inter.mp x.2
  have hcov_sub_NA2C : coveredSet MC ⊆ NA2C := by
    intro v hv
    rcases (mem_coveredSet_iff MC v).mp hv with ⟨e, he, hve⟩
    exact Finset.mem_inter.mpr (hMC_verts e he v hve)
  have hcov_sub_VC : coveredSet MC ⊆ VC :=
    hcov_sub_NA2C.trans Finset.inter_subset_right
  have hNA2C_indep : ∀ x ∈ NA2C \ coveredSet MC, ∀ y ∈ NA2C \ coveredSet MC, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rw [Finset.mem_sdiff, mem_coveredSet_iff] at hx hy
    have hx' : ¬ IsCovered MC_sub ⟨x, hx.1⟩ := by
      rintro ⟨e', he', hxe'⟩
      exact hx.2 ⟨(sym2Emb emb_NA2C) e', Finset.mem_map_of_mem _ he',
        Sym2.mem_map.mpr ⟨⟨x, hx.1⟩, hxe', rfl⟩⟩
    have hy' : ¬ IsCovered MC_sub ⟨y, hy.1⟩ := by
      rintro ⟨e', he', hye'⟩
      exact hy.2 ⟨(sym2Emb emb_NA2C) e', Finset.mem_map_of_mem _ he',
        Sym2.mem_map.mpr ⟨⟨y, hy.1⟩, hye', rfl⟩⟩
    have hadj' : GNA2C.Adj ⟨x, hx.1⟩ ⟨y, hy.1⟩ := hadj
    have hM_ins := isEdgeMatching_insert GNA2C hMC_sub hadj' hx' hy'
    have hnotmem : s((⟨x, hx.1⟩ : {v : α // v ∈ (↑NA2C : Set α)}), ⟨y, hy.1⟩) ∉ MC_sub :=
      fun h => hx' ⟨_, h, Sym2.mem_mk_left _ _⟩
    have hle := card_le_matchingNumNat GNA2C hM_ins
    rw [Finset.card_insert_of_notMem hnotmem, hMC_card] at hle
    omega
  let S_ext : Finset α := S ∪ coveredSet MC
  let s_ext (v : α) : ℕ := (S_ext.filter (G.Adj v)).card
  let rem : Finset α := (VC \ coveredSet MC).filter fun v => ¬ (v ∈ A2 ∧ s_ext v = 2)
  have hrem_sub_VC : rem ⊆ VC := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrem_disj_Sext : Disjoint rem S_ext := by
    rw [Finset.disjoint_left]; intro v hv hvS
    have hv_sd := (Finset.mem_filter.mp hv).1
    rcases Finset.mem_union.mp hvS with h1 | h2
    · exact Finset.disjoint_left.mp hdisj_S h1 (Finset.mem_sdiff.mp hv_sd).1
    · exact (Finset.mem_sdiff.mp hv_sd).2 h2
  have hrem_closed : ∀ v ∈ rem, ∀ u : α, G.Adj v u → u ∈ S_ext ∨ u ∈ rem := by
    intro v hv u hadj
    by_cases huS : u ∈ S_ext
    · exact Or.inl huS
    · right
      have huVC : u ∈ VC := by
        rcases hno_cross v (hrem_sub_VC hv) u hadj with h1 | h2
        · exact absurd (Finset.mem_union_left _ h1) huS
        · exact h2
      have hu_sd : u ∈ VC \ coveredSet MC :=
        Finset.mem_sdiff.mpr ⟨huVC, fun h => huS (Finset.mem_union_right _ h)⟩
      refine Finset.mem_filter.mpr ⟨hu_sd, ?_⟩
      rintro ⟨huA2, hu_s2⟩
      have hsub : S_ext.filter (G.Adj u) ⊆ G.neighborFinset u := by
        intro z hz; exact (SimpleGraph.mem_neighborFinset G u z).mpr (Finset.mem_filter.mp hz).2
      have hv_nb : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr (G.adj_symm hadj)
      have hv_not_Sext : v ∉ S_ext.filter (G.Adj u) :=
        fun h => Finset.disjoint_left.mp hrem_disj_Sext hv (Finset.mem_filter.mp h).1
      have hlt : (S_ext.filter (G.Adj u)).card < (G.neighborFinset u).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
          hv_not_Sext (heq ▸ hv_nb)⟩)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hlt
      have hu_deg2 : G.degree u = 2 := (Finset.mem_filter.mp huA2).2
      dsimp only [s_ext] at hu_s2
      omega
  let H := G.induce (↑rem : Set α)
  let sH (v : {x : α // x ∈ (↑rem : Set α)}) : ℕ := s_ext v.1
  have hdeg_eq : ∀ v : {x : α // x ∈ (↑rem : Set α)}, H.degree v + sH v = G.degree v.1 := by
    intro v
    have hnb_eq : G.neighborFinset v.1 =
        S_ext.filter (G.Adj v.1) ∪ rem.filter (G.Adj v.1) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hadj
        rcases hrem_closed v.1 v.2 u hadj with h1 | h2
        · exact Or.inl ⟨h1, hadj⟩
        · exact Or.inr ⟨h2, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    have hdisj_nb : Disjoint (S_ext.filter (G.Adj v.1)) (rem.filter (G.Adj v.1)) :=
      Finset.disjoint_filter_filter hrem_disj_Sext.symm
    have hHdeg : H.degree v = (rem.filter (G.Adj v.1)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        rw [Set.mem_toFinset] at hu
        exact Finset.mem_filter.mpr ⟨u.2, hu⟩
      · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
      · intro u hu
        rw [Finset.mem_filter] at hu
        exact ⟨⟨u, hu.1⟩, Set.mem_toFinset.mpr hu.2, rfl⟩
    rw [hHdeg, ← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq,
      Finset.card_union_of_disjoint hdisj_nb]
    dsimp only [sH, s_ext]
    omega
  let A2H : Finset {x : α // x ∈ (↑rem : Set α)} := Finset.univ.filter fun v => v.1 ∈ A2
  let IH : Finset {x : α // x ∈ (↑rem : Set α)} := Finset.univ.filter fun v => v.1 ∈ N A2
  have hIH_indep : ∀ x ∈ IH, ∀ y ∈ IH, ¬ H.Adj x y := by
    intro x hx y hy hadj
    have hx' : x.1 ∈ NA2C \ coveredSet MC := by
      have hsd := (Finset.mem_filter.mp x.2).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_sdiff.mp hsd).1⟩, (Finset.mem_sdiff.mp hsd).2⟩
    have hy' : y.1 ∈ NA2C \ coveredSet MC := by
      have hsd := (Finset.mem_filter.mp y.2).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hy).2, (Finset.mem_sdiff.mp hsd).1⟩, (Finset.mem_sdiff.mp hsd).2⟩
    exact hNA2C_indep x.1 hx' y.1 hy' hadj
  have hdisj_A2I : Disjoint A2H IH := by
    rw [Finset.disjoint_left]; intro u huA huI
    have huA2 : u.1 ∈ A2 := (Finset.mem_filter.mp huA).2
    have hu_deg2 : G.degree u.1 = 2 := (Finset.mem_filter.mp huA2).2
    have hu_not_s2 : sH u ≠ 2 := fun hs2 => (Finset.mem_filter.mp u.2).2 ⟨huA2, hs2⟩
    have hu_sum : H.degree u + sH u = 2 := by rw [hdeg_eq u, hu_deg2]
    have hHpos : 0 < H.degree u := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hHpos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hHpos
    rw [SimpleGraph.mem_neighborFinset] at hy
    have hyI : y ∈ IH := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, u.1, huA2, hy⟩⟩
    exact hIH_indep u huI y hyI hy
  have hA2H_nb : ∀ u ∈ A2H, ∀ v : {x : α // x ∈ (↑rem : Set α)}, H.Adj u v → v ∈ IH := by
    intro u hu v hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, u.1, (Finset.mem_filter.mp hu).2, hadj⟩⟩
  have hIH_dom : ∀ x ∈ IH, 1 ≤ (A2H.filter (H.Adj x)).card + sH x := by
    intro x hx
    obtain ⟨_, u, huA2, hadj_ux⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).2
    have hadj_xu : G.Adj x.1 u := G.adj_symm hadj_ux
    rcases hrem_closed x.1 x.2 u hadj_xu with huS | hu_rem
    · have : 1 ≤ sH x := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hadj_xu⟩⟩
      omega
    · have : 1 ≤ (A2H.filter (H.Adj x)).card :=
        Finset.card_pos.mpr ⟨⟨u, hu_rem⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA2⟩, hadj_xu⟩⟩
      omega
  obtain ⟨DH, hDH_dom, hDH_card⟩ := phi_partition_bound H sH A2H IH hdisj_A2I
    (fun v => by rw [hdeg_eq v]; exact hdeg_ge2 v.1)
    (fun v hv => by
      rw [hdeg_eq v]
      have h2 := hdeg_ge2 v.1
      have hne2 : G.degree v.1 ≠ 2 := fun heq => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, heq⟩⟩)
      omega)
    hA2H_nb hIH_indep hIH_dom
  let DH_α : Finset α := DH.map ⟨Subtype.val, Subtype.val_injective⟩
  let DC : Finset α := coveredSet MC ∪ DH_α
  have hDC_sub : DC ⊆ VC := by
    refine Finset.union_subset hcov_sub_VC ?_
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
    exact hrem_sub_VC x.2
  let badH := Finset.univ.filter fun w : {x : α // x ∈ (↑rem : Set α)} =>
    w ∉ A2H ∧ w ∉ IH ∧ (IH.filter (H.Adj w)).card = 1 ∧ sH w = 0
  have hbad_le : badH.card ≤ (X ∩ VC).card := by
    have hmap_sub : badH.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ X ∩ VC := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
      rw [Finset.mem_filter] at hw
      obtain ⟨_, _, _, hI1, hs0⟩ := hw
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (IH.filter (H.Adj w)).card)
      have hyNA2 : y.1 ∈ N A2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      obtain ⟨_, u₀, hu₀A2, _⟩ := Finset.mem_filter.mp hyNA2
      have hmd2 : G.minDegree = 2 := by
        have hle : G.minDegree ≤ G.degree u₀ := G.minDegree_le_degree u₀
        have hdeg_u0 : G.degree u₀ = 2 := (Finset.mem_filter.mp hu₀A2).2
        omega
      have hAd_eq : Ad = A2 := by
        ext z; simp [Ad, A2, hmd2]
      have hcard_eq : (G.neighborFinset w.1 ∩ N Ad).card = (IH.filter (H.Adj w)).card := by
        rw [hAd_eq]
        refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ ?_ ?_
        · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
          rcases hrem_closed w.1 w.2 z hz.1 with hS | hrem
          · have : 0 < sH w := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hS, hz.1⟩⟩
            omega
          · exact hrem
        · intro z hz
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, hz.1⟩
        · intro z₁ _ z₂ _ heq; exact congrArg Subtype.val heq
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hxNA2 : x.1 ∈ N A2 := (Finset.mem_filter.mp hx.1).2
          exact ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w.1 x.1).mpr hx.2, hxNA2⟩, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_eq.trans hI1⟩,
        hrem_sub_VC w.2⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact Finset.card_le_card hmap_sub
  have hDC_dom : ∀ v ∈ VC, v ∉ DC → 2 ≤ ((S ∪ DC).filter (G.Adj v)).card := by
    intro v hvVC hvDC
    have hv_not_cov : v ∉ coveredSet MC := fun h => hvDC (Finset.mem_union_left _ h)
    have hv_not_DH : v ∉ DH_α := fun h => hvDC (Finset.mem_union_right _ h)
    by_cases hv_rem : v ∈ rem
    · have hv_not_DH' : (⟨v, hv_rem⟩ : {x : α // x ∈ (↑rem : Set α)}) ∉ DH :=
        fun h => hv_not_DH (Finset.mem_map.mpr ⟨⟨v, hv_rem⟩, h, rfl⟩)
      have hdom := hDH_dom ⟨v, hv_rem⟩ hv_not_DH'
      have hSext_sub : S_ext.filter (G.Adj v) ⊆ (S ∪ DC).filter (G.Adj v) :=
        Finset.filter_subset_filter _ (Finset.union_subset_union_right Finset.subset_union_left)
      have hDH_sub : DH_α.filter (G.Adj v) ⊆ (S ∪ DC).filter (G.Adj v) :=
        Finset.filter_subset_filter _ (Finset.subset_union_right.trans Finset.subset_union_right)
      have hdisj_SDH : Disjoint (S_ext.filter (G.Adj v)) (DH_α.filter (G.Adj v)) := by
        apply Finset.disjoint_filter_filter
        rw [Finset.disjoint_left]; intro z hzS hzDH
        rcases Finset.mem_map.mp hzDH with ⟨x, _, rfl⟩
        exact Finset.disjoint_left.mp hrem_disj_Sext x.2 hzS
      have hDH_card_eq : (DH_α.filter (G.Adj v)).card = (DH.filter (H.Adj ⟨v, hv_rem⟩)).card := by
        refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ ?_ ?_
        · rcases Finset.mem_map.mp (Finset.mem_filter.mp hz).1 with ⟨x, _, rfl⟩; exact x.2
        · intro z hz
          rw [Finset.mem_filter] at hz
          rcases Finset.mem_map.mp hz.1 with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨hx, hz.2⟩
        · intro z₁ _ z₂ _ heq; exact congrArg Subtype.val heq
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩, rfl⟩
      have hle := Finset.card_le_card (Finset.union_subset hSext_sub hDH_sub)
      rw [Finset.card_union_of_disjoint hdisj_SDH, hDH_card_eq] at hle
      dsimp only [sH, s_ext] at hdom
      omega
    · have hv_sd : v ∈ VC \ coveredSet MC := Finset.mem_sdiff.mpr ⟨hvVC, hv_not_cov⟩
      have hs2 : s_ext v = 2 := by
        by_contra hne2
        exact hv_rem (Finset.mem_filter.mpr ⟨hv_sd, fun h => hne2 h.2⟩)
      have hSext_sub : S_ext.filter (G.Adj v) ⊆ (S ∪ DC).filter (G.Adj v) :=
        Finset.filter_subset_filter _ (Finset.union_subset_union_right Finset.subset_union_left)
      have hle := Finset.card_le_card hSext_sub
      dsimp only [s_ext] at hs2
      omega
  have hDC_card : DC.card ≤ VC.card / 2 + MC.card + (X ∩ VC).card := by
    have h1 : DC.card ≤ (coveredSet MC).card + DH_α.card := Finset.card_union_le _ _
    have h2 : (coveredSet MC).card = 2 * MC.card := card_coveredSet G hMC
    have h3 : DH_α.card = DH.card := Finset.card_map _
    have h4 : Fintype.card {x : α // x ∈ (↑rem : Set α)} = rem.card := Fintype.card_coe rem
    have h5 : rem.card ≤ (VC \ coveredSet MC).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h6 : (VC \ coveredSet MC).card = VC.card - 2 * MC.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcov_sub_VC, h2]
    have h7 : 2 * MC.card ≤ VC.card := by
      rw [← h2]; exact Finset.card_le_card hcov_sub_VC
    rw [h4] at hDH_card
    change DH.card ≤ rem.card / 2 + badH.card at hDH_card
    omega
  exact ⟨MC, DC, hMC, hMC_verts, hDC_sub, hDC_dom, hDC_card⟩

omit [Fintype α] in
open scoped Classical in
/-- Disjoint matchings inside `T` have total size at most `matchingNumNat (G.induce T)`. -/
private lemma sum_matching_disjoint_le {ι : Type u} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) (T : Finset α) (VC : ι → Finset α) (MC : ι → Finset (Sym2 α))
    (hVC_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint VC)
    (hMC : ∀ i, IsEdgeMatching G (MC i))
    (hMC_verts : ∀ i, ∀ e ∈ MC i, ∀ v ∈ e, v ∈ T ∧ v ∈ VC i) :
    ∑ i : ι, (MC i).card ≤ matchingNumNat (G.induce (↑T : Set α)) := by
  let M_all : Finset (Sym2 α) := Finset.univ.biUnion MC
  have hMC_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint MC := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := (hMC_verts i₁ s(u, v) he₁ u (Sym2.mem_mk_left u v)).2
      have h2 := (hMC_verts i₂ s(u, v) he₂ u (Sym2.mem_mk_left u v)).2
      exact Finset.disjoint_left.mp (hVC_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne) h1 h2
  let emb_T : G.induce (↑T : Set α) ↪g G := SimpleGraph.Embedding.induce (↑T : Set α)
  let M_T : Finset (Sym2 {v : α // v ∈ (↑T : Set α)}) :=
    Finset.univ.filter fun e => (sym2Emb emb_T) e ∈ M_all
  have hM_T_card : M_T.card = M_all.card := by
    refine Finset.card_bij (fun e _ => (sym2Emb emb_T) e) ?_ ?_ ?_
    · intro e he; exact (Finset.mem_filter.mp he).2
    · intro e₁ _ e₂ _ h; exact (sym2Emb emb_T).injective h
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu := (hMC_verts i s(u, v) hei u (Sym2.mem_mk_left u v)).1
        have hv := (hMC_verts i s(u, v) hei v (Sym2.mem_mk_right u v)).1
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hM_T : IsEdgeMatching (G.induce (↑T : Set α)) M_T := by
    refine ⟨?_, ?_⟩
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      rcases Finset.mem_biUnion.mp he' with ⟨i, _, hei⟩
      induction e using Sym2.ind with
      | _ u v => exact (hMC i).1 s(u.1, v.1) hei
    · intro e₁ he₁ e₂ he₂
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he₁).2 with ⟨i₁, _, h1⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he₂).2 with ⟨i₂, _, h2⟩
      by_cases hi : i₁ = i₂
      · subst hi
        rcases (hMC i₁).2 _ h1 _ h2 with heq | hdisj
        · exact Or.inl ((sym2Emb emb_T).injective heq)
        · right; intro x ⟨hx1, hx2⟩
          exact hdisj x.1 ⟨Sym2.mem_map.mpr ⟨x, hx1, rfl⟩, Sym2.mem_map.mpr ⟨x, hx2, rfl⟩⟩
      · right; intro x ⟨hx1, hx2⟩
        have h1v := (hMC_verts i₁ _ h1 x.1 (Sym2.mem_map.mpr ⟨x, hx1, rfl⟩)).2
        have h2v := (hMC_verts i₂ _ h2 x.1 (Sym2.mem_map.mpr ⟨x, hx2, rfl⟩)).2
        exact Finset.disjoint_left.mp (hVC_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hi) h1v h2v
  have hle := card_le_matchingNumNat (G.induce (↑T : Set α)) hM_T
  rw [hM_T_card, Finset.card_biUnion hMC_disj] at hle
  exact hle

open scoped Classical in
/--
**Written on the Wall II — Conjecture 392f (for all graphs with `δ(G) ≥ 2`):**
For every finite simple connected graph `G` on `n > 2` vertices with minimum degree `≥ 2`,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A_\delta)| = 1\}|.$$
-/
theorem conjecture392f_of_minDegree_ge_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (kDominationNumber G 2 : ℝ) ≤
      matchingNumber G + matchingNumber (G.induce (↑(N A2) : Set α)) + X.card := by
  intro Ad A2 N X
  -- Step 1: Apply Tutte–Berge to `G`.
  obtain ⟨S, hTB⟩ := tutte_berge G
  let GS := G.induce ((↑S : Set α)ᶜ)
  have hTB_GS : S.card + ∑ C : GS.ConnectedComponent,
      (Finset.univ.filter fun v => GS.connectedComponentMk v = C).card / 2 ≤ matchingNumNat G := by
    convert hTB using 2
    refine Finset.sum_congr (by ext C; simp) fun C _ => ?_
    congr 2
  let VC (C : GS.ConnectedComponent) : Finset α :=
    Finset.univ.filter fun v => ∃ hv : v ∈ (↑S : Set α)ᶜ, GS.connectedComponentMk ⟨v, hv⟩ = C
  have hVC_card : ∀ C : GS.ConnectedComponent,
      (VC C).card = (Finset.univ.filter fun v : {x : α // x ∈ (↑S : Set α)ᶜ} =>
        GS.connectedComponentMk v = C).card := by
    intro C
    refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.choose⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.choose_spec⟩
    · intro v₁ _ v₂ _ heq
      exact congrArg Subtype.val heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx.2⟩, rfl⟩
  have hVC_disj : ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint VC := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hv1, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨hv2, h2⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (h1.symm.trans h2)
  have hVC_disj_S : ∀ C : GS.ConnectedComponent, Disjoint S (VC C) := by
    intro C
    rw [Finset.disjoint_left]
    intro v hvS hvC
    obtain ⟨hv_notS, _⟩ := (Finset.mem_filter.mp hvC).2
    exact hv_notS hvS
  have hVC_no_cross : ∀ C : GS.ConnectedComponent, ∀ v ∈ VC C, ∀ u : α,
      G.Adj v u → u ∈ S ∨ u ∈ VC C := by
    intro C v hvC u hadj
    by_cases huS : u ∈ S
    · exact Or.inl huS
    · right
      obtain ⟨hv_notS, hv_eq⟩ := (Finset.mem_filter.mp hvC).2
      have hu_notS : u ∈ (↑S : Set α)ᶜ := huS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_notS, ?_⟩
      have hadjGS : GS.Adj ⟨v, hv_notS⟩ ⟨u, hu_notS⟩ := hadj
      exact (ConnectedComponent.sound hadjGS.reachable).symm.trans hv_eq
  -- Step 2: Apply `component_dom_bound` to each component `C`.
  have hcomp_dom : ∀ C : GS.ConnectedComponent,
      ∃ (MC : Finset (Sym2 α)) (DC : Finset α),
        IsEdgeMatching G MC ∧
        (∀ e ∈ MC, ∀ v ∈ e, v ∈ N A2 ∧ v ∈ VC C) ∧
        DC ⊆ VC C ∧
        (∀ v ∈ VC C, v ∉ DC → 2 ≤ ((S ∪ DC).filter (G.Adj v)).card) ∧
        DC.card ≤ (VC C).card / 2 + MC.card + (X ∩ VC C).card :=
    fun C => component_dom_bound G hδ S (VC C) (hVC_disj_S C) (hVC_no_cross C)
  choose MC DC hMC hMC_verts hDC_sub hDC_dom hDC_card using hcomp_dom
  -- Step 3: Assemble global 2-dominating set `D := S ∪ ⋃ C, DC C`.
  let D : Finset α := S ∪ Finset.univ.biUnion DC
  have hD_dom : IsKDominating G 2 D := by
    intro v hvD
    rw [Finset.mem_union, not_or] at hvD
    have hv_notS : v ∈ (↑S : Set α)ᶜ := hvD.1
    let C := GS.connectedComponentMk ⟨v, hv_notS⟩
    have hvVC : v ∈ VC C := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_notS, rfl⟩
    have hvDC : v ∉ DC C := fun h => hvD.2 (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, h⟩)
    have hdom := hDC_dom C v hvVC hvDC
    have hsub : (S ∪ DC C).filter (G.Adj v) ⊆ D.filter (G.Adj v) := by
      refine Finset.filter_subset_filter _ (Finset.union_subset Finset.subset_union_left ?_)
      intro u hu
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hu⟩)
    exact hdom.trans (Finset.card_le_card hsub)
  -- Step 4: Bound `∑ C, (MC C).card ≤ matchingNumNat (G.induce N A2)`.
  have hMC_sum_le : ∑ C : GS.ConnectedComponent, (MC C).card ≤
      matchingNumNat (G.induce (↑(N A2) : Set α)) :=
    sum_matching_disjoint_le G (N A2) VC MC hVC_disj hMC hMC_verts
  -- Step 5: Bound `∑ C, (X ∩ VC C).card ≤ X.card`.
  have hX_sum_le : ∑ C : GS.ConnectedComponent, (X ∩ VC C).card ≤ X.card := by
    have hX_disj : ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint
        (fun C => X ∩ VC C) := by
      intro C₁ _ C₂ _ hne
      exact (hVC_disj (Finset.mem_univ C₁) (Finset.mem_univ C₂) hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hX_disj]
    refine Finset.card_le_card ?_
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨C, _, hvC⟩
    exact (Finset.mem_inter.mp hvC).1
  -- Step 6: Combine all bounds into the final inequality in `ℝ`.
  have hD_card_nat : D.card ≤ matchingNumNat G + matchingNumNat (G.induce (↑(N A2) : Set α)) + X.card := by
    have h1 : D.card ≤ S.card + ∑ C : GS.ConnectedComponent, (DC C).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h2 : ∑ C : GS.ConnectedComponent, (DC C).card ≤
        (∑ C : GS.ConnectedComponent, (VC C).card / 2) +
        (∑ C : GS.ConnectedComponent, (MC C).card) +
        (∑ C : GS.ConnectedComponent, (X ∩ VC C).card) := by
      have h2' := Finset.sum_le_sum fun C (_ : C ∈ Finset.univ) => hDC_card C
      simpa only [Finset.sum_add_distrib] using h2'
    have h3 : S.card + ∑ C : GS.ConnectedComponent, (VC C).card / 2 ≤ matchingNumNat G := by
      have hcongr : ∑ C : GS.ConnectedComponent, (VC C).card / 2 =
          ∑ C : GS.ConnectedComponent,
            (Finset.univ.filter fun v : {x : α // x ∈ (↑S : Set α)ᶜ} =>
              GS.connectedComponentMk v = C).card / 2 :=
        Finset.sum_congr rfl fun C _ => by rw [hVC_card C]
      rw [hcongr]
      exact hTB_GS
    calc D.card
        ≤ S.card + ∑ C : GS.ConnectedComponent, (DC C).card := h1
      _ ≤ S.card + ((∑ C : GS.ConnectedComponent, (VC C).card / 2) +
            (∑ C : GS.ConnectedComponent, (MC C).card) +
            (∑ C : GS.ConnectedComponent, (X ∩ VC C).card)) := Nat.add_le_add_left h2 _
      _ = (S.card + ∑ C : GS.ConnectedComponent, (VC C).card / 2) +
            (∑ C : GS.ConnectedComponent, (MC C).card) +
            (∑ C : GS.ConnectedComponent, (X ∩ VC C).card) := by simp only [Nat.add_assoc]
      _ ≤ matchingNumNat G + matchingNumNat (G.induce (↑(N A2) : Set α)) + X.card :=
          Nat.add_le_add (Nat.add_le_add h3 hMC_sum_le) hX_sum_le
  have hg2_nat : kDominationNumber G 2 ≤
      matchingNumNat G + matchingNumNat (G.induce (↑(N A2) : Set α)) + X.card :=
    (kDominationNumber_le_of_isKDominating G hD_dom).trans hD_card_nat
  have hμ1 : (matchingNumNat G : ℝ) ≤ matchingNumber G := by
    convert matchingNumNat_cast_le_matchingNumber G
  have hμ2 : (matchingNumNat (G.induce (↑(N A2) : Set α)) : ℝ) ≤
      matchingNumber (G.induce (↑(N A2) : Set α)) := by
    convert matchingNumNat_cast_le_matchingNumber (G.induce (↑(N A2) : Set α))
  have hg2_real : (kDominationNumber G 2 : ℝ) ≤
      (matchingNumNat G : ℝ) + (matchingNumNat (G.induce (↑(N A2) : Set α)) : ℝ) + (X.card : ℝ) := by
    exact_mod_cast hg2_nat
  calc (kDominationNumber G 2 : ℝ)
      ≤ (matchingNumNat G : ℝ) + (matchingNumNat (G.induce (↑(N A2) : Set α)) : ℝ) + (X.card : ℝ) :=
        hg2_real
    _ ≤ matchingNumber G + matchingNumber (G.induce (↑(N A2) : Set α)) + (X.card : ℝ) :=
        add_le_add (add_le_add hμ1 hμ2) le_rfl

end Wowii392f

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
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card :=
  Wowii392f.conjecture392f_of_minDegree_ge_two G hδ

end WrittenOnTheWallII.GraphConjecture392f
