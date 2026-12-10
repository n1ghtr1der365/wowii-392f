import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tutte–Berge Formula (Lovász 1975 Proof)

Self-contained formalization of the Tutte–Berge formula for finite simple graphs,
following Lovász's 1975 induction proof.
-/

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace Wowii392f

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A finite set of edges `M` is an edge-matching of `G` if every edge in `M` is an edge of `G`
and distinct edges in `M` share no vertices. -/
def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- Whether vertex `v` is covered (saturated) by edge-matching `M`. -/
def IsCovered (M : Finset (Sym2 α)) (v : α) : Prop :=
  ∃ e ∈ M, v ∈ e

/-- The set of vertices covered by `M`. -/
noncomputable def coveredSet (M : Finset (Sym2 α)) : Finset α :=
  by classical exact M.biUnion Sym2.toFinset

lemma mem_coveredSet_iff (M : Finset (Sym2 α)) (v : α) :
    v ∈ coveredSet M ↔ IsCovered M v := by
  classical
  simp only [coveredSet, Finset.mem_biUnion, Sym2.mem_toFinset, IsCovered]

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

/-- Natural-number matching number of a finite simple graph. -/
noncomputable def matchingNumNat (G : SimpleGraph α) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = k}

lemma matchingNumNat_bddAbove (G : SimpleGraph α) :
    BddAbove {k : ℕ | ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = k} := by
  refine ⟨Fintype.card α, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have := card_le_half_of_isEdgeMatching G hM
  omega

lemma isEdgeMatching_empty (G : SimpleGraph α) : IsEdgeMatching G ∅ :=
  ⟨by simp, by simp⟩

lemma matchingNumNat_nonempty (G : SimpleGraph α) :
    ({k : ℕ | ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = k}).Nonempty :=
  ⟨0, ∅, isEdgeMatching_empty G, rfl⟩

lemma card_le_matchingNumNat (G : SimpleGraph α) {M : Finset (Sym2 α)}
    (hM : IsEdgeMatching G M) : M.card ≤ matchingNumNat G :=
  le_csSup (matchingNumNat_bddAbove G) ⟨M, hM, rfl⟩

lemma exists_max_matching (G : SimpleGraph α) :
    ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = matchingNumNat G :=
  Nat.sSup_mem (matchingNumNat_nonempty G) (matchingNumNat_bddAbove G)

lemma isEdgeMatching_subset (G : SimpleGraph α) {M M' : Finset (Sym2 α)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) : IsEdgeMatching G M' :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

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

/-- Alternating path flip lemma: given two matchings `M₁, M₂` and a vertex `z` covered by `M₁`
and uncovered by `M₂`, flipping `M₂` along the alternating path starting at `z` either increases
the size of `M₂` by 1, or keeps the size equal while strictly increasing `(M₁ ∩ M₂).card` and
keeping every other vertex uncovered by `M₂` still uncovered. -/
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

/-- Lovász's factor-critical lemma: if `G` is connected and every vertex is missed by some
maximum matching of `G`, then `Fintype.card α / 2 ≤ matchingNumNat G`. -/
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

/-- Embedding on `Sym2` induced by a graph embedding. -/
def sym2Emb {β : Type u} {G' : SimpleGraph β} {G : SimpleGraph α} (f : G' ↪g G) :
    Sym2 β ↪ Sym2 α :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

/-- Lifting a matching along a graph embedding `f : G' ↪g G`. -/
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

/-- Equivalence on connected components induced by a graph isomorphism. -/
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
/-- **Tutte–Berge Formula (upper bound direction):**
For every finite simple graph `G`, there exists a subset `S : Finset α` such that
`S.card + ∑ C ∈ comp(G - S), C.card / 2 ≤ matchingNumNat G`. -/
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
    -- Case 1: Some vertex `v` is covered by EVERY maximum matching of `G`.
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
    -- Case 2: Every vertex is missed by some maximum matching of `G`.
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
    · -- Disconnected case: apply IH to each connected component `C` of `G` and take union of `S_C`.
      have hcomp_lt : ∀ C : G.ConnectedComponent,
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
      -- Walk in `G.induce (Sᶜ)` stays in a single component of `G` and lifts to `Hc C`.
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

end Wowii392f
