import OMAReductions.R_Erdos20_erdos_20_R2
import Mathlib

/-!
# Spread-Family Sunflower Existence via Empty-Core Pairwise-Disjoint Extraction

Reduces `Erdos20.erdos_20.R2.H2` (showing that for every `k ≥ 3`, there exists a spread
parameter `r ≥ 1` such that every `r`-spread `m`-uniform family `G` with `|G| > r ^ m`
contains a `k`-sunflower) to the stronger pairwise-disjoint (empty-core) spread lemma,
split between the base case `k = 3` and the general case `k ≥ 4`:

- `H1` (Pairwise-disjoint spread lemma for `k = 3`): existence of `r ≥ 1` forcing `3`
  pairwise disjoint sets in every `r`-spread `m`-uniform family with `|G| > r ^ m`.
- `H2` (Pairwise-disjoint spread lemma for `k ≥ 4`): for every `k ≥ 4`, existence of `r ≥ 1`
  forcing `k` pairwise disjoint sets in every `r`-spread `m`-uniform family with `|G| > r ^ m`.

In `main`, we convert pairwise disjointness into the sunflower condition with empty kernel
`K := ∅` via `Finset.disjoint_iff_inter_eq_empty`.
-/

namespace OMA.R_Erdos20_erdos_20_R2_H2_R2

open scoped Classical

/-- Pairwise-disjoint (empty-core) spread lemma for `k = 3`. -/
def H1 : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧
    ∀ (α : Type) (m : ℕ) (G : Finset (Finset α)),
      0 < m → (∀ B ∈ G, B.card = m) → r ^ m < G.card →
      (∀ T : Finset α, T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) →
      ∃ S ⊆ G, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B

/-- Pairwise-disjoint (empty-core) spread lemma for every `k ≥ 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ r : ℕ, 1 ≤ r ∧
    ∀ (α : Type) (m : ℕ) (G : Finset (Finset α)),
      0 < m → (∀ B ∈ G, B.card = m) → r ^ m < G.card →
      (∀ T : Finset α, T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) →
      ∃ S ⊆ G, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B

theorem main :
    H1 → H2 → OMA.R_Erdos20_erdos_20_R2.H2 := by
  intro h1 h2 k hk
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨r, hr, hdisj⟩ := h1
    refine ⟨r, hr, fun α m G hm hcard hG hspread ↦ ?_⟩
    obtain ⟨S, hSG, hScard, hSdisj⟩ := hdisj α m G hm hcard hG hspread
    refine ⟨S, hSG, hScard, ∅, fun A hA B hB hne ↦ ?_⟩
    exact Finset.disjoint_iff_inter_eq_empty.mp (hSdisj A hA B hB hne)
  · obtain ⟨r, hr, hdisj⟩ := h2 k (by omega)
    refine ⟨r, hr, fun α m G hm hcard hG hspread ↦ ?_⟩
    obtain ⟨S, hSG, hScard, hSdisj⟩ := hdisj α m G hm hcard hG hspread
    refine ⟨S, hSG, hScard, ∅, fun A hA B hB hne ↦ ?_⟩
    exact Finset.disjoint_iff_inter_eq_empty.mp (hSdisj A hA B hB hne)

end OMA.R_Erdos20_erdos_20_R2_H2_R2
