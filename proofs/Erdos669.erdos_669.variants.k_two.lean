import FormalConjectures.ErdosProblems.«669»

/- Each line is spanned by a pair. On the parabola the pair is recovered by intersection.
Shortens the existing Lean argument. The first proof is credited to @Genbox. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos669.erdos_669.variants.k_two.lean
-- Revision by @meat-daemon-404.
open Erdos669 EuclideanGeometry Finset

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.k_two := by
  classical
  intro n
  let span (U : Finset ℝ²) := affineSpan ℝ (U : Set ℝ²)
  have pairs (S : Finset ℝ²) : linesWithAtLeastPointsFor 2 S ⊆ span '' S.powersetCard 2 := by
    rintro _ ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
    exact ⟨{p, q}, mem_powersetCard.2 ⟨insert_subset hp (singleton_subset_iff.2 hq), card_pair hpq⟩, by simp [span]⟩
  have upper : maxLinesAtLeast 2 n ≤ n.choose 2 := by
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    simpa using (Set.ncard_le_ncard (pairs S)).trans
      Set.ncard_image_le
  let pt (x : ℝ) : ℝ² := WithLp.toLp 2 ![x, x ^ 2]
  let S := (range n).map (⟨fun j : ℕ => pt j, fun x y h => by
    simpa [pt] using congrArg (· 0) h⟩ : ℕ ↪ ℝ²)
  have pairLine {U : Finset ℝ²} (hU : U ∈ S.powersetCard 2) :
      span U ∈ linesWithPointsFor 2 S ∧ (span U : Set ℝ²) ∩ S = U := by
    obtain ⟨hUS, hc⟩ := mem_powersetCard.1 hU
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hc
    obtain ⟨hp,hq⟩ : p ∈ S ∧ q ∈ S := by simpa [insert_subset_iff] using hUS
    have h : (span {p, q} : Set ℝ²) ∩ S = ({p, q} : Finset ℝ²) := by
      refine Set.Subset.antisymm ?_ fun _ hz => ⟨subset_affineSpan ℝ _ hz, hUS hz⟩
      rintro z ⟨hz, hzS⟩
      obtain ⟨x, _, rfl⟩ := mem_map.mp hp
      obtain ⟨y, _, rfl⟩ := mem_map.mp hq
      obtain ⟨w, _, rfl⟩ := mem_map.mp hzS
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1
        (by simpa [span] using! hz : pt w ∈ line[ℝ, pt x, pt y])
      have h₀ := congrArg (· 0) ht
      have h₁ := congrArg (· 1) ht
      simp [AffineMap.lineMap_apply_module, pt] at h₀ h₁
      have h : ((w : ℝ) - x) * ((w : ℝ) - y) = 0 := by linear_combination ((x : ℝ) + y) * h₀ - h₁
      simp [sub_eq_zero] at h
      rcases h with rfl | rfl <;> simp
    exact ⟨⟨⟨p, hp, q, hq, hpq, by simp [span]⟩, by rwa [h, Set.ncard_coe_finset]⟩, h⟩
  have lower : n.choose 2 ≤ maxLinesExactly 2 n := by
    refine le_csSup (lineCountsExactly_bddAbove 2 n) ⟨S, by simp [S], ?_⟩
    rw [((linesWithPointsFor_subset_linesWithAtLeastPointsFor 2 S).trans (pairs S)).antisymm
      (Set.image_subset_iff.2 fun _ hU => (pairLine hU).1), Set.InjOn.ncard_image fun U hU V hV h =>
      coe_injective (by rw [← (pairLine hU).2, ← (pairLine hV).2, h])]
    simp [S]
  have := erdos_669.variants.exactly_le_atLeast 2 n
  omega
