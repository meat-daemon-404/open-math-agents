import FormalConjectures.ErdosProblems.«669»

-- Original proof: @Genbox. Shortening: @mnewlin.
-- Ordered-pair proof by @meat-daemon-404.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos669.erdos_669.variants.limit_le.lean
open Erdos669 Finset Filter
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.limit_le := by
  classical
  intro k hk L hL
  have kp : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  refine le_of_tendsto hL ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have bound : maxLinesAtLeast k n ≤ n^2 / (k * (k-1)) := by
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    apply (Nat.le_div_iff_mul_le kp).mpr
    let T := linesWithAtLeastPointsFor k (S : Set ℝ²)
    let f := fun u : ℝ² × ℝ² => affineSpan ℝ {u.1,u.2}
    have fin : T.Finite := ((S ×ˢ S).image f).finite_toSet.subset (by
      rintro _ ⟨⟨p,hp,q,hq,_,rfl⟩,_⟩
      exact mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, rfl⟩)
    rw [Set.ncard_eq_toFinset_card T fin]
    have hsum := sum_card_fiberwise_eq_card_filter (S ×ˢ S) fin.toFinset f
    refine le_trans ?_ (hsum.le.trans ((card_filter_le _ _).trans (by simp [sq])))
    apply card_nsmul_le_sum
    intro l hl
    obtain ⟨⟨p,_,q,_,_,rfl⟩,h⟩ := fin.mem_toFinset.mp hl
    let U := S.filter fun x => x ∈ affineSpan ℝ ({p,q} : Set ℝ²)
    have he : (U : Set ℝ²) = (affineSpan ℝ {p,q} : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext; simp [U, and_comm]
    rw [← he, Set.ncard_coe_finset] at h
    refine le_trans (b := #U.offDiag) ?_ (card_le_card ?_)
    · rw [offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
    intro u hu
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hu
    obtain ⟨sa,la⟩ := mem_filter.mp ha
    obtain ⟨sb,lb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sa,sb⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne la lb ne⟩
  have pos : (0 : ℝ) < ↑(k * (k-1) : ℕ) := by exact_mod_cast kp
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ k by omega),
    ← Nat.cast_mul, div_le_div_iff₀ (by positivity) pos, Nat.cast_one, one_mul]
  exact_mod_cast (Nat.le_div_iff_mul_le kp).mp bound
