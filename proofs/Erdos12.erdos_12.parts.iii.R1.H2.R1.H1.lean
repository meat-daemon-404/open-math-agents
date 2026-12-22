import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
import Mathlib

namespace OMAE12

lemma aux (c : ℕ → ℕ) (M : ℕ)
    (hM : ∀ K, ∑ k ∈ Finset.range K, c k * 2 ^ (K - k) ≤ M * 2 ^ K) :
    Summable (fun k => (c k : ℝ) / (2 ^ k : ℝ)) := by
  apply summable_of_sum_range_le (c := (M : ℝ)) (fun k => by positivity)
  intro K
  have hR : ∑ k ∈ Finset.range K, (c k : ℝ) * 2 ^ (K - k) ≤ (M : ℝ) * 2 ^ K := by
    exact_mod_cast hM K
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ K)
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hR
  intro k hk
  rw [pow_sub₀ (2 : ℝ) (by norm_num) (Finset.mem_range.mp hk).le, div_eq_mul_inv]
  ring

end OMAE12

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H1 := by
  intro h A hA
  obtain ⟨M, hM⟩ := h A (fun a ha b hb c hc hab hbc hdiv =>
    hbc.ne (hA.2 a ha b hb c hc hdiv hab (hab.trans hbc)))
  exact OMAE12.aux _ M hM
