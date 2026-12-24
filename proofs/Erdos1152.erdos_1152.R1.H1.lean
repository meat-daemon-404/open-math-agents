import OMAReductions.R_Erdos1152_erdos_1152_R1

namespace Erdos1152H1Proof

open Filter
open scoped Topology

lemma ratio_tendsto (ε : ℕ → ℝ) (hpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((⌊(1 + ε n) * n⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hup : Tendsto (fun n : ℕ => 1 + ε n) atTop (𝓝 1) := by
    simpa using hε.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hfloor : n ≤ ⌊(1 + ε n) * n⌋₊ :=
      Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith [hpos n]))
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hfloor
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by have := hpos n; positivity)

end Erdos1152H1Proof

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1.H1 := by
  intro h nodes hcard hmem ε hpos hε
  obtain ⟨f, hf, hdiv⟩ := h nodes hcard hmem (fun n => ⌊(1 + ε n) * n⌋₊)
    (Erdos1152H1Proof.ratio_tendsto ε hpos hε)
  exact ⟨f, hf.continuousOn, fun p hdeg hint => hdiv p (fun n hn => Nat.le_floor (hdeg n hn).le) hint⟩
