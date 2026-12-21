import OMAReductions.R_Green87_green_87_variants_exists_tendsto_R1

-- Credit: @steveDOTdigital.
-- Shorter proof by @meat-daemon-404 using nested intervals about the running means.

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Green87_green_87_variants_exists_tendsto_R1.H2 := by
  intro a C hC h
  let f (d : ℝ) (n : ℕ) := ((∑ j ∈ range (n+1), a j) + d) / (n+1 : ℝ)
  have b (n : ℕ) := abs_le.mp (h (n+1))
  simp only [Nat.cast_add_one] at b
  have lo : Monotone (f (-C)) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [f, Nat.cast_add_one, sum_range_succ _ (n+1)]
    field_simp
    linarith [(b n).1]
  have hi : Antitone (f C) := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [f, Nat.cast_add_one, sum_range_succ _ (n+1)]
    field_simp
    linarith [(b n).2]
  have mid (n : ℕ) : f (-C) n ≤ a (n+1) ∧ a (n+1) ≤ f C n := by
    unfold f
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [(b n).1, (b n).2]
  have t := tendsto_atTop_ciSup lo ⟨f C 0, by
    rintro _ ⟨n,rfl⟩
    exact (mid n).1.trans ((mid n).2.trans (hi (Nat.zero_le n)))⟩
  have u := t.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*C))
  rw [mul_zero, add_zero] at u
  refine ⟨_, (tendsto_add_atTop_iff_nat 1).mp (t.squeeze u (fun n => (mid n).1) ?_)⟩
  intro n
  refine (mid n).2.trans_eq ?_
  dsimp [f]
  ring
