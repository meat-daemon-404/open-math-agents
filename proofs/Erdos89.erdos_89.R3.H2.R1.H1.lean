import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1

-- Step Erdos89.erdos_89.R3.H2.R1.H1: hypothesis H1 of reduction Erdos89.erdos_89.R3.H2.R1
-- Credit: @oneski

open scoped EuclideanGeometry

lemma OMA_mdd_mono_R3H2R1H1 {m n : ℕ} (hmn : m ≤ n) :
    minimalDistinctDistances ℝ² m ≤ minimalDistinctDistances ℝ² n := by
  obtain ⟨P0, hP0⟩ := Infinite.exists_subset_card_eq ℝ² n
  have hne : {k : ℕ | ∃ points : Finset ℝ², points.card = n ∧ distinctDistances points = k}.Nonempty :=
    ⟨_, P0, hP0, rfl⟩
  obtain ⟨P, hP, hd⟩ := Nat.sInf_mem hne
  obtain ⟨T, hTP, hT⟩ := Finset.exists_subset_card_eq (s := P) (n := m) (by omega)
  have h1 : minimalDistinctDistances ℝ² m ≤ distinctDistances T :=
    Nat.sInf_le ⟨T, hT, rfl⟩
  exact h1.trans ((Finset.card_le_card
    (Finset.image_subset_image (Finset.offDiag_mono hTP)) : distinctDistances T ≤ distinctDistances P).trans_eq hd)

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R1.H1 := by
  rintro ⟨C, k₀, h⟩
  refine ⟨2 * C, 2 ^ k₀, fun n hn => ?_⟩
  let k := Nat.log 2 n
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hn))
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hhi
  have hm := OMA_mdd_mono_R3H2R1H1 hlo
  calc
    n ^ 2 ≤ 4 * (2 ^ k) ^ 2 := by dsimp [k]; nlinarith
    _ ≤ 4 * (C ^ 2 * minimalDistinctDistances ℝ² (2 ^ k) ^ 2 * k) :=
      Nat.mul_le_mul_left _ (h k (Nat.le_log_of_pow_le (by decide) hn))
    _ ≤ 4 * (C ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * k) := by gcongr
    _ = (2 * C) ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * k := by ring
