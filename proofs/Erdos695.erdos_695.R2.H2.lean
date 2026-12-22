import OMAReductions.R_Erdos695_erdos_695_R2

theorem OMA.solution : OMA.R_Erdos695_erdos_695_R2.H2 := by
  intro B C hB hC q hq h0 n hwin
  let Slow (i m : ℕ) := ∀ t < m - i, q (i + t + 1) < q (i + t) ^ 2
  -- A window anchored at i yields the cubic bound at its right endpoint.
  have combine (i m : ℕ) (hi : i ≤ m) (hm : m ≤ n)
      (hbase : B ^ i * C ≤ q i ^ 2) (hs : Slow i m) : B ^ m ≤ q m ^ 3 := by
    have hw := hwin i (m - i) (by omega) hs
    rw [Nat.add_sub_of_le hi] at hw
    refine Nat.le_of_mul_le_mul_left ?_ hC
    calc C * B ^ m = (B ^ i * C) * B ^ (m - i) := by
           rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hi, mul_comm]
         _ ≤ q m ^ 2 * (C * q m) :=
           Nat.mul_le_mul (hbase.trans (Nat.pow_le_pow_left (hq hi) 2)) hw
         _ = C * q m ^ 3 := by ring
  have anchor (m : ℕ) (hm : m ≤ n) : ∃ i ≤ m, B ^ i * C ≤ q i ^ 2 ∧ Slow i m := by
    induction m with
    | zero =>
      refine ⟨0, le_rfl, ?_, fun t ht => by omega⟩
      rw [pow_zero, one_mul]
      exact ((Nat.le_mul_of_pos_left C hB).trans h0).trans (Nat.le_self_pow (by decide) _)
    | succ m ih =>
      obtain ⟨i, hi, hb, hs⟩ := ih (by omega)
      by_cases h : q (m + 1) < q m ^ 2
      · refine ⟨i, by omega, hb, fun t ht => ?_⟩
        by_cases ht' : t < m - i
        · exact hs t ht'
        rw [show i + t = m by omega]
        exact h
      · refine ⟨m + 1, le_rfl, ?_, fun t ht => by omega⟩
        calc B ^ (m + 1) * C = B ^ m * (B * C) := by rw [pow_succ, mul_assoc]
             _ ≤ q m ^ 3 * q m :=
               Nat.mul_le_mul (combine i m hi (by omega) hb hs) (h0.trans (hq (Nat.zero_le m)))
             _ = (q m ^ 2) ^ 2 := by ring
             _ ≤ q (m + 1) ^ 2 := Nat.pow_le_pow_left (le_of_not_gt h) 2
  obtain ⟨i, hi, hb, hs⟩ := anchor n le_rfl
  exact combine i n hi le_rfl hb hs
