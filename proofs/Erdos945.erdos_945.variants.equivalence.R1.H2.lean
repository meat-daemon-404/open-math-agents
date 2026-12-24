import OMAReductions.R_Erdos945_erdos_945_variants_equivalence_R1

-- Credit: @mrcoven94
/-
# Erdős 945, from a constant exponent to the big-O bound

A sufficiently long interval contains two integers with equal divisor counts.
Start the collision interval at the later of the threshold and the first integer.
-/

open Erdos945 Filter Real

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_equivalence_R1.H2 := by
  rintro ⟨C, hC, hEv⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hEv
  refine ⟨fun _ => C + 1, Asymptotics.isBigO_const_one ℝ (C + 1) atTop, ?_⟩
  let t₀ := max X₀ 1
  let B := t₀ + log t₀ ^ C
  have hlim : Tendsto (fun x : ℝ => log x ^ (C + 1)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < C + 1)).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    hlim.eventually_ge_atTop B] with x hx hlog hB
  have hpos : 0 < log x := by linarith
  have hpow : 0 ≤ log x ^ (C + 1) := by positivity
  have hstep : 1 + log x ^ C ≤ log x ^ (C + 1) := by
    rw [rpow_add_one hpos.ne']
    have hone := one_le_rpow (by linarith : 1 ≤ log x) hC.le
    nlinarith
  refine le_trans ?_ (Nat.floor_le hpow)
  rw [Nat.cast_le]
  unfold F
  refine csSup_le ⟨0, 0, by simp [show 0 ≤ x by linarith], by simp⟩ ?_
  rintro k ⟨n, hnk, hinj⟩
  apply Nat.le_floor
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hpow
  by_contra! hlarge
  let t := max t₀ ((n : ℝ) + 1)
  have ht : t₀ ≤ t := le_max_left _ _
  have hn : (n : ℝ) < t := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hu : t + log t ^ C ≤ (n : ℝ) + k := by
    rcases le_total ((n : ℝ) + 1) t₀ with h | h
    · rw [show t = t₀ from max_eq_left h]
      exact hB.trans (hlarge.le.trans (le_add_of_nonneg_left (by positivity)))
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    have htx : (n : ℝ) + 1 ≤ x := (add_le_add_right hk' _).trans hnk
    have hmono := rpow_le_rpow (log_nonneg (show 1 ≤ (n : ℝ) + 1 by simp))
      (log_le_log (by positivity) htx) hC.le
    rw [show t = (n : ℝ) + 1 from max_eq_right h]
    linarith
  obtain ⟨a, b, hab, ha, hb, heq⟩ := hX₀ t ((le_max_left _ _).trans ht)
  have mem {m : ℕ} (hm : (m : ℝ) ∈ Set.Icc t (t + log t ^ C)) : m ∈ Set.Ioc n (n + k) :=
    ⟨by exact_mod_cast hn.trans_le hm.1, by exact_mod_cast hm.2.trans hu⟩
  exact hab (hinj (mem ha) (mem hb) heq)
