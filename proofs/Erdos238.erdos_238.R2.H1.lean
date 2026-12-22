import OMAReductions.R_Erdos238_erdos_238_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2.H1 := by
  intro h2 c₁ hc₁ c₂ hc₂
  obtain ⟨N, hN⟩ := h2 (⌈2 * c₁⌉₊) c₂
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (2 : ℝ)] with x hNx h2x
  have hx0 : 0 ≤ x := by linarith
  have hX2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using h2x)
  obtain ⟨k, hk, f, m, hf, hg⟩ := hN ⌊x⌋₊ (Nat.le_floor hNx)
  refine ⟨k, ?_, f, m, fun i => ⟨le_trans (by exact_mod_cast (hf i).1) (Nat.floor_le hx0), (hf i).2⟩,
    fun i => hg i⟩
  have hL1 : 1 ≤ Nat.log 2 ⌊x⌋₊ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hX2)
  have hLR : (1 : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) := by exact_mod_cast hL1
  have hlogx : Real.log x < ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2 := by
    have h1 := (Nat.floor_lt hx0).mp (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊x⌋₊)
    push_cast at h1
    have hl := Real.log_lt_log (by linarith : 0 < x) h1
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hb : ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2 ≤ 2 * (Nat.log 2 ⌊x⌋₊ : ℝ) := by nlinarith
  have hceil : 2 * c₁ ≤ (⌈2 * c₁⌉₊ : ℝ) := Nat.le_ceil _
  have hkR : (⌈2 * c₁⌉₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) < k := by exact_mod_cast hk
  calc c₁ * Real.log x < c₁ * (((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2) :=
        mul_lt_mul_of_pos_left hlogx hc₁
    _ ≤ c₁ * (2 * (Nat.log 2 ⌊x⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hb hc₁.le
    _ = (2 * c₁) * (Nat.log 2 ⌊x⌋₊ : ℝ) := by ring
    _ ≤ (⌈2 * c₁⌉₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ < k := hkR
