import OMAReductions.R_Erdos98_erdos_98_R1
import Mathlib

-- Credit: @dogaozden (#114026) and @faddat (receipt 77793).
-- Source: https://lefttosolve.com/r/77793
-- Step Erdos98.erdos_98.R1.H1: integer bounds K * n ≤ h(n) for every K give h(n) / n → ∞.

open Filter

theorem OMA.solution : OMA.R_Erdos98_erdos_98_R1.H1 := by
  intro hK
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := hK ⌈b⌉₊
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hp : (0 : ℝ) < n := by exact_mod_cast hn0
  refine (Nat.le_ceil b).trans ((le_div_iff₀ hp).2 ?_)
  exact_mod_cast hN n hn
