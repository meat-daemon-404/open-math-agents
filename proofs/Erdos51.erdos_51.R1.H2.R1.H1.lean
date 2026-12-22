import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1
import Mathlib

/-!
# Erdos51.erdos_51.R1.H2.R1.H1: squarefree numbers have unbounded `d / φ d`

Take `d = N#`, the primorial. It is squarefree, and
`φ d / d = ∏_{p ≤ N} (1 - 1/p) ≤ exp (-∑_{p ≤ N} 1/p)`. The sum of prime reciprocals diverges
(`not_summable_one_div_on_primes`), so choose `N` with `∑_{p ≤ N} 1/p ≥ K`; then
`K ≤ exp (∑ 1/p)` and `K * φ d ≤ d`.
-/

open scoped BigOperators Nat

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R1.H1 := by
  intro K
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun i _ => by positivity) n)).mp
    not_summable_one_div_on_primes
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiv.eventually_ge_atTop (K : ℝ))
  have hS := hN (N + 1) (by omega)
  have hsum : ∑ i ∈ Finset.range (N + 1),
      Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i =
      ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
    rw [Nat.primesLE, Nat.primesBelow_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [hsum] at hS
  set S := ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ with hSdef
  refine ⟨primorial N, squarefree_primorial N, ?_⟩
  have hφq := Nat.totient_eq_mul_prod_factors (primorial N)
  rw [primeFactors_primorial] at hφq
  have hφ := congrArg (fun q : ℚ => (q : ℝ)) hφq
  push_cast at hφ
  have hterm : ∀ p ∈ Nat.primesLE N, (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
  have hP : ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) ≤ Real.exp (-S) := by
    rw [hSdef, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod hterm (fun p _ => Real.one_sub_le_exp_neg _)
  have hK : (K : ℝ) ≤ Real.exp S := hS.trans (by linarith [Real.add_one_le_exp S])
  have h := mul_le_mul hK hP (Finset.prod_nonneg hterm) (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have key : (K : ℝ) * φ (primorial N) ≤ primorial N := by
    rw [hφ, mul_left_comm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (primorial N))
  exact_mod_cast key
