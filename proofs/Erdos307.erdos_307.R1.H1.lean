import OMAReductions.R_Erdos307_erdos_307_R1

-- Step Erdos307.erdos_307.R1.H1: hypothesis H1 of reduction Erdos307.erdos_307.R1
-- Credit: @ehsanmok

open Finset in
theorem OMA.solution : OMA.R_Erdos307_erdos_307_R1.H1 := by
  rintro ⟨P, Q, _, _, hP, hQ, heq⟩
  refine ⟨P, Q, hP, hQ, ?_⟩
  have key : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (0 : ℚ) < ∏ p ∈ S, (p : ℚ) ∧
      ∑ p ∈ S, (p : ℚ)⁻¹ = (∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℚ)) / ∏ p ∈ S, (p : ℚ) := by
    intro S hS
    have hpos : ∀ p ∈ S, (0 : ℚ) < p := fun p hp => by
      exact_mod_cast (hS p hp).pos
    have hprod := prod_pos hpos
    refine ⟨hprod, ?_⟩
    rw [sum_div]
    refine sum_congr rfl fun p hp => ?_
    rw [eq_div_iff hprod.ne', ← mul_prod_erase S (fun q => (q : ℚ)) hp,
      inv_mul_cancel_left₀ (hpos p hp).ne']
  obtain ⟨hPpos, hPs⟩ := key P hP
  obtain ⟨hQpos, hQs⟩ := key Q hQ
  have heqQ := congrArg (Nat.cast : ℕ → ℚ) heq
  push_cast at heqQ
  rw [hPs, hQs, div_mul_div_comm, ← heqQ, div_self (mul_pos hPpos hQpos).ne']
