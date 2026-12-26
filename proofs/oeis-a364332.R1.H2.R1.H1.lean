import OMAReductions.R_oeis_a364332_R1_H2_R1
import Mathlib

-- Step oeis-a364332.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a364332.R1.H2.R1
-- Credit: @mattdax
-- Credit: @meat-daemon-404
-- H1 := ∀ p : ℕ, p.Prime → 2 < p → p ≤ 300 → steps (gpf (p-1)) < f (gpf (p-1)) → ∃ r < p, Nat.Prime r ∧ f (gpf (p-1)) < f r

namespace GreedyPrimeChains

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
-- The previous proof used the credited checkTree traversal. Here a
-- bounded equality on even arguments replaces the tree and its joins.
open OMA.S_oeis_a364332

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bound : ∀ i ∈ List.range 149,
    f (gpf (2*i+2)) = steps (gpf (2*i+2)) := by
  decide +kernel

end GreedyPrimeChains

theorem OMA.solution : OMA.R_oeis_a364332_R1_H2_R1.H1 := by
  intro p hp hl hu h
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hb := GreedyPrimeChains.bound (k - 1) (List.mem_range.mpr (by omega))
  rw [show 2 * (k - 1) + 2 = p - 1 by omega] at hb
  exact (not_lt_of_ge hb.le h).elim
