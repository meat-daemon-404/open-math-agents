import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2
import Mathlib

/-!
# Proof of `Erdos770.erdos_770.parts.ii.R2.H1`

Bridge: for `n ≥ N(M)` no `m` with `2 < m ≤ M` has `gcd(2ⁿ-1, …, mⁿ-1) = 1` (and `m = ⊤` gives an
empty gcd `0`), so `h n ≥ M + 1`; hence `M ≤ liminf h` for every `M`, i.e. the liminf is `⊤`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R2.H1 := by
  intro hyp
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  refine le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨N, hN⟩ := hyp M
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold Erdos770.h
  apply le_sInf
  rintro m ⟨h2, hg⟩
  by_contra! hlt
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
  exact hN n hn k (by exact_mod_cast h2) (by exact_mod_cast hlt.le) (by simpa using hg)
