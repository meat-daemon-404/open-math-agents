import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2
import Mathlib
open Finset

/-!
# Weighted averaging over shifts

Step H2 of reduction R10.H1.R2 of Erdős 142 (reduction by @bennybuoy): for S ⊆ [1, N] and any
real weights w there is a shift t with
|S| · Σ_{x < N} w(x) ≤ 2N · Σ_{x < N, x + N ∈ t + S} w(x). A double-counting lemma.

Proof. For each x < N the shifts t < 2N with x + N ∈ t + S correspond to the elements
s = x + N - t of S, so there are exactly |S| of them. Summing the right-hand sums over the 2N
shifts therefore gives |S| Σ w, and the largest of 2N numbers is at least their mean; no sign
condition on w is needed.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2.H2 := by
  intro N S w hN hS
  have key : ∀ x ∈ range N,
      ((range (2 * N)).filter (fun t => x + N ∈ S.image (t + ·))).card = S.card := by
    intro x hx
    have hxN := mem_range.mp hx
    apply card_bij' (fun t _ => x + N - t) (fun s _ => x + N - s)
    · intro t ht
      obtain ⟨s, hs, e⟩ := mem_image.mp (mem_filter.mp ht).2
      change t + s = x + N at e
      simpa [← e] using hs
    · intro s hs
      have hb := mem_Icc.mp (hS hs)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        mem_image.mpr ⟨s, hs, Nat.sub_add_cancel (by omega)⟩⟩
    · intro t ht
      obtain ⟨s, _, e⟩ := mem_image.mp (mem_filter.mp ht).2
      change t + s = x + N at e
      exact Nat.sub_sub_self (by omega)
    · intro s hs
      have hb := mem_Icc.mp (hS hs)
      exact Nat.sub_sub_self (by omega)
  have hsum : ∑ t ∈ range (2 * N),
      ∑ x ∈ (range N).filter (fun x => x + N ∈ S.image (t + ·)), w x
      = (S.card : ℝ) * ∑ x ∈ range N, w x := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun x hx => ?_)
    rw [← sum_filter, sum_const, key x hx, nsmul_eq_mul]
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := range (2 * N))
    (nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
  rw [← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul] at hlt
  push_cast at hlt
  exact lt_irrefl _ hlt

