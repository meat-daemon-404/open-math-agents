import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2
import Mathlib

-- Credit: @faddat (original proof).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/175190

/-!
# Step `Erdos159.erdos_159.R1.H1.R2.H1`

In a `C₄`-free graph two distinct vertices `a ≠ b` have at most one common neighbour: two
common neighbours `v ≠ w` give the cycle `a v b w`. Hence the sets of ordered pairs of
distinct neighbours of `v` inside `I` are pairwise disjoint subsets of `I.offDiag`, and the sum
of their sizes is at most `|I.offDiag|`.
-/

open Finset
open scoped Classical

namespace OMAStepErdos159R1H1R2H1

theorem c4 {m : ℕ} (G : SimpleGraph (Fin m)) {a b v w : Fin m} (hva : G.Adj v a)
    (hvb : G.Adj v b) (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b) (hvw : v ≠ w) :
    (SimpleGraph.cycleGraph 4).IsContained G := by
  have hav := hva.ne.symm
  have hbv := hvb.ne.symm
  have haw := hwa.ne.symm
  have hbw := hwb.ne.symm
  let f : Fin 4 → Fin m := ![a, v, b, w]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> simp_all
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj'] at hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [f]; first | assumption | exact G.adj_symm ‹_›)

end OMAStepErdos159R1H1R2H1

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R2.H1 := by
  intro m G hG I T
  have hdisj : (T : Set (Fin m)).PairwiseDisjoint (fun v => (I.filter (G.Adj v)).offDiag) := by
    intro v _ w _ hvw
    rw [Function.onFun, disjoint_left]
    intro x hxv hxw
    simp only [mem_offDiag, mem_filter] at hxv hxw
    exact hG (OMAStepErdos159R1H1R2H1.c4 G hxv.1.2 hxv.2.1.2 hxw.1.2 hxw.2.1.2 hxv.2.2 hvw)
  rw [← card_biUnion hdisj]
  exact card_le_card (biUnion_subset.mpr fun v _ => offDiag_mono (filter_subset _ _))
