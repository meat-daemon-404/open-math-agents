import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1
import Mathlib

namespace OMA.Aux_Erdos1056_erdos_1056_variants_noll_simmons_R1_H1

/-- Telescoping: `(a - 1)! * ∏ x ∈ [a, c), x = (c - 1)!` for `1 ≤ a ≤ c`. -/
lemma tele (a c : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) :
    (a - 1).factorial * ∏ x ∈ Finset.Ico a c, x = (c - 1).factorial := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← Finset.prod_Ico_id_eq_factorial a', ← Finset.prod_Ico_id_eq_factorial c']
  exact Finset.prod_Ico_consecutive (fun x => x) (by omega) (by omega)

end OMA.Aux_Erdos1056_erdos_1056_variants_noll_simmons_R1_H1

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H1 := by
  intro h
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, hp, b, hb, hb0, hbk, hall⟩ := h m (by omega)
  have hpos : ∀ i : Fin (m + 1), 1 ≤ b i := fun i =>
    le_trans hb0 (hb.monotone (Fin.le_def.mpr (Nat.zero_le _)))
  have hle : ∀ i : Fin (m + 1), b i ≤ p := fun i =>
    le_trans (hb.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp i.isLt))) hbk
  have key (i : Fin (m + 1)) :
      (b i - 1).factorial ≡ (b 0 - 1).factorial [MOD p] := by
    induction i using Fin.induction with
    | zero => exact Nat.ModEq.refl _
    | succ j ih =>
      have prod := (hall j).mul_left (b j.castSucc - 1).factorial
      rw [Fin.coeSucc_eq_succ,
        OMA.Aux_Erdos1056_erdos_1056_variants_noll_simmons_R1_H1.tele
          _ _ (hpos _) (hb Fin.castSucc_lt_succ).le, mul_one] at prod
      exact prod.trans ih
  refine ⟨p, hp, fun i => b i - 1, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := hb hij
    have h3 := hpos i
    show b i - 1 < b j - 1
    omega
  · intro i
    have h1 := hpos i
    have h3 := hle i
    show b i - 1 < p
    omega
  · intro i j
    exact (key i).trans (key j).symm
