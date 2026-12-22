import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1

-- Step Erdos50.erdos_50.R1.H1.R1.H2: hypothesis H2 of reduction Erdos50.erdos_50.R1.H1.R1
-- Credit: @ryanchard
-- Off the closure of the ratio set, a small ball avoids every ratio; inside it the gap lemma
-- of the reduction gives f c = f x.

open Filter Set Topology

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H1_R1.H2 := by
  intro f hf x hx hxc
  let V := {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n}
  have ho : IsOpen (Ioo (0 : ℝ) 1 ∩ (closure V)ᶜ) :=
    isOpen_Ioo.inter isClosed_closure.isOpen_compl
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp ho x ⟨hx, hxc⟩
  rw [Real.ball_eq_Ioo] at h
  refine ⟨δ, hδ, fun c hc => ?_⟩
  have gap {a b : ℝ} (ha : a ∈ Ioo (x - δ) (x + δ))
      (hb : b ∈ Ioo (x - δ) (x + δ)) (hab : a ≤ b) : f a = f b := by
    apply OMA.R_Erdos50_erdos_50_R1_H1_R1.density_eq_on_ratio_gap f hf
      (Ioo_subset_Icc_self (h ha).1) (Ioo_subset_Icc_self (h hb).1) hab
    exact Set.eq_empty_iff_forall_notMem.mpr fun r hr =>
      (h ⟨ha.1.trans_le hr.1.1, hr.1.2.trans_lt hb.2⟩).2 (subset_closure hr.2)
  have ht : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  exact (le_total c x).elim (gap hc ht) fun e => (gap ht hc e).symm
