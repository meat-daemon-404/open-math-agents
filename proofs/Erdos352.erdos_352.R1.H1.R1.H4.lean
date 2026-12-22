import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1
import Mathlib

/-! Every translated near-target triangle in the rectangle must use a hole.
A given hole is charged at most once in each of the three vertex positions. -/

open Finset

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1.H4 := by
  classical
  intro m _ S avoids lo hi u v near
  let W := Icc lo hi
  let T := W.filter fun x => x+u ∈ W ∧ x+v ∈ W
  let bad := fun (w : ℤ × ℤ) => T.filter fun x => x+w ∉ S
  have one (w : ℤ × ℤ) (hw : ∀ x ∈ T, x+w ∈ W) : (bad w).card ≤ (W \ S).card := by
    apply card_le_card_of_injOn (fun x => x+w)
    · intro x hx
      obtain ⟨t,miss⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hw x t,miss⟩
    · exact (add_left_injective w).injOn
  have cov : T ⊆ (bad 0 ∪ bad u) ∪ bad v := by
    intro x hx
    by_contra miss
    simp only [mem_union, bad, mem_filter, hx, true_and, add_zero, not_or, not_not] at miss
    have h := avoids x miss.1.1 (x+u) miss.1.2 (x+v) miss.2
    simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left,Prod.fst_sub,Prod.snd_sub] at h
    exact (not_lt_of_ge near) h
  have cap := card_le_card cov
  have uv := card_union_le (bad 0) (bad u)
  have all := card_union_le (bad 0 ∪ bad u) (bad v)
  have b0 := one 0 (fun x hx => by simpa using (mem_filter.mp hx).1)
  have bu := one u (fun _ hx => (mem_filter.mp hx).2.1)
  have bv := one v (fun _ hx => (mem_filter.mp hx).2.2)
  change T.card ≤ 3*(W \ S).card
  omega
