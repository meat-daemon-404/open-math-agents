import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1

open Erdos342 in
theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := by
  rintro ⟨b, hb, p, M, D, hp, _, hq⟩ a ha
  obtain rfl : a = b := funext fun n => by
    refine Nat.strongRecOn n ?_
    rintro (_|_|n) ih
    · rw [ha.1, hb.1]
    · rw [ha.2.1, hb.2.1]
    · have U : UniqueUlamSum a (n + 2) = UniqueUlamSum b (n + 2) := by
        ext m
        exact existsUnique_congr fun q => and_congr_right fun h => and_congr_right fun h' => by rw [ih _ (by omega), ih _ h']
      have A := ha.2.2 (n + 2) (by omega)
      have B := hb.2.2 (n + 2) (by omega)
      rw [U, ih (n + 2 - 1) (by omega)] at A
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      exacts [B.2.2 _ A.1 h A.2.1, A.2.2 _ B.1 h B.2.1]
  refine ⟨p, hp, Filter.eventually_atTop.2 ⟨M, fun m hm => ?_⟩⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := hq 1 r
  have h2 := hq 1 (r + 1)
  simp only [one_mul, ← add_assoc] at h1 h2
  dsimp only
  rw [add_right_comm M r, h1, h2]
  push_cast
  ring
