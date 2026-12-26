import OMAReductions.R_Erdos345_erdos_345_R1_H2_R2

-- Credit: @charlesbreeze
-- Credit: @meat-daemon-404
-- The previous proof used Bernoulli over the reals. Here the induction
-- controls the difference of the two powers before any cancellation.
theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H2_R2.H1 := by
  intro k j h
  have bound : (j+2)*(j+2)^k ≤ (j+2)*j^k + 2*k*(j+2)^k := by
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ]
      nlinarith only [Nat.mul_le_mul_right j ih, Nat.zero_le (k*(j+2)^k)]
  apply le_of_mul_le_mul_left _ (show 0 < j+2 by omega)
  nlinarith only [bound, Nat.mul_le_mul_right ((j+2)^k) (show 4*k ≤ j+2 by omega)]
