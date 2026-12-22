import OMAReductions.R_Green100_green_100_variants_operator_norm_R1_H3_R1

-- Adapted from the proof by @jured100, following @romechenko.
theorem OMA.solution : OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H3 := by
  intro A _ finite p q u pp pq qp uq
  let a := (u : A) * p
  let b := p * (↑u⁻¹ : A)
  have ab : a * b = q := by
    simp [a, b, uq, mul_assoc, ← mul_assoc p p, pp]
  have ba : b * a = p := by simp [b, a, mul_assoc, pp]
  have qq : q * q = q := by simp [uq, mul_assoc, ← mul_assoc p p, pp]
  have expand {x y : A} (hx : x * q = x) (hy : q * y = y) :
      (x + (1 - q)) * (y + (1 - q)) = x * y + (1 - q) := by
    simp [add_mul, mul_add, sub_mul, mul_sub, hx, hy, qq]
  have h := finite (a + (1 - q)) (b + (1 - q)) (by
    rw [expand (x := a) (y := b) (by simp [a, mul_assoc, pq]) (by simp [b, ← mul_assoc, qp]), ab]
    abel)
  rw [expand (x := b) (y := a) (by simp [b, uq, ← mul_assoc, pp]) (by simp [a, uq, mul_assoc, pp]), ba] at h
  exact add_right_cancel (h.trans (by abel : 1 = q + (1 - q)))
