import OMAReductions.R_oeis_a020498_R1

open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48ad50be02d77c5bdcf206d65deed8d7b9580fcc/reductions/oeis-a236462.R1.lean#L37-L60 (via LTS Wiki)
lemma composite_prime_powers_card_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun i => IsPrimePow i ∧ ¬ Nat.Prime i)).card ≤
      (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  let pairs := (Finset.range (Nat.sqrt N + 1)).product (Finset.range (Nat.log 2 N + 1))
  let value (z : ℕ × ℕ) := z.1 ^ z.2
  have hsub : (Finset.range (N + 1)).filter (fun i => IsPrimePow i ∧ ¬ Nat.Prime i) ⊆
      pairs.image value := by
    intro i hi
    obtain ⟨hiN, hpp, hnp⟩ := Finset.mem_filter.mp hi
    have hiN' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiN)
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff i).mp hpp
    have hne : e ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
    have he2 : 2 ≤ e := by omega
    have hp2 : p * p ≤ N := by
      simpa only [← sq] using (Nat.pow_le_pow_right hp.pos he2).trans hiN'
    have hbase := Nat.le_sqrt.mpr hp2
    have hexp := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hp.two_le e).trans hiN')
    apply Finset.mem_image.mpr
    exact ⟨(p, e), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, rfl⟩
  calc
    _ ≤ (pairs.image value).card := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]

theorem OMA.solution : OMA.R_oeis_a020498_R1.H2 := by
  intro k
  have hs : Nat.sqrt (4 ^ k) = 2 ^ k := by
    rw [show 4 = 2 * 2 from rfl, mul_pow, Nat.sqrt_eq]
  have hl : Nat.log 2 (4 ^ k) = 2 * k := by
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, Nat.log_pow (by decide)]
  simpa only [hs, hl] using composite_prime_powers_card_le (4 ^ k)
