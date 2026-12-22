import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R2

/- A smooth factor of a descending product is coprime to the binomial
coefficient when that coefficient has no small prime divisor. It therefore
divides the factorial, giving a uniform bound for each fixed `k`. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R2.H1 := by
  intro k
  refine (Set.finite_le_nat (k.factorial + k)).subset ?_
  rintro n ⟨hkn, hdef, hchoose⟩
  change n ≤ k.factorial + k
  unfold Erdos1093.deficiency at hdef
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans_eq hdef.symm)
  obtain ⟨hir, hs⟩ := mem_filter.mp hi
  have hik := mem_range.mp hir
  have hcop : (n - i).Coprime (n.choose k) := by
    refine Nat.coprime_of_dvd' fun p hp hpi hpc => ?_
    exact False.elim <| (Nat.not_lt_of_ge (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp hs p hp hpi)))
      (hchoose p hp hpc)
  have hdvd : n - i ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ hir
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdvd
  have hle : n - i ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos _) (hcop.dvd_of_dvd_mul_right hdvd)
  omega
