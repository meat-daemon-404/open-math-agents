import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H2_R1

/- Fix q. There are at most 2q(q+1) distinct primes dividing m with
   t ≤ p^(2q), by taking their product and using m ≤ t^(q+1).
   Each admissible divisor is determined by a subset of these primes. -/

open Finset Filter

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H2_R1.H2 := by
  intro q hq
  refine ⟨2 ^ ((q + 1) * (2 * q)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with t ht
  intro m hm hmt
  let S := m.primeFactors.filter (fun p => t ≤ p ^ (2 * q))
  have ht0 : 0 < t := by omega
  have ht1 : 1 < t := by omega
  have hm' : m ≤ t ^ (q + 1) := by
    have h : t ≤ t ^ q := by
      simpa using Nat.pow_le_pow_right ht0 (show 1 ≤ q by omega)
    calc
      m ≤ t ^ q + t := hmt
      _ ≤ t ^ q * 2 := by omega
      _ ≤ t ^ (q + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ ht
  have hprod : (∏ p ∈ S, p) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun p => p) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have hcard : S.card ≤ (q + 1) * (2 * q) := by
    apply (pow_right_strictMono₀ ht1).le_iff_le.mp
    calc
      t ^ S.card = ∏ _p ∈ S, t := by rw [prod_const]
      _ ≤ ∏ p ∈ S, p ^ (2 * q) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (mem_filter.mp hp).2)
      _ = (∏ p ∈ S, p) ^ (2 * q) := by rw [prod_pow]
      _ ≤ (t ^ (q + 1)) ^ (2 * q) :=
        Nat.pow_le_pow_left ((Nat.le_of_dvd hm hprod).trans hm') _
      _ = _ := (pow_mul _ _ _).symm
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)
  rw [← card_powerset]
  refine le_trans (card_le_card (t := S.powerset.image (fun A => ∏ p ∈ A, p)) ?_) card_image_le
  intro d hd
  obtain ⟨hd, hdiv⟩ := mem_filter.mp hd
  obtain ⟨_, _, hnd, hw⟩ := mem_filter.mp hd
  have hsq := (Nat.squarefree_iff_nodup_primeFactorsList (ne_zero_of_dvd_ne_zero hm.ne' hdiv)).mpr hnd
  refine mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
  intro p hp
  refine mem_filter.mpr ⟨Nat.primeFactors_mono hdiv hm.ne' hp, ?_⟩
  have h := (hw p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)).2.1
  rw [pow_mul] at h
  by_contra! hsmall
  exact h.not_ge ((Nat.pow_le_pow_left hsmall.le _).trans
    (Nat.pow_le_pow_right ht0 (Nat.le_succ _)))
