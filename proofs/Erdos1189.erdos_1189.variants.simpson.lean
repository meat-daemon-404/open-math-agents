import FormalConjectures.ErdosProblems.«1189»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dd6a9cf0635004039559bedc54c69a39cd7db3f/proofs/Erdos1189.erdos_1189.variants.simpson.lean
/- Shorter proof of Simpson's bound (Erdős 1189) through the Crittenden--Vanden Eynden theorem:
residue classes with moduli in `N` covering `2 ^ N.card` consecutive integers cover every integer. -/

open Finset

theorem ev {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (hω : ∀ i, ω i ≠ 0) (x : ℤ) : ∀ b : ι → ℂ,
    (∀ z, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) →
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro b h
    rw [card_insert_of_notMem hj] at h
    push_cast at h
    have e (z : ℤ) : ∑ i ∈ insert j s, b i * ω i ^ (z + 1) = ω j * (∑ i ∈ insert j s, b i * ω i ^ z) +
        ∑ i ∈ s, b i * (ω i - ω j) * ω i ^ z := by
      simp only [sum_insert hj, zpow_add_one₀ (hω _), mul_add, mul_sum, add_assoc, ← sum_add_distrib]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    have k := ih _ fun z h1 h2 => by
      have := e z
      rw [h _ (by omega) (by omega), h _ h1 (by omega)] at this
      simpa using this.symm
    simp only [k, add_zero] at e
    intro z
    induction z using Int.inductionOn' (b := x) with
    | zero => exact h _ le_rfl (by omega)
    | succ z _ ih => rw [e, ih, mul_zero]
    | pred z _ ih =>
      have := e (z - 1)
      rw [sub_add_cancel, ih] at this
      simpa [hω] using this.symm

/-- Crittenden--Vanden Eynden: residue classes with moduli in `N` that cover `2 ^ N.card`
consecutive integers cover all the integers. -/
theorem cw (N : Finset ℕ) (p : ∀ m ∈ N, 0 < m) (a : ℕ → ℤ) (x : ℤ)
    (w : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD m] := by
  classical
  let ζ : ℕ → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I / m)
  have q : ∀ m, ζ m ≠ 0 := fun m => Complex.exp_ne_zero _
  have u : ∀ z : ℤ, (∃ m ∈ N, z ≡ a m [ZMOD m]) ↔ ∏ m ∈ N, (1 - ζ m ^ (z - a m)) = 0 := by
    intro z
    rw [prod_eq_zero_iff]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [sub_eq_zero, eq_comm, (Complex.isPrimitiveRoot_exp m (p m hm).ne').zpow_eq_one_iff_dvd, Int.modEq_iff_dvd, dvd_sub_comm]
  have v : ∀ z : ℤ, ∏ m ∈ N, (1 - ζ m ^ (z - a m))
      = ∑ t ∈ N.powerset, (∏ m ∈ t, (-(ζ m ^ (-a m)))) * (∏ m ∈ t, ζ m) ^ z := by
    intro z
    rw [prod_congr rfl fun m _ => show 1 - ζ m ^ (z - a m) = -(ζ m ^ (-a m)) * ζ m ^ z + 1 by
      rw [sub_eq_add_neg z, zpow_add₀ (q m)]; ring, prod_add_one]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_mul_distrib, prod_zpow]
  simp only [u, v] at w ⊢
  exact ev _ _ (fun t => prod_ne_zero_iff.2 fun m _ => q m) x _ (by simpa using w)

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.variants.simpson := by
  rintro M ⟨⟨hgt, a, ha⟩, hirr⟩ n hn
  by_contra! hlt
  have gt (m) (hm : m ∈ M.erase n) := hgt m (mem_of_mem_erase hm)
  refine hirr _ (erase_ssubset hn) ⟨gt, a, cw (M.erase n) (fun m h => lt_trans Nat.zero_lt_one (gt m h)) a (a n + 1) ?_⟩
  intro z hz1 hz2
  obtain ⟨m, hm, hmz⟩ := ha z
  refine ⟨m, mem_erase.mpr ⟨?_, hm⟩, hmz⟩
  rintro rfl
  rw [card_erase_of_mem hn] at hz2
  have := Int.le_of_dvd (show 0 < z - a m by omega) (Int.modEq_iff_dvd.mp hmz.symm)
  have h2 : ((2 : ℤ) ^ (M.card - 1)) < m := mod_cast hlt
  omega
