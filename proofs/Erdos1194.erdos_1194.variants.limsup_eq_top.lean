import FormalConjectures.ErdosProblems.«1194»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1194.erdos_1194.variants.limsup_eq_top.lean
-- The final uniformization argument follows the earlier proof (#448, #63412).
-- Block argument by @meat-daemon-404. Just beyond x ∈ A, all smaller
-- endpoints must themselves be large. Thus different nearby differences
-- have different upper endpoints, too many for the available spacing.

open Finset

lemma OMA.core (A : Set ℕ) (K : ℕ)
    (hsurj : ∀ n, 0 < n → ∃ a ∈ A, ∃ b ∈ A, a = b + n)
    (hK : ∀ a ∈ A, ∀ b ∈ A, b < a → a < K * (a - b)) : False := by
  let L := K * (K * 2) + 1
  obtain ⟨x,hx,y,_,hy⟩ := hsurj (K * (K * L + L) + L + 1) (by omega)
  have xp : 0 < x := by omega
  choose! a ha b hb e using fun i : ℕ => hsurj (x+i+1) (by omega)
  have big i (hi : i < L) : K * L < b i := by
    by_contra! h
    have := hK _ (ha i) _ hx (by rw [e]; omega)
    have := Nat.mul_le_mul_left K (show a i - x ≤ K * L + L by rw [e]; omega)
    have := e i
    omega
  have inj (i j : ℕ) (hi : i < L) (hj : j < L)
      (he : K * a i / x = K * a j / x) : i ≤ j := by
    have aux (u v : ℕ) (eq : K * a u / x = K * a v / x) : a u ≤ a v := by
      by_contra! h
      have h₁ := hK _ (ha u) _ (ha v) h
      rw [Nat.mul_sub] at h₁
      have h₂ : K * a u < K * a u / x * x + x := Nat.lt_div_mul_add xp
      rw [eq] at h₂
      have := Nat.div_mul_le_self (K * a v) x
      have := e u
      omega
    have h := le_antisymm (aux i j he) (aux j i he.symm)
    rw [e i, e j] at h
    by_contra! hji
    have := hK _ (hb j) _ (hb i) (by omega)
    have := Nat.mul_le_mul_left K (show b j - b i ≤ L by omega)
    have := big j hj
    omega
  obtain ⟨i,hi,j,hj,hne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range L) (t := range (K * (K * 2))) (by simp [L])
    (f := fun i => K * a i / x) (by
      intro i hi
      simp only [mem_coe, mem_range] at hi ⊢
      rw [Nat.div_lt_iff_lt_mul xp, mul_assoc, mul_assoc]
      have p := hK _ (ha i) _ (hb i) (by rw [e]; omega)
      rw [e i, Nat.add_sub_cancel_left] at p
      have := Nat.mul_le_mul_left K (show x+i+1 ≤ 2*x by omega)
      have kp : 0 < K := by by_contra! z; rw [show K = 0 by omega, zero_mul] at p; omega
      exact Nat.mul_lt_mul_of_pos_left (by rw [e i]; omega) kp)
  exact hne (le_antisymm (inj i j (mem_range.mp hi) (mem_range.mp hj) eq)
    (inj j i (mem_range.mp hj) (mem_range.mp hi) eq.symm))

theorem OMA.solution : type_of% @Erdos1194.erdos_1194.variants.limsup_eq_top := by
  intro A hA C
  by_contra hcon
  unfold Erdos1194.HasLargeElement at hcon
  rw [Filter.not_frequently, Filter.eventually_atTop] at hcon
  obtain ⟨n0, hn0⟩ := hcon
  obtain ⟨K0, hK0⟩ := exists_nat_ge C
  choose! f hf using fun d (hd : 0 < d) => hA.exists_isLargerElement hd
  refine OMA.core A (K0 + 1 + ∑ d ∈ range n0, f d) (fun n hn => ⟨f n, (hf n hn).1, (hf n hn).2⟩)
    fun a ha b hb hba => ?_
  have hpos : 0 < a - b := by omega
  have hL : Erdos1194.IsLargerElement A (a - b) a := ⟨ha, b, hb, by omega⟩
  by_cases hlt : a - b < n0
  · have := hL.unique hA hpos (hf _ hpos)
    have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.2 hlt)
    have := Nat.le_mul_of_pos_right (K0 + 1 + ∑ d ∈ range n0, f d) hpos
    omega
  · have h2 : (a : ℝ) < C * (a - b : ℕ) := not_le.1 fun h => hn0 _ (by omega) ⟨a, hL, h⟩
    have h5 : a < K0 * (a - b) := by
      rify [hba.le] at *
      nlinarith
    have := Nat.mul_le_mul_right (a - b) (show K0 ≤ K0 + 1 + ∑ d ∈ range n0, f d by omega)
    omega
