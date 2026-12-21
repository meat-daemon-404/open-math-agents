import FormalConjectures.ErdosProblems.«454»
import Mathlib.NumberTheory.Chebyshev

/-
Pomerance's supporting-line argument for the prime number graph (Theorem 2.1),
<https://math.dartmouth.edu/~carlp/PDF/paper19.pdf>.
Shortening of the exact proof originally credited to @Genbox.
-/

open Filter Nat

private lemma E (c : ℕ) : ∀ᶠ n in atTop, c * n ≤ n.nth Nat.Prime := by
  have hp : Tendsto (fun n : ℕ => (n.nth Nat.Prime : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (nth_strictMono infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le one_pos),
    (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop (max 1 (c * (Real.log 4 + 1)))] with n hπ hlog
  simp only [Function.comp_apply, floor_natCast, max_le_iff] at *
  have : n ≤ (n.nth Nat.Prime).primeCounting :=
    (primeCounting'_nth_eq n).ge.trans (monotone_primeCounting' (le_succ _))
  rify at *
  grw [this, hπ, ← mul_div_assoc, div_le_iff₀ (by linarith), ← hlog.2]
  ring_nf
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos454.erdos_454.variants.two_le_limsup.lean
-- At the first minimum the left-hand comparison is strict.
theorem OMA.solution : type_of% @Erdos454.erdos_454.variants.two_le_limsup := by
  classical
  have eq : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext prime_iff.symm
  simp only [eq]
  refine le_limsup_of_frequently_le' (frequently_atTop.mpr fun N => ?_)
  let p := nth Nat.Prime
  let M := N + 1
  let c := p (M+1) + 1
  let g (i : ℕ) : ℤ := p i - (c : ℤ) * (i - M)
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [E (c+1)] with i hi
    zify at hi
    dsimp [g,p]
    nlinarith
  have ex : ∃ i, ∀ j, g i ≤ g j := (cofinite_eq_atTop ▸ hg).exists_forall_le
  let n := Nat.find ex
  have h : ∀ j, g n ≤ g j := Nat.find_spec ex
  have hn : M < n := by
    by_contra! w
    have : g n < 0 := (h (M+1)).trans_lt (by simp [g,c])
    dsimp [g] at this
    nlinarith
  have hn' : 1 < n := by omega
  refine ⟨n, by omega, ?_⟩
  suffices 2*p n + 2 ≤ Erdos454.f n by
    exact_mod_cast (show 2 ≤ Erdos454.f n - 2*p n by omega)
  simp only [Erdos454.f, if_neg hn'.not_ge, eq]
  have : Nonempty {i : Fin n // 0 < (i : ℕ)} := ⟨⟨⟨1,hn'⟩,one_pos⟩⟩
  refine le_ciInf fun ⟨⟨j,hj⟩,hj'⟩ => ?_
  change 0 < j at hj'
  have l : g n < g (n-j) := not_le.mp fun e =>
    Nat.find_min ex (show n-j < n by omega) fun k => e.trans (h k)
  have r := h (n+j)
  dsimp [g] at l r
  rw [Int.natCast_sub (by omega)] at l
  have odd (k) (hk : 0 < k) : Odd (p k) :=
    (prime_nth_prime k).odd_of_ne_two (by have := add_two_le_nth_prime k; omega)
  obtain ⟨d,hd⟩ := (odd (n+j) (by omega)).add_odd (odd (n-j) (by omega))
  change _ ≤ p (n+j) + p (n-j)
  have : 2*p n < p (n+j) + p (n-j) := by zify; linarith
  omega
