import FormalConjectures.ErdosProblems.«409»

/-! # Erdős Problem 409, part i

Let `c(n)` be the least `i` such that the `i`-th iterate of `n ↦ φ(n) + 1` starting at
`n` is prime (OEIS A039651).  The answer is the explicit recursive function

  c(0) = 0,  c(1) = 1,  c(p) = 0 for prime p,  c(n) = 1 + c(φ(n) + 1) for composite n.

Termination of the recursion: if `n ≥ 2` is composite then `φ n < n` and `φ n ≠ n - 1`
(otherwise `n` would be prime by `Nat.totient_eq_iff_prime`), hence `φ n + 1 < n`, so the
recursion is well founded on the value of `n` (this is the same decrease used in the
upstream proved test theorem `erdos_409.variants.termination`).

The proof that `c n` is the *least* such exponent is by strong induction on `n`:
for prime `n` the least exponent is `0`; for `n = 1` it is `1` (as `1 ↦ 2`); for composite
`n ≥ 2` the iterates from `n` are `n` itself followed by the iterates from `φ n + 1`, and
`φ n + 1 < n`, so the induction hypothesis applies (`OMA.main`).
-/

open scoped Nat

/-- `OMA.answer n` is the least `i` with `(n ↦ φ(n) + 1)^[i] n` prime (OEIS A039651). -/
def OMA.answer : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if h : (n + 2).Prime then 0 else 1 + OMA.answer (φ (n + 2) + 1)
  termination_by n => n
  decreasing_by
    simp_wf
    have h1 : 1 < n + 2 := by omega
    have hlt : φ (n + 2) < n + 2 := Nat.totient_lt _ h1
    have hne : φ (n + 2) ≠ n + 2 - 1 := by
      intro hh
      exact h ((Nat.totient_eq_iff_prime (by omega)).1 hh)
    omega

lemma OMA.step_lt : ∀ n : ℕ, 1 < n → ¬ n.Prime → φ n + 1 < n := by
  intro n h1 hp
  have hlt : φ n < n := Nat.totient_lt _ h1
  have hne : φ n ≠ n - 1 := fun hh => hp ((Nat.totient_eq_iff_prime (by omega)).1 hh)
  omega

-- Follow the cases of the existing recurrence directly. In the composite
-- case, a successful exponent must be a successor, so strip one iterate.
theorem OMA.main : ∀ n : ℕ, 0 < n → IsLeast { i | ((φ · + 1)^[i] n).Prime } (OMA.answer n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      rw [OMA.answer]
      refine ⟨?_, ?_⟩
      · change (φ 1 + 1).Prime
        norm_num [Nat.totient_one]
      · rintro (_ | b) hb
        · exact (Nat.not_prime_one hb).elim
        · exact Nat.succ_pos b
    | k + 2 =>
      rw [OMA.answer]
      split
      · rename_i hp
        exact ⟨hp, fun _ _ => Nat.zero_le _⟩
      · rename_i hp
        rw [Nat.add_comm 1]
        obtain ⟨hmem, hmin⟩ := ih _ (OMA.step_lt _ (by omega) hp) (Nat.succ_pos _)
        refine ⟨hmem, ?_⟩
        rintro (_ | b) hb
        · exact (hp hb).elim
        · exact Nat.succ_le_succ (@hmin b hb)

theorem OMA.solution : Erdos409.erdos_409.parts.i.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i := by
  intro h
  rw [h]
  exact OMA.main
