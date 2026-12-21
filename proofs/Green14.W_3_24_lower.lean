import FormalConjectures.GreensOpenProblems.«14»

/-
Original contributor notes from the linked upstream version follow.
# `W 3 24 ≥ 593`

Upstream problem: Green14.W_3_24_lower (Ben Green's Open Problem 14).
This is a direct adaptation of our own published proof of the sibling Green14.W_3_23_lower, with the certificate of the
present problem. Also based on the earlier proof of this problem, credited to @Deldor14 (The Formal Conjectures Authors,
Apache-2.0), which itself adapted its finite-existence and certificate bridge from Dominic Dabish's Apache-2.0 Green14 proofs
(https://github.com/DomTheDeveloper/formal-conjectures, revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf).
Reused from the earlier proof of this problem: the certificate, i.e. the good partition of {1..592} for w(2;3,24) of
Ahmed, Kullmann and Snevily (https://arxiv.org/abs/1102.5433, Appendix A), here the same red mask in hexadecimal, shifted
by one bit; the overall plan (one kernel-checked bad colouring excludes every N up to 592, and `le_csInf` needs
nonemptiness, which comes from Hales-Jewett); the check by intersections of shifted big-number masks; restricting a
colouring to smaller N; proving that the difference of the AP is positive from the cardinality; building the AP with its
cardinality from injectivity; treating the two lengths by one statement.
Reused from the proof of W_3_23_lower: everything else, in particular the colouring `D` as a shifted numeral in `Fin 2`;
the masks `M v` and their shifted intersections `F (M v) d L`, where bit `a` survives iff the whole progression from `a`
has colour `v`; reading the terms of the AP off the set equality; and the nonemptiness argument by
`Combinatorics.exists_mono_homothetic_copy` (proved in Mathlib from Hales-Jewett): given bad colourings `c N` for all `N`,
colour the point (x, y) of ℕ × ℕ by `c (x + y + 1) (x + 1)`. A monochromatic homothetic copy of the antidiagonal
x + y = 23 lies on one antidiagonal, so it uses a single `N`, and its first coordinates form an AP of 24 terms in {1..N}.
That proof was based in part on the earlier proof of W_3_23_lower, also credited to @Deldor14, and on our own published
proof of Green14.W_3_38_lower (based in turn on a proof credited to @ldy985), from which come restricting one colouring of
the naturals, the numeral colouring, the reading of terms, and the use of `exists_mono_homothetic_copy`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ca4d09bd446e80d07f5aea468e4484ffcb37136/proofs/Green14.W_3_24_lower.lean
open Finset

def D (x : ℕ) : Fin 2 := .ofNat 2 (0x80001000084040a00046010112000018808000808c000024404010000281000004040080800002050000200808900000c4040004046000012202018800140808400020000400000 >>> x + 1)

def M v := Nat.ofBits fun i : Fin 593 => 0 < i.1 ∧ D i = v

def F (M d : ℕ) : ℕ → ℕ
  | 0 => M
  | n + 1 => F M d n &&& M >>> (n * d)

def A N (L : ℕ) (c : _ → Fin 2) v := ∃ s : Finset (Set.Icc 1 N), {(x : ℕ) | x ∈ s}.IsAPOfLength L ∧ ∀ x ∈ s, c x = v

theorem OMA.solution : type_of% @Green14.W_3_24_lower := by
  refine le_csInf (by_contra fun h => ?_) fun N h => not_lt.1 fun o => ?_
  · choose c q using fun N => not_forall.1 fun q => h ⟨N, q⟩
    obtain ⟨a, p, b, v, g⟩ := Combinatorics.exists_mono_homothetic_copy (antidiagonal 23) fun x => c (x.1 + x.2 + 1) ⟨x.1 + 1, by simp⟩
    let N := 23 * a + b.1 + b.2 + 1
    have k {L} (l : L < 25) : A N L (c N) v := by
      let f n := a * n + b.1 + 1
      have k n (h : n < L) : ∃ w, c N ⟨f n, w⟩ = v := by
        obtain ⟨j, y⟩ := Nat.le.dest (by omega : n ≤ 23)
        exact (by grind : a * n + b.1 + (a * j + b.2) + 1 = N) ▸ ⟨_, g (n, j) (by simpa)⟩
      have j : f.Injective := fun _ => by simp [f, p.ne']
      let s : Finset (Set.Icc 1 N) := .subtype _ ((range L).image f)
      have e : {(x : ℕ) | x ∈ s} = f '' Set.Iio L := by ext; simp [s]; grind
      refine ⟨s, ⟨b.1 + 1, a, e ▸ ⟨(j.encard_image _).trans ?_, ?_⟩⟩, by simp [s]; grind⟩
      simp [Set.encard]
      ext
      simp [f]
      ring_nf
    apply q N
    fin_cases v
    exacts [.inl (k (by simp)), .inr (k (by simp))]
  have P {l v} (K : ∀ d < 592, F (M v) (d + 1) (l + 2) = 0) : ¬A N (l + 2) (D ·) v := by
    rintro ⟨s, ⟨a, d, c, e⟩, k⟩
    have t n (h : n < l + 2) : (M v).testBit (a + n * d) := by
      obtain ⟨⟨_, w⟩, p, rfl⟩ := e.ge ⟨n, mod_cast h, rfl⟩
      simp [M, Nat.testBit_ofBits]; grind
    have q n (j : n ≤ l + 2) : (F (M v) d n).testBit a := by
      have := t 0
      induction n <;> simp [F, add_comm] <;> grind
    obtain _ | d := d
    · rw [e] at c
      simp [show ∃ x : ℕ, (x : ℕ∞) < l + 2 from ⟨0, by simp⟩] at c
      norm_cast at c; omega
    simpa [K d (by have := t 1; grind [M, Nat.testBit_ofBits])] using q _ le_rfl
  obtain h | h := h (D ·) <;> exact P (by decide +kernel) h
