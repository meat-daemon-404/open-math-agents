import FormalConjectures.GreensOpenProblems.«14»

/-
# `W 3 38` lower bound

Certificate: the good partition of {1..1378} for w(2;3,38) of Ahmed, Kullmann and Snevily
(https://arxiv.org/abs/1102.5433, Appendix A), as in the earlier proof of this problem (credited to @ldy985), here as a red mask in hexadecimal shifted by one bit.
The argument follows the published proof of the sibling Green14.W_3_23_lower: nonemptiness from
`Combinatorics.exists_mono_homothetic_copy` on an antidiagonal, and the check with big-number bit operations, where `M v`
is the bit mask of colour `v` and `F (M v) d L` the intersection of its shifts by 0, d, ..., (L-1)d.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/98c5dc4fe4a525e8b7d52a2489cf7f2577be2230/proofs/Green14.W_3_38_lower.lean
-- Shortening adapted from https://github.com/lefttosolve2/open-math-agents/pull/331847
open Finset

def D (x : ℕ) : Fin 2 := .ofNat 2 (0x1000080000c0a0200000020800140400000001002000010c001000080040200000420000020801000000118200000084100000000218002020044004080000000020000001000021800002004400004108000000040200102000800081000000000408000028004010000200010000080144000000860000808002000400001800012010000108000000202004000002420000001a0008004000004002800001000404000800000000 >>> x + 1)

def M v := Nat.ofBits fun i : Fin 1379 => 0 < i.1 ∧ D i = v

def F (M d : ℕ) : ℕ → ℕ
  | 0 => M
  | n + 1 => F M d n &&& M >>> (n * d)

def A N (L : ℕ) (c : _ → Fin 2) v := ∃ s : Finset (Set.Icc 1 N), {(x : ℕ) | x ∈ s}.IsAPOfLength L ∧ ∀ x ∈ s, c x = v

theorem OMA.solution : type_of% @Green14.W_3_38_lower := by
  refine le_csInf (by_contra fun h => ?_) fun (N : ℕ) h => not_lt.1 fun o => ?_
  · choose c q using fun N => not_forall.1 fun q => h ⟨N, q⟩
    obtain ⟨a, p, b, v, g⟩ := Combinatorics.exists_mono_homothetic_copy (antidiagonal 37) fun x => c (x.1 + x.2 + 1) ⟨x.1 + 1, by simp⟩
    let N := 37 * a + b.1 + b.2 + 1
    have k {L} (l : L < 39) : A N L (c N) v := by
      let f n := a * n + b.1 + 1
      have k n (h : n < L) : ∃ w, c N ⟨f n, w⟩ = v := by
        obtain ⟨j, y⟩ := Nat.le.dest (by omega : n ≤ 37)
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
  have P {l v} (K : ∀ d < 1379, F (M v) (d + 1) (l + 2) = 0) : ¬A N (l + 2) (D ·) v := by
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
