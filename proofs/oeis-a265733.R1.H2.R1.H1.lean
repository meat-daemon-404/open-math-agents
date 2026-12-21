import OMAReductions.R_oeis_a265733_R1_H2_R1

-- Step oeis-a265733.R1.H2.R1.H1
-- Credit: @meat-daemon-404
-- Source: https://oeis.org/A265733
-- Congruence argument adapted from @Air-crypto, reductions/oeis-a265733.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/pull/175412
-- The sum_period lemma and the target are from @sashaMSU, PR #229029.

/-
We upper-bound the original survivors by dropping some of the prime tests.
Choose a period p dividing 720 and a divisor M of the original modulus for
which the p-digit repunit vanishes. The weaker test uses only the length
and position modulo p. Certify a full block and the prefix separately,
using the slack in the first 720 positions to pay for the extra repunit.
-/

open Finset
open private rep raw rep_formula rep_add surviving ok period modulus from OMAReductions.R_oeis_a265733_R1
open private sum_period from OMAReductions.R_oeis_a265733_R1_H2_R1

namespace Sieve265733

private def count (p M a n : ℕ) : ℕ :=
  ∑ i ∈ range n, ((range 10).filter (fun d => d ≠ 1 ∧
    (raw a (i % p) d).gcd (M : ℤ) = 1)).card

private lemma weaken (p M r n : ℕ) (hn : n ≤ 720)
    (hd : M ∣ modulus) (hz : rep p % M = 0) (hp : 10 ^ p % M = 1) :
    surviving r n ≤ count p M (r % p) n := by
  have hmod : ∀ k : ℕ, rep (p*k) % M = 0 := by
    intro k
    induction k with
    | zero => simp [rep]
    | succ k ih =>
      rw [Nat.mul_succ, rep_add, Nat.add_mod, Nat.mul_mod, ih, hz]
      simp
  have hr : (rep r : ℤ) ≡ (rep (r % p) : ℤ) [ZMOD (M : ℤ)] := by
    have he : rep r % M = rep (r % p) % M := by
      conv_lhs => rw [← Nat.mod_add_div r p, rep_add, Nat.add_mod, Nat.mul_mod, hmod]
      simp
    exact_mod_cast he
  have hpow : (10 : ℤ)^p ≡ 1 [ZMOD (M : ℤ)] := by
    have hm : 1 < M := by
      by_cases h : M = 0
      · subst M
        simp [modulus] at hd
      exact hp ▸ Nat.mod_lt _ (by omega : 0 < M)
    have he : (10 : ℕ)^p ≡ 1 [MOD M] := by
      change 10^p % M = 1 % M
      rw [hp, Nat.mod_eq_of_lt hm]
    exact_mod_cast he
  apply sum_le_sum
  intro i hi
  apply card_le_card
  intro d h
  obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h₁, h₂, ?_⟩
  have hi' : i < period := (mem_range.mp hi).trans_le hn
  simp only [ok, Nat.mod_eq_of_lt hi', beq_iff_eq] at h₃
  have hsmall : (raw r i d).gcd (M : ℤ) = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul] at h₃
    exact Int.gcd_eq_one_of_gcd_mul_right_eq_one_left h₃
  have him : (10 : ℤ)^i ≡ (10 : ℤ)^(i % p) [ZMOD (M : ℤ)] := by
    conv_lhs => rw [← Nat.mod_add_div i p, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      (Int.ModEq.refl ((10 : ℤ)^(i % p))).mul (hpow.pow (i / p))
  have he : raw r i d % (M : ℤ) = raw (r % p) (i % p) d % (M : ℤ) :=
    hr.add ((Int.ModEq.refl ((d : ℤ) - 1)).mul him)
  rwa [← Int.gcd_emod, he, Int.gcd_emod] at hsmall

private lemma blocks (p M a q t : ℕ) :
    count p M a (p*q+t) = q * count p M a p + count p M a t := by
  unfold count
  apply sum_period
  intro k i
  simp [Nat.add_mod]

private lemma bound (p M r : ℕ) (hr : r < 720)
    (hdiv : p ∣ 720) (hd : M ∣ modulus) (hz : rep p % M = 0) (hp : 10^p % M = 1)
    (h : count p M (r%p) p ≤ 4*p ∧
      (720/p) * count p M (r%p) p + count p M (r%p) (r%p) + 1 ≤ 4*(720 + r%p)) :
    surviving r 720 ≤ 4*720 ∧ surviving r 720 + surviving r r + 1 ≤ 4*(720+r) := by
  let C := count p M (r%p)
  have hw : surviving r 720 ≤ 720 / p * C p := by
    apply (weaken p M r 720 le_rfl hd hz hp).trans
    have e := blocks p M (r%p) (720/p) 0
    rw [Nat.mul_div_cancel' hdiv, Nat.add_zero] at e
    simpa [C, show count p M (r%p) 0 = 0 by simp [count]] using e.le
  have ht : surviving r r ≤ r / p * C p + C (r%p) := by
    apply (weaken p M r r hr.le hd hz hp).trans
    have e := blocks p M (r%p) (r/p) (r%p)
    rw [add_comm (p * _), Nat.mod_add_div] at e
    exact e.le
  constructor
  · exact hw.trans ((Nat.mul_le_mul_left _ h.1).trans (by
      rw [mul_left_comm, mul_comm (720/p), Nat.mul_div_cancel' hdiv]))
  have he := Nat.mod_add_div r p
  have hb : r / p * C p ≤ 4 * (p * (r / p)) := by
    exact (Nat.mul_le_mul_left _ h.1).trans (by rw [mul_left_comm, mul_comm (r/p)])
  have h₂ := h.2
  change 720 / p * C p + C (r % p) + 1 ≤ 4 * (720 + r % p) at h₂
  omega

private def rows : List (ℕ × ℕ × List ℕ) := [
  (6, 111111, [1]),
  (18, 2111109, [4, 10, 16]),
  (30, 1946127975092301, [27]),
  (36, 213222009, [23, 35]),
  (48, 1907966647587, [9, 11, 15, 21, 23, 27, 35, 45, 47]),
  (60, 11990094454543666461, [21, 39]),
  (72, 2132433312009, [3, 9, 15, 27, 33, 39, 51, 57, 63]),
  (90, 36976431526753719, [2, 5, 17, 20, 26, 32, 41, 47, 56, 62, 71, 77, 86]),
  (144, 36251366304153, [2, 5, 8, 17, 20, 26, 29, 38, 41, 44, 53, 56, 62, 65, 74, 77, 86, 89, 92, 98, 101, 104, 110, 113, 116, 122, 125, 134]),
  (180, 41233934829175668959379, [8, 44, 80, 101, 128, 164]),
  (240, 2038519888878150540699837, [44, 68, 164, 185, 188, 233]),
  (360, 412380582226585865262749379, [50, 230]),
  (720, 7010469897851959709466739443, [14, 140, 158, 194, 338, 500, 569])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma coverage :
    ∀ i : Fin 720, ¬ 6 ∣ i.val → i.val ≠ 320 → i.val ≠ 464 → i.val ≠ 608 →
      ∃ b ∈ rows, i.val % b.1 ∈ b.2.2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget6_0 : ∀ a ∈ ([1] : List ℕ),
    count 6 111111 a 6 ≤ 4 * 6 ∧
    720 / 6 * count 6 111111 a 6 + count 6 111111 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget18_0 : ∀ a ∈ ([4, 10, 16] : List ℕ),
    count 18 2111109 a 18 ≤ 4 * 18 ∧
    720 / 18 * count 18 2111109 a 18 + count 18 2111109 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget30_0 : ∀ a ∈ ([27] : List ℕ),
    count 30 1946127975092301 a 30 ≤ 4 * 30 ∧
    720 / 30 * count 30 1946127975092301 a 30 + count 30 1946127975092301 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget36_0 : ∀ a ∈ ([23, 35] : List ℕ),
    count 36 213222009 a 36 ≤ 4 * 36 ∧
    720 / 36 * count 36 213222009 a 36 + count 36 213222009 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget48_0 : ∀ a ∈ ([9, 11, 15, 21, 23, 27, 35, 45, 47] : List ℕ),
    count 48 1907966647587 a 48 ≤ 4 * 48 ∧
    720 / 48 * count 48 1907966647587 a 48 + count 48 1907966647587 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget60_0 : ∀ a ∈ ([21, 39] : List ℕ),
    count 60 11990094454543666461 a 60 ≤ 4 * 60 ∧
    720 / 60 * count 60 11990094454543666461 a 60 + count 60 11990094454543666461 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget72_0 : ∀ a ∈ ([3, 9, 15, 27, 33, 39, 51, 57] : List ℕ),
    count 72 2132433312009 a 72 ≤ 4 * 72 ∧
    720 / 72 * count 72 2132433312009 a 72 + count 72 2132433312009 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget72_8 : ∀ a ∈ ([63] : List ℕ),
    count 72 2132433312009 a 72 ≤ 4 * 72 ∧
    720 / 72 * count 72 2132433312009 a 72 + count 72 2132433312009 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget90_0 : ∀ a ∈ ([2, 5, 17, 20, 26, 32] : List ℕ),
    count 90 36976431526753719 a 90 ≤ 4 * 90 ∧
    720 / 90 * count 90 36976431526753719 a 90 + count 90 36976431526753719 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget90_6 : ∀ a ∈ ([41, 47, 56, 62, 71, 77] : List ℕ),
    count 90 36976431526753719 a 90 ≤ 4 * 90 ∧
    720 / 90 * count 90 36976431526753719 a 90 + count 90 36976431526753719 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget90_12 : ∀ a ∈ ([86] : List ℕ),
    count 90 36976431526753719 a 90 ≤ 4 * 90 ∧
    720 / 90 * count 90 36976431526753719 a 90 + count 90 36976431526753719 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_0 : ∀ a ∈ ([2, 5, 8, 17] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_4 : ∀ a ∈ ([20, 26, 29, 38] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_8 : ∀ a ∈ ([41, 44, 53, 56] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_12 : ∀ a ∈ ([62, 65, 74, 77] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_16 : ∀ a ∈ ([86, 89, 92, 98] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_20 : ∀ a ∈ ([101, 104, 110, 113] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget144_24 : ∀ a ∈ ([116, 122, 125, 134] : List ℕ),
    count 144 36251366304153 a 144 ≤ 4 * 144 ∧
    720 / 144 * count 144 36251366304153 a 144 + count 144 36251366304153 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget180_0 : ∀ a ∈ ([8, 44, 80] : List ℕ),
    count 180 41233934829175668959379 a 180 ≤ 4 * 180 ∧
    720 / 180 * count 180 41233934829175668959379 a 180 + count 180 41233934829175668959379 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget180_3 : ∀ a ∈ ([101, 128, 164] : List ℕ),
    count 180 41233934829175668959379 a 180 ≤ 4 * 180 ∧
    720 / 180 * count 180 41233934829175668959379 a 180 + count 180 41233934829175668959379 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget240_0 : ∀ a ∈ ([44, 68] : List ℕ),
    count 240 2038519888878150540699837 a 240 ≤ 4 * 240 ∧
    720 / 240 * count 240 2038519888878150540699837 a 240 + count 240 2038519888878150540699837 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget240_2 : ∀ a ∈ ([164, 185] : List ℕ),
    count 240 2038519888878150540699837 a 240 ≤ 4 * 240 ∧
    720 / 240 * count 240 2038519888878150540699837 a 240 + count 240 2038519888878150540699837 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget240_4 : ∀ a ∈ ([188, 233] : List ℕ),
    count 240 2038519888878150540699837 a 240 ≤ 4 * 240 ∧
    720 / 240 * count 240 2038519888878150540699837 a 240 + count 240 2038519888878150540699837 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget360_0 : ∀ a ∈ ([50] : List ℕ),
    count 360 412380582226585865262749379 a 360 ≤ 4 * 360 ∧
    720 / 360 * count 360 412380582226585865262749379 a 360 + count 360 412380582226585865262749379 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget360_1 : ∀ a ∈ ([230] : List ℕ),
    count 360 412380582226585865262749379 a 360 ≤ 4 * 360 ∧
    720 / 360 * count 360 412380582226585865262749379 a 360 + count 360 412380582226585865262749379 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_0 : ∀ a ∈ ([14] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_1 : ∀ a ∈ ([140] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_2 : ∀ a ∈ ([158] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_3 : ∀ a ∈ ([194] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_4 : ∀ a ∈ ([338] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_5 : ∀ a ∈ ([500] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma budget720_6 : ∀ a ∈ ([569] : List ℕ),
    count 720 7010469897851959709466739443 a 720 ≤ 4 * 720 ∧
    720 / 720 * count 720 7010469897851959709466739443 a 720 + count 720 7010469897851959709466739443 a a + 1 ≤ 4 * (720+a) := by
  decide +kernel

private lemma joinBudgets {P : ℕ → Prop} {l r : List ℕ}
    (h : ∀ a ∈ l, P a) (k : ∀ a ∈ r, P a) : ∀ a ∈ l ++ r, P a := by
  intro a ha
  rcases List.mem_append.mp ha with e | e
  · exact h a e
  · exact k a e

private def rowValid (b : ℕ × ℕ × List ℕ) : Prop :=
    b.1 ∣ 720 ∧ b.2.1 ∣ modulus ∧ rep b.1 % b.2.1 = 0 ∧
      10 ^ b.1 % b.2.1 = 1 ∧ ∀ a ∈ b.2.2,
        count b.1 b.2.1 a b.1 ≤ 4 * b.1 ∧
        720 / b.1 * count b.1 b.2.1 a b.1 + count b.1 b.2.1 a a + 1 ≤ 4 * (720+a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private lemma checks : ∀ b ∈ rows, rowValid b := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  unfold rowValid
  exact ⟨⟨by decide, by decide, by decide +kernel, by decide +kernel, budget6_0⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, budget18_0⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, budget30_0⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, budget36_0⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, budget48_0⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, budget60_0⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget72_0 (budget72_8)⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget90_0 (joinBudgets budget90_6 (budget90_12))⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget144_0 (joinBudgets budget144_4 (joinBudgets budget144_8 (joinBudgets budget144_12 (joinBudgets budget144_16 (joinBudgets budget144_20 (budget144_24))))))⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget180_0 (budget180_3)⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget240_0 (joinBudgets budget240_2 (budget240_4))⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget360_0 (budget360_1)⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, joinBudgets budget720_0 (joinBudgets budget720_1 (joinBudgets budget720_2 (joinBudgets budget720_3 (joinBudgets budget720_4 (joinBudgets budget720_5 (budget720_6))))))⟩⟩

end Sieve265733

open Sieve265733

theorem OMA.solution : OMA.R_oeis_a265733_R1_H2_R1.H1 := by
  intro r hr hn h₁ h₂ h₃
  obtain ⟨b, hb, ha⟩ := coverage ⟨r, hr⟩ hn h₁ h₂ h₃
  obtain ⟨hdiv, hd, hz, hp, hc⟩ := checks b hb
  exact bound b.1 b.2.1 r hr hdiv hd hz hp (hc _ ha)
