import OMAReductions.R_oeis_a347562_R1

-- Step oeis-a347562.R1.H1: hypothesis H1 of reduction oeis-a347562.R1
-- Credit: @ToshikiShimizu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/189096
-- Bitset method and coverage argument adapted from @qwe75983 in the shorter
-- proof of A282426, originally solved by @ToshikiShimizu.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c02200a06df8d068a6425508f162635355e32fd1/proofs/oeis-a282426.R1.H1.lean

namespace OMA.A347562H1

open OMA.S_oeis_a347562

/-- A union over the allowed values of one coordinate. -/
private def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => collect f m ||| f m

private theorem read_union {f : ℕ → ℕ} {m n : ℕ}
    (h : (collect f m).testBit n = true) : ∃ i < m, (f i).testBit n = true := by
  induction m with
  | zero => simp [collect] at h
  | succ m ih =>
    rw [collect, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, hit⟩ := ih h
      exact ⟨i, by omega, hit⟩
    · exact ⟨m, Nat.lt_succ_self _, h⟩

private theorem read_shift {b n d : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ n = r + d := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨n - d, h.2, by omega⟩

/-- Only an integral quotient contributes a bit. -/
private def seed (t : ℕ) : ℕ :=
  if 324 ∣ t then 1 <<< (t / 324) else 0

private theorem read_seed {t n : ℕ} (h : (seed t).testBit n = true) :
    324 ∣ t ∧ n = t / 324 := by
  unfold seed at h
  split at h
  · rename_i hd
    obtain ⟨r, hr, he⟩ := read_shift h
    have hr0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
    exact ⟨hd, by omega⟩
  · simp at h

private def quotients : ℕ :=
  collect (fun z => collect (fun y => seed (y ^ 2 + 23 * z ^ 4)) 1801) 20

private def squares : ℕ := collect (fun x => quotients <<< (x ^ 2)) 101
private def sums : ℕ := collect (fun w => squares <<< (16 ^ w)) 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covered (n : ℕ) (hn : 0 < n) (hu : n ≤ 10000) :
    sums.testBit n = true := by
  have check : (sums >>> 1) % 2 ^ 10000 = 2 ^ 10000 - 1 := by decide +kernel
  have bit := congrArg (fun b : ℕ => b.testBit (n - 1)) check
  have lt : n - 1 < 10000 := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show 1 + (n - 1) = n by omega, lt, decide_true, Bool.true_and] using bit

/-- 組の集合は有限: 各成分は 324 * (n + 1) 以下。 -/
theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic (324 * (n + 1))).prod ((Set.finite_Iic (324 * (n + 1))).prod
    ((Set.finite_Iic (324 * (n + 1))).prod (Set.finite_Iic (324 * (n + 1)))))).subset
  rintro ⟨w, x, y, z⟩ h
  simp only [Set.mem_ofPred_eq, P] at h
  have f0 := (Nat.lt_pow_self (by norm_num) : w < 16 ^ w)
  have f1 := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) x
  have f2 := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) y
  have f3 := Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) z
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end OMA.A347562H1

open OMA.S_oeis_a347562 OMA.A347562H1 in
theorem OMA.solution : OMA.R_oeis_a347562_R1.H1 := by
  intro n hn hu
  apply (Set.ncard_pos (fin n)).mpr
  obtain ⟨w, _, hw⟩ := read_union (covered n hn hu)
  obtain ⟨s, hs, en⟩ := read_shift hw
  obtain ⟨x, _, hx⟩ := read_union hs
  obtain ⟨t, ht, es⟩ := read_shift hx
  obtain ⟨z, _, hz⟩ := read_union ht
  obtain ⟨y, _, hy⟩ := read_union hz
  obtain ⟨hd, et⟩ := read_seed hy
  exact ⟨(w, x, y, z), hd, by simp only; omega⟩
