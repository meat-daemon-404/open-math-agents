import OMAReductions.R_Erdos677_erdos_677_R2_H2_R3_H2_R1

open Finset

namespace Window677

-- Two expressions for the normalizing factor at the top and bottom endpoints.
lemma top (t k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
    k * t.choose k = t * (t - 1).choose (k - 1) := by
  cases k with
  | zero => omega
  | succ k =>
    cases t with
    | zero => omega
    | succ t =>
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
      rfl

lemma bottom (k i : ℕ) (hk : 0 < k) :
    k * (k - 1).choose i = (k - i) * k.choose i := by
  cases k with
  | zero => omega
  | succ k =>
    rw [mul_comm, Nat.succ_sub_one, Nat.choose_mul_succ_eq, mul_comm]

-- If L is common to both shorter windows, k times the new normalizer
-- divides the difference of the two endpoint multiples, which is k*L.
lemma lower (k : ℕ) (hk : 0 < k) (t L : ℕ) (hkt : k ≤ t)
    (h : ∀ x : ℕ, t - k < x → x ≤ t → x ∣ L) : k * t.choose k ∣ L := by
  induction k, hk using Nat.le_induction generalizing t with
  | base => simpa using h t (by omega) le_rfl
  | succ k hk ih =>
    have l := ih (t - 1) (by omega) (fun x hx hx' => h x (by omega) (by omega))
    have r := ih t (by omega) (fun x hx hx' => h x (by omega) hx')
    let A := (k + 1) * t.choose (k + 1)
    have left : k * A ∣ t * L := by
      unfold A
      rw [top t (k + 1) (by omega) hkt, Nat.add_sub_cancel, mul_left_comm]
      exact Nat.mul_dvd_mul_left _ l
    have right : k * A ∣ (t - k) * L := by
      have eq : A = (t - k) * t.choose k := by
        unfold A
        rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
      rw [eq, mul_left_comm]
      exact Nat.mul_dvd_mul_left _ r
    have hd := Nat.dvd_sub left right
    rw [← Nat.sub_mul, Nat.sub_sub_self (by omega)] at hd
    exact (Nat.mul_dvd_mul_iff_left hk).mp hd

-- The coefficient in column i absorbs the member t-i of the window.
lemma absorb (t k i : ℕ) (hi : i < k) (hkt : k ≤ t) :
    t - i ∣ k * t.choose k * (k - 1).choose i := by
  calc
    t - i ∣ t.choose i * ((t - i) * (t - i - 1).choose (k - i - 1)) :=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    _ = t.choose i * ((k - i) * (t - i).choose (k - i)) := by
      rw [top (t - i) (k - i) (by omega) (by omega)]
    _ = (k - i) * (t.choose k * k.choose i) := by
      rw [Nat.choose_mul hi.le, mul_left_comm]
    _ = t.choose k * (k * (k - 1).choose i) := by
      rw [bottom k i (by omega)]
      ring
    _ = _ := by ring

end Window677

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R3_H2_R1.H1 := by
  intro t k hk hkt
  unfold lcmInterval
  rw [Nat.sub_add_cancel hkt]
  let L := (Ioc (t - k) t).lcm id
  let R := (range k).lcm (fun i => Nat.choose (k-1) i)
  have hl : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun x hx =>
    (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hx).1).ne')
  have bot : k * t.choose k ∣ L :=
    Window677.lower k hk t L hkt (fun x hx hx' => Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hx, hx'⟩))
  have up : L ∣ k * t.choose k * R := by
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hx
    have hi : t - x < k := by omega
    have hd := Window677.absorb t k (t - x) hi hkt
    rw [Nat.sub_sub_self h2] at hd
    exact hd.trans (Nat.mul_dvd_mul_left _ (Finset.dvd_lcm (mem_range.mpr hi)))
  obtain ⟨a, ha⟩ := bot
  have hp := Nat.mul_pos hk (Nat.choose_pos hkt)
  rw [ha] at hl up
  refine ⟨a, Nat.pos_of_ne_zero (right_ne_zero_of_mul hl.ne'),
    (Nat.mul_dvd_mul_iff_left hp).mp up, ?_⟩
  exact ha.trans (by ring)
