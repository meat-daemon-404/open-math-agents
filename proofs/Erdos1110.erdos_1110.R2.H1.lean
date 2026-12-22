import OMAReductions.R_Erdos1110_erdos_1110_R2

-- Step Erdos1110.erdos_1110.R2.H1: hypothesis H1 of reduction Erdos1110.erdos_1110.R2
-- Credit: @circular-reference-101

/-- A non-unit element of `Γ(p, q)` is at least `q`, and if it involves `p` it is at least `p`. -/
theorem erdos1110_gamma {p q x : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hx : x ∈ Erdos246.Gamma p q) :
    x = 1 ∨ p ≤ x ∨ ∃ l, 1 ≤ l ∧ x = q ^ l := by
  obtain ⟨k, l, rfl⟩ := hx
  rcases k with _ | k
  · rcases l with _ | l
    · left; simp
    · right; right; exact ⟨l + 1, by omega, by simp⟩
  · right; left
    have h1 : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
    have h2 : 1 ≤ q ^ l := Nat.one_le_pow _ _ (by omega)
    calc p ≤ p ^ (k + 1) := h1
      _ ≤ p ^ (k + 1) * q ^ l := Nat.le_mul_of_pos_right _ h2

theorem erdos1110_elem_le {s : Finset ℕ} {n x : ℕ} (hsum : s.sum id = n) (hx : x ∈ s) : x ≤ n := by
  rw [← hsum]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R2.H1 := by
  intro p q hqp hq hco hne
  let n := if q = 2 then 3 else 2
  have hn : 1 < n ∧ n < p ∧ n ≤ 3 := by
    unfold n
    split <;> omega
  refine ⟨n, ?_⟩
  rintro ⟨s, hs, hanti, hsum⟩
  -- A representation containing 1 can have no other summand.
  have h1 : 1 ∉ s := by
    intro h
    have he : s = {1} := by
      ext y
      rw [Finset.mem_singleton]
      exact ⟨fun hy => by_contra fun hne => hanti h hy (Ne.symm hne) (one_dvd y),
        fun he => he.symm ▸ h⟩
    rw [he, Finset.sum_singleton, id_eq] at hsum
    omega
  -- Only 2 can remain, and this is possible only for the witness 3.
  have hsub : s ⊆ {n - 1} := by
    intro y hy
    rw [Finset.mem_singleton]
    have hle := erdos1110_elem_le hsum hy
    rcases erdos1110_gamma hq hqp (hs hy) with rfl | h | ⟨l, hl, rfl⟩
    · exact (h1 hy).elim
    · omega
    have hqle : q ≤ q ^ l := Nat.le_self_pow (by omega) q
    have he : q = 2 := by unfold n at hle; split at hle <;> omega
    subst q
    rcases l with _ | _ | l
    · omega
    · rfl
    · have : 4 ≤ 2 ^ (l + 1 + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ l + 1 + 1 by omega)
      omega
  have := Finset.sum_le_sum_of_subset (f := id) hsub
  rw [hsum, Finset.sum_singleton, id_eq] at this
  omega
