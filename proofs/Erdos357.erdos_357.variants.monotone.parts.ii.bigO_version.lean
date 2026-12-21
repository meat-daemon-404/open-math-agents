import FormalConjectures.ErdosProblems.«357»

/- Shorter proof of Erdős Problem 357 (monotone `bigO` version) with answer `n ↦ √n`.
Distinct-length contiguous sums of `n - ⌊√n⌋ + 1, ..., n` are separated by `⌊√n⌋² ≤ n`,
and equal-length distinct intervals are strictly ordered on their symmetric differences. -/

-- Credit: @Clavskob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c05a88ee11956afb3c265670c58d9a5cba466934/proofs/Erdos357.erdos_357.variants.monotone.parts.ii.bigO_version.lean
-- For equal lengths the smaller minimum of the differences determines the order.
noncomputable def OMA.answer : ℕ → ℝ := fun n ↦ √(n : ℝ)

open Finset Filter Asymptotics in
theorem OMA.solution : Erdos357.erdos_357.variants.monotone.parts.ii.bigO_version.answer = OMA.answer →
    type_of% @Erdos357.erdos_357.variants.monotone.parts.ii.bigO_version := by
  intro h; rw [h]
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : n.sqrt ≤ Erdos357.h n := by
    have q := Nat.sqrt_le_self n
    have Q : (n.sqrt : ℤ) * n.sqrt ≤ n := mod_cast Nat.sqrt_le n
    let a (i : Fin n.sqrt) : ℤ := n - n.sqrt + 1 + i
    have mono : StrictMono a := fun i j h => by
      dsimp [a]; have : i.1 < j.1 := h; omega
    refine le_csSup ⟨n, fun k ⟨b, hbR, _, hbS⟩ => ?_⟩ ⟨a, ?_, mono.monotone, ?_⟩
    · simpa using card_le_card_of_injOn b (s := univ) (t := Icc (1 : ℤ) n) (fun i _ => mem_Icc.2 (hbR ⟨i, rfl⟩))
        fun i _ j _ h => singleton_injective (hbS (by simpa using Set.ordConnected_singleton)
          (by simpa using Set.ordConnected_singleton) (by simp [h]))
    · rintro _ ⟨i, rfl⟩; simp only [a, Set.mem_Icc]; omega
    · intro J hJ K hK hsum
      have E (L : Finset (Fin n.sqrt)) :
          #L * ((n : ℤ) - n.sqrt + 1) ≤ ∑ i ∈ L, a i ∧ ∑ i ∈ L, a i ≤ #L * (n : ℤ) :=
        ⟨by simpa using card_nsmul_le_sum L a _ fun i _ => by dsimp [a]; omega,
         by simpa using sum_le_card_nsmul L a _ fun i _ => by dsimp [a]; omega⟩
      have L {A B : Finset (Fin n.sqrt)} (h : ∑ i ∈ A, a i = ∑ i ∈ B, a i) : #B ≤ #A := by
        by_contra! g
        have : #B ≤ n.sqrt := by simpa using card_le_univ B
        zify at *
        nlinarith [E A, E B]
      have c := le_antisymm (L hsum.symm) (L hsum)
      by_contra hne
      have N {A B : Finset (Fin n.sqrt)} (h : #A = #B) (g : A ≠ B) : (A \ B).Nonempty :=
        sdiff_nonempty.2 fun x => g (eq_of_subset_of_card_le x h.ge)
      have S {A B : Finset (Fin n.sqrt)} (hA : (A : Set (Fin n.sqrt)).OrdConnected)
          (hAB : (A \ B).Nonempty) (hBA : (B \ A).Nonempty) (hc : #A = #B)
          (hlt : (A \ B).min' hAB ≤ (B \ A).min' hBA) : ∑ i ∈ A, a i < ∑ i ∈ B, a i := by
        set b := (B \ A).min' hBA
        have h1 := sum_lt_sum_of_nonempty hAB (f := a) (g := fun _ => a b) fun x hx => by
          apply mono
          exact lt_of_not_ge fun hbx => (mem_sdiff.1 (min'_mem _ hBA)).2 <|
            hA.out (mem_sdiff.1 (min'_mem _ hAB)).1 (mem_sdiff.1 hx).1 ⟨hlt, hbx⟩
        have h2 := card_nsmul_le_sum _ a (a b) fun y hy => mono.monotone (min'_le _ _ hy)
        rw [← card_sdiff_comm hc] at h2
        simp at h1 h2
        linarith [sum_sdiff_sub_sum_sdiff (s₁ := A) (s₂ := B) (f := a)]
      have hJK := N c hne
      have hKJ := N c.symm (Ne.symm hne)
      rcases le_total ((J \ K).min' hJK) ((K \ J).min' hKJ) with h | h
      · exact (S hJ hJK hKJ c h).ne hsum
      · exact (S hK hKJ hJK c.symm h).ne' hsum
  have h1 : (1 : ℝ) ≤ n.sqrt := mod_cast Nat.sqrt_pos.2 hn
  have h2 : √(n : ℝ) < n.sqrt + 1 := (Real.sqrt_lt' (by positivity)).2 (mod_cast Nat.lt_succ_sqrt' n)
  rify at hle
  simp [OMA.answer, abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith
