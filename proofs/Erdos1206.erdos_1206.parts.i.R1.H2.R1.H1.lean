-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1
/-! Extend the dyadic cube-Sidon bound by ordering each pair in a collision. -/

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, hm⟩
  refine ⟨2 * K, by omega, fun N hN => ?_⟩
  let m := Nat.log 2 N
  have hlow : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hhigh : N ≤ 2 * 2 ^ m := by
    simpa [m, pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  obtain ⟨A, hA, hsym, hcard⟩ := hm m
  refine ⟨A, hA.trans (Finset.Icc_subset_Icc_right hlow), ?_, ?_⟩
  · have ordered : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ≤ b → c ≤ d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → a = c ∧ b = d := by
      intro a ha b hb c hc d hd hab hcd he
      have mono : StrictMono (fun x : ℕ => x ^ 3) :=
        fun _ _ h => Nat.pow_lt_pow_left h (by decide)
      wlog hac : a ≤ c generalizing a b c d
      · exact (this c hc d hd a ha b hb hcd hab he.symm (le_of_not_ge hac)).imp Eq.symm Eq.symm
      rcases hac.eq_or_lt with rfl | h
      · exact ⟨rfl, mono.injective (Nat.add_left_cancel he)⟩
      · have hpow : a ^ 3 < c ^ 3 := mono h
        have hdb : d ^ 3 < b ^ 3 := by omega
        exact (hsym a ha b hb c hc d hd h hcd (mono.lt_iff_lt.mp hdb) he).elim
    intro a ha b hb c hc d hd he
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · exact Or.inl (ordered a ha b hb c hc d hd hab hcd he)
    · exact Or.inr (ordered a ha b hb d hd c hc hab hdc (by omega))
    · exact Or.inr (ordered b hb a ha c hc d hd hba hcd (by omega)).symm
    · exact Or.inl (ordered b hb a ha d hd c hc hba hdc (by omega)).symm
  · simpa [Nat.mul_assoc] using hhigh.trans (Nat.mul_le_mul_left 2 hcard)
