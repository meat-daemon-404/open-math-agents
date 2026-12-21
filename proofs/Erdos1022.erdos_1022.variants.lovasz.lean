import FormalConjectures.ErdosProblems.«1022»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/789693bb3b5f25090af2ec2d240ceab841b8a4e0/proofs/Erdos1022.erdos_1022.variants.lovasz.lean
-- The induction and the triangle example are retained from the merged proof.
/- Lovász: c = 1 works via Seymour's linear-algebra argument and induction; c > 1 fails on the triangle. -/
open Finset

theorem L (F : Finset (Finset ℕ)) : (∀ X : Finset ℕ, X.Nonempty → #{A ∈ F | A ⊆ X} < #X) →
    ∃ f : ℕ → Fin 2, ∀ A ∈ F, ∃ a ∈ A, ∃ b ∈ A, f a ≠ f b := by
  induction' F using strongInduction with F ih
  intro hs
  rcases F.eq_empty_or_nonempty with rfl | ⟨B, hB⟩
  · exact ⟨0, by simp⟩
  set V := F.biUnion id
  have hV : ∀ A ∈ F, A ⊆ V := fun A => subset_biUnion_of_mem id
  have hc : #F < #V := by
    rcases V.eq_empty_or_nonempty with h | h
    · have := hs {0} (by simp)
      have := hV B hB
      simp_all
    · simpa [filter_true_of_mem hV] using hs V h
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (Matrix.of fun (A : F) (v : V) => if v.1 ∈ A.1 then (1 : ℝ) else 0).mulVecLin)
    (by simpa using hc))
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
  let y n := if h : n ∈ V then x ⟨n, h⟩ else 0
  have hy : ∀ A ∈ F, ∑ n ∈ A, y n = 0 := fun A hA => by
    have := congrFun hx ⟨A, hA⟩
    simp [Matrix.mulVec, dotProduct] at this
    rw [← inter_eq_right.2 (hV A hA), ← sum_ite_mem, ← sum_attach]
    simpa [y] using this
  obtain ⟨g, hg⟩ := ih {A ∈ F | ∀ n ∈ A, y n = 0} (by
    rw [filter_ssubset]
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.1 v.2
    exact ⟨A, hA, fun h => hv (by simpa [y] using h v hvA)⟩) fun X hX =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans_lt (hs X hX)
  refine ⟨fun n => if 0 < y n then 0 else if y n < 0 then 1 else g n, fun A hA => ?_⟩
  by_cases hz : ∀ n ∈ A, y n = 0
  · obtain ⟨a, ha, b, hb, h⟩ := hg A (mem_filter.2 ⟨hA, hz⟩)
    exact ⟨a, ha, b, hb, by simpa [hz a ha, hz b hb] using h⟩
  · push Not at hz
    obtain ⟨a, ha, p⟩ := exists_pos_of_sum_zero_of_exists_nonzero y (hy A hA) hz
    obtain ⟨b, hb, q⟩ := exists_pos_of_sum_zero_of_exists_nonzero (-y) (by simpa using hy A hA) (by simpa using hz)
    simp at q
    exact ⟨a, ha, b, hb, by simp [p, q, q.le]⟩

theorem OMA.solution : type_of% @Erdos1022.erdos_1022.variants.lovasz := by
  constructor
  · exact fun F _ hs => L F fun X hX => by simpa [hypergraphInduce] using hs X hX
  · intro c hc
    by_contra! hlt
    let T : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 2}}
    obtain ⟨f, hf⟩ := hc T (by unfold T; decide) fun X hX => by
      have hT : ∀ A ∈ T, A ⊆ {0, 1, 2} := by unfold T; decide
      have h := (by unfold T; decide : ∀ Y ∈ ({0, 1, 2} : Finset ℕ).powerset,
        #{A ∈ T | A ⊆ Y} ≤ #Y) (X ∩ {0, 1, 2}) (by simp)
      rw [filter_congr fun A hA => subset_inter_iff.trans (and_iff_left (hT A hA))] at h
      refine lt_of_le_of_lt ?_ (lt_mul_of_one_lt_left (mod_cast hX.card_pos : (0 : ℝ) < #X) hlt)
      norm_cast
      exact h.trans (card_le_card inter_subset_left)
    have := hf {0, 1}
    have := hf {0, 2}
    have := hf {1, 2}
    simp [T] at *
    omega
