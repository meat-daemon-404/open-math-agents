import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1

namespace FiniteObstruction644

-- The compactness lemma below is due to @MBimrose.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9bf8f472f9c6deff5071375bafd4b51a29df747c/reductions/Erdos644.erdos_644.parts.i.R2.lean#L176-L223 (via LTS Wiki)
lemma compact (V : Type) : ∀ (b : ℕ) (F : Set (Finset V)),
    (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F →
      ∃ T : Finset V, T.card ≤ b ∧ ∀ e ∈ E, ∃ x ∈ T, x ∈ e) →
    ∃ T : Finset V, T.card ≤ b ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e := by
  classical
  intro b
  induction b with
  | zero =>
    intro F h
    refine ⟨∅, by simp, ?_⟩
    intro e he
    obtain ⟨T, hT, hhit⟩ := h {e} (by simpa using he)
    obtain ⟨x, hx, hxe⟩ := hhit e (by simp)
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hT0] at hx
  | succ b ih =>
    intro F h
    by_cases hF : ∃ e, e ∈ F
    swap
    · exact ⟨∅, by simp, fun e he => (hF ⟨e, he⟩).elim⟩
    obtain ⟨e, he⟩ := hF
    by_cases hx : ∃ x ∈ e, ∀ E : Finset (Finset V),
        (E : Set (Finset V)) ⊆ {g | g ∈ F ∧ x ∉ g} →
        ∃ T : Finset V, T.card ≤ b ∧ ∀ g ∈ E, ∃ y ∈ T, y ∈ g
    · obtain ⟨x, hxe, hx⟩ := hx
      obtain ⟨T, hT, hhit⟩ := ih _ hx
      refine ⟨insert x T, (Finset.card_insert_le x T).trans (by omega), ?_⟩
      intro g hg
      by_cases hxg : x ∈ g
      · exact ⟨x, Finset.mem_insert_self x T, hxg⟩
      · obtain ⟨y, hy, hyg⟩ := hhit g ⟨hg, hxg⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, hyg⟩
    · push Not at hx
      choose! Ex hEx1 hEx2 using hx
      obtain ⟨T, hT, hhit⟩ := h (insert e (e.biUnion Ex)) (by
        intro g hg
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion] at hg
        rcases hg with rfl | ⟨x, hxe, hgx⟩
        · exact he
        · exact (hEx1 x hxe (Finset.mem_coe.mpr hgx)).1)
      obtain ⟨x, hxT, hxe⟩ := hhit e (Finset.mem_insert_self _ _)
      obtain ⟨g, hg, hmiss⟩ := hEx2 x hxe (T.erase x) (by
        rw [Finset.card_erase_of_mem hxT]; omega)
      obtain ⟨y, hyT, hyg⟩ := hhit g
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hxe, hg⟩))
      have hxg : x ∉ g := (hEx1 x hxe (Finset.mem_coe.mpr hg)).2
      have hyx : y ≠ x := fun hh => hxg (hh ▸ hyg)
      exact (hmiss y (Finset.mem_erase.mpr ⟨hyx, hyT⟩) hyg).elim

end FiniteObstruction644

open Finset

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V F t hF
  -- By compactness, a finite subfamily already has no transversal of size at most t.
  obtain ⟨A, hAF, hA⟩ : ∃ A : Finset (Finset V), (A : Set _) ⊆ F ∧
      ¬ (A : Set (Finset V)).HasFiniteTransversal t := by
    by_contra h
    apply hF
    apply FiniteObstruction644.compact V t F
    intro E hE
    by_contra he
    exact h ⟨E, hE, he⟩
  -- Minimize among the failing members of the finite powerset.
  let bad := A.powerset.filter fun E : Finset (Finset V) => ¬ (E : Set (Finset V)).HasFiniteTransversal t
  have hbad : A ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hA⟩
  obtain ⟨E, hE, hmin⟩ := bad.exists_min_image card ⟨A, hbad⟩
  obtain ⟨hs, hn⟩ := mem_filter.mp hE
  have hEA := mem_powerset.mp hs
  refine ⟨E, fun _ he => hAF (hEA he), hn, ?_⟩
  intro D hD
  by_contra h
  have hm : D ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (hD.1.trans hEA), h⟩
  exact (card_lt_card hD).not_ge (hmin D hm)
