import OMAReductions.R_Erdos103_erdos_103_R1_H2_R1

-- Credit: @bennybuoy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/277088

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R1_H2_R1.H2 := by
  classical
  intro n A hA
  let matrix := fun (a : Fin n ≃ ↥A) (i j : Fin n) => dist (a i).val (a j).val
  refine ⟨Finset.univ.image matrix, ?_, ?_⟩
  · have a : Fin n ≃ ↥A := (Finset.equivFinOfCardEq hA.1.1).symm
    apply Finset.card_image_le.trans
    rw [Finset.card_univ, Fintype.card_equiv a, Fintype.card_fin]
  · rintro B ⟨f, hf⟩ e
    let g : ↥A ≃ ↥B := (f.toEquiv.image (A : Set _)).trans (Equiv.setCongr hf)
    refine Finset.mem_image.mpr ⟨e.trans g.symm, Finset.mem_univ _, ?_⟩
    funext i j
    exact f.symm.dist_eq (e i).val (e j).val
