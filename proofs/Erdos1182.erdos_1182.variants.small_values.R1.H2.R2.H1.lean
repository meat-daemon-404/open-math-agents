import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R2
-- Credit: @meat-daemon-404
-- H1 := ∀ n q : ℕ, (n,q) ∈ [(3, 2), (4, 5)] →     ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = q+1 →     ∃ C : SimpleGraph (Fin (2*n-1)), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧       ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

open SimpleGraph

-- A copy of a complete graph supplies all the pairwise adjacencies,
-- so the small checks quantify only over tuples of vertices.
private lemma noThree {m : ℕ} (C : SimpleGraph (Fin m))
    (test : ∀ a b c, C.Adj a b → C.Adj b c → ¬ C.Adj a c) :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ C) := by
  rintro ⟨f⟩
  apply test (f 0) (f 1) (f 2)
  · exact f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  · exact f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  · exact f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)

private lemma seven :
    ¬ ((⊤ : SimpleGraph (Fin 4)) ⊑ (cycleGraph 7)ᶜ) := by
  let C := (cycleGraph 7)ᶜ
  have test : ∀ a b c d, C.Adj a b → C.Adj a c → C.Adj a d →
      C.Adj b c → C.Adj b d → ¬ C.Adj c d := by
    unfold C
    decide +kernel
  rintro ⟨f⟩
  have h (i j : Fin 4) (hij : i ≠ j) : C.Adj (f i) (f j) :=
    f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 4)).Adj i j from hij)
  exact test (f 0) (f 1) (f 2) (f 3) (h 0 1 (by decide)) (h 0 2 (by decide))
    (h 0 3 (by decide)) (h 1 2 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))

-- At both orders the edge count forces G to be complete. Extending the
-- odd cycle to a maximal triangle-free graph can only shrink its complement.
private lemma extendCycle {n : ℕ} (G : SimpleGraph (Fin n))
    (e : G.edgeSet.ncard = n.choose 2)
    (C : SimpleGraph (Fin (2*n-1)))
    (ht : ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ C))
    (hi : ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ)) :
    ∃ D : SimpleGraph (Fin (2*n-1)), Maximal (fun X => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ X)) D ∧
      ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Dᶜ) ∧ ¬ (G ⊑ Dᶜ) := by
  classical
  have full : G = ⊤ := by
    have htop : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
      rw [Set.ncard_eq_toFinset_card']
      change (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) (htop.trans e.symm).le)
  obtain ⟨D, hCD, hD⟩ := Finite.exists_le_maximal (a := C)
    (p := fun X => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ X)) ht
  have h : ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Dᶜ) :=
    fun hcopy => hi (hcopy.mono_right (compl_le_compl hCD))
  rw [full]
  exact ⟨D, hD, h, h⟩

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2.H1 := by
  intro n q hp G _ he
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact extendCycle G (he.trans (by decide)) (cycleGraph 5)
      (noThree (cycleGraph 5) (by decide +kernel))
      (noThree (cycleGraph 5)ᶜ (by decide +kernel))
  · exact extendCycle G (he.trans (by decide)) (cycleGraph 7)
      (noThree (cycleGraph 7) (by decide +kernel)) seven
