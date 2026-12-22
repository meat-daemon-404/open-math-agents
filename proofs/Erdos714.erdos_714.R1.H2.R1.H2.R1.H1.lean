import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1_H2_R1

open SimpleGraph Finset

namespace Incidence714

-- Count the indices of vertices in U when U lies in the image of f.
lemma countIndices {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (U : Finset (Fin n)) (hu : ∀ x ∈ U, ∃ i, x = f i) :
    (univ.filter fun i => f i ∈ U).card = U.card := by
  rw [← card_image_of_injective _ hf]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨i, rfl⟩ := hu x hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

end Incidence714

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1.H1 := by
  classical
  intro r m n hr hmn B hB
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m ⊕ Fin m) ≤ Fintype.card (Fin n) by simpa [two_mul] using hmn)
  let L : Fin m → Fin n := fun i => f (.inl i)
  let R : Fin m → Fin n := fun j => f (.inr j)
  have linj : Function.Injective L := f.injective.comp Sum.inl_injective
  have rinj : Function.Injective R := f.injective.comp Sum.inr_injective
  have sep (i j) : L i ≠ R j := fun h => by cases f.injective h
  let G := SimpleGraph.fromRel (fun x y : Fin n =>
    ∃ i j : Fin m, x = L i ∧ y = R j ∧ j ∈ B i)

  -- A single edge fixes the orientation of every other cross edge.
  have impossible (U V : Finset (Fin n)) (hu : U.card = r) (hv : V.card = r)
      (adj : ∀ x ∈ U, ∀ y ∈ V, G.Adj x y)
      (i j : Fin m) (hi : L i ∈ U) (hj : R j ∈ V) : False := by
    have left : ∀ x ∈ U, ∃ a, x = L a := by
      intro x hx
      rcases (adj x hx _ hj).2 with ⟨a, b, e, _, _⟩ | ⟨a, b, e, _, _⟩
      · exact ⟨a, e⟩
      · exact (sep a j e.symm).elim
    have right : ∀ y ∈ V, ∃ b, y = R b := by
      intro y hy
      rcases (adj _ hi y hy).2 with ⟨a, b, _, e, _⟩ | ⟨a, b, _, e, _⟩
      · exact ⟨b, e⟩
      · exact (sep i b e).elim
    obtain ⟨a, ha, b, hb, hn⟩ := hB _ _
      ((Incidence714.countIndices L linj U left).trans hu)
      ((Incidence714.countIndices R rinj V right).trans hv)
    rcases (adj _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2).2 with
      ⟨u, v, e, d, h⟩ | ⟨u, v, e, _, _⟩
    · exact hn (by rw [linj e, rinj d]; exact h)
    · exact sep u b e.symm
  have free : (completeBipartiteGraph (Fin r) (Fin r)).Free G := by
    intro h
    obtain ⟨U, V, hu, hv, adj⟩ := completeBipartiteGraph_isContained_iff.mp h
    rw [Fintype.card_fin] at hu hv
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < V.card by omega)
    rcases (adj hx hy).2 with ⟨i, j, rfl, rfl, _⟩ | ⟨i, j, rfl, rfl, _⟩
    · exact impossible U V hu hv (fun _ h₁ _ h₂ => adj h₁ h₂) i j hx hy
    · exact impossible V U hv hu (fun _ h₁ _ h₂ => (adj h₂ h₁).symm) i j hy hx

  -- The disjoint ranges prevent two distinct incidences from giving the same unordered edge.
  have bound := card_edgeFinset_le_extremalNumber free
  rw [Fintype.card_fin] at bound
  refine le_trans ?_ bound
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _i : Fin m, Fin m => s(L p.1, R p.2))
  · intro p hp
    exact mem_edgeFinset.mpr ⟨sep _ _, Or.inl ⟨p.1, p.2, rfl, rfl, (mem_sigma.mp hp).2⟩⟩
  · rintro ⟨i, j⟩ _ ⟨a, b⟩ _ he
    rcases Sym2.eq_iff.mp he with ⟨e, d⟩ | ⟨e, _⟩
    · have h₁ : i = a := linj e
      have h₂ : j = b := rinj d
      rw [h₁, h₂]
    · exact (sep i b e).elim
