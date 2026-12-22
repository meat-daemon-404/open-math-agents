import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1

namespace Padding626

open SimpleGraph Erdos626

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9bf8f472f9c6deff5071375bafd4b51a29df747c/reductions/Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1.H2.R1.lean#L17-L39 (via LTS Wiki)
lemma egirth_le_map_of_embedding {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) :
    G.egirth ≤ (G.map f).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro a p hp
  let i := SimpleGraph.Embedding.map f G
  let S := Set.range i
  have hs (x : W) (hx : x ∈ p.support) : x ∈ S := by
    obtain ⟨e, he, hx⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (fun hn => hp.ne_nil (SimpleGraph.Walk.eq_nil_iff_nil.mpr hn))).mp hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z, w, _, hz, _⟩ := (SimpleGraph.map_adj f G x y).mp (p.adj_of_mem_edges he)
    exact ⟨z, hz⟩
  let q := p.induce S hs
  have hmap : q.map (SimpleGraph.Embedding.induce S).toHom = p :=
    SimpleGraph.Walk.map_induce _ _
  have hq : q.IsCycle := SimpleGraph.Walk.IsCycle.of_map (hmap.symm ▸ hp)
  have hlen : q.length = p.length :=
    (q.length_map (SimpleGraph.Embedding.induce S).toHom).symm.trans
      (congrArg SimpleGraph.Walk.length hmap)
  calc
    G.egirth = ((G.map f).induce S).egirth := i.isoInduceRange.egirth_eq
    _ ≤ q.length := SimpleGraph.egirth_le_length hq
    _ = _ := by rw [hlen]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9bf8f472f9c6deff5071375bafd4b51a29df747c/reductions/Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1.H2.R1.lean#L41-L47 (via LTS Wiki)
lemma h_set_bdd (m n : ℕ) :
    BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
  refine ⟨n, ?_⟩
  rintro c ⟨G, _, hc⟩
  have hle := G.chromaticNumber_le_card
  rw [hc, Fintype.card_fin] at hle
  exact_mod_cast hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9bf8f472f9c6deff5071375bafd4b51a29df747c/reductions/Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1.H2.R1.lean#L49-L62 (via LTS Wiki)
lemma h_monotone_vertices (m : ℕ) : Monotone (h m) := by
  intro n N hN
  apply csSup_le'
  rintro c ⟨G, hg, hc⟩
  let f := Fin.castLEEmb hN
  let K := G.map f
  have hk : K.chromaticNumber ≠ ⊤ := lt_top_iff_ne_top.mp
    (lt_of_le_of_lt K.chromaticNumber_le_card (by simp))
  have hkcast := ENat.natCast_toNat_eq_self.mpr hk
  have hle := SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Embedding.map f G).toHom
  change G.chromaticNumber ≤ K.chromaticNumber at hle
  rw [hc, ← hkcast] at hle
  apply le_trans (ENat.natCast_le_natCast.mp hle)
  exact le_csSup (h_set_bdd m N) ⟨K, lt_of_lt_of_le hg (egirth_le_map_of_embedding G f), hkcast.symm⟩

end Padding626

open Padding626

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro m v n c hv G hg hc
  -- First use the witness at its own order. Monotonicity pads it to n vertices.
  have hfin : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (by simp)).ne
  have e := ENat.natCast_toNat_eq_self.mpr hfin
  rw [← e] at hc
  apply le_trans (ENat.natCast_le_natCast.mp hc)
  exact (le_csSup (h_set_bdd m v) ⟨G, hg, e.symm⟩).trans (h_monotone_vertices m hv)
