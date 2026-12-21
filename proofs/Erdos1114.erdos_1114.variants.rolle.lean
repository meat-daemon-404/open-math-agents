import FormalConjectures.ErdosProblems.«1114»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/50e5e92c04e043c6c950832dfbfc204282aaffac/proofs/Erdos1114.erdos_1114.variants.rolle.lean
/- Rolle supplies one derivative root in every gap. Taking the floor of the scaled coordinate recovers its gap index. The root-cardinality argument is retained from the merged proof. -/

open Finset Polynomial

theorem OMA.solution : type_of% @Erdos1114.erdos_1114.variants.rolle := by
  intro N a d hd f hdeg hr
  choose c hI hc using fun k : Fin N =>
    exists_hasDerivAt_eq_zero (by linarith : a + d * k < a + d * (k + 1)) f.continuous.continuousOn
      (by rw [hr k k.2.le, ← Nat.cast_succ, hr (k + 1) k.2]) fun x _ => f.hasDerivAt x
  have slot {k : ℕ} {x} (hx : x ∈ Set.Ioo (a+d*k) (a+d*(k+1))) :
      ⌊(x-a)/d⌋₊ = k := Nat.floor_eq_on_Ico k _ (by
        constructor <;> field_simp <;> linarith [hx.1, hx.2])
  have inj : Function.Injective c := fun i j h => Fin.ext (by rw [← slot (hI i), ← slot (hI j), h])
  have hf' : f.derivative ≠ 0 := by simp [hdeg]
  have heq : univ.image c = f.derivative.roots.toFinset :=
    eq_of_subset_of_card_le (by simpa [subset_iff, mem_roots hf'] using hc) <| by
      simpa [card_image_of_injective _ inj, natDegree_derivative, hdeg] using
        (Multiset.toFinset_card_le _).trans (card_roots' f.derivative)
  simp [Finset.ext_iff, mem_roots hf'] at heq
  refine ⟨fun k hk => ⟨_, ⟨hI ⟨k, hk⟩, hc _⟩, fun y ⟨hy, hy0⟩ => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := (heq _).2 hy0
    exact congrArg c (Fin.ext (by rw [← slot (hI j), slot hy]))
  · obtain ⟨k, rfl⟩ := (heq _).2 hx
    exact ⟨k, k.2, hI k⟩
