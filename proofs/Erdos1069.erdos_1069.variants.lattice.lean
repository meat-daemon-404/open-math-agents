import FormalConjectures.ErdosProblems.«1069»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b6fb0b28edfefc2ee2b6315f2a2a1498effc9eb/proofs/Erdos1069.erdos_1069.variants.lattice.lean
/- Rows and columns are the level sets of the two coordinate projections on the grid. -/

open EuclideanGeometry

private def coords (u : Fin 2 → ℝ) : ℝ² := WithLp.toLp 2 u

private noncomputable abbrev project (i : Fin 2) : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i

private noncomputable def axis (i : Fin 2) (r : ℝ) : AffineSubspace ℝ ℝ² :=
  AffineSubspace.mk' (coords fun _ => r) (project i).ker

private lemma mem_axis (i : Fin 2) (r : ℝ) (p : ℝ²) : p ∈ axis i r ↔ p i = r := by
  simp [axis, coords, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]

theorem OMA.solution : type_of% @Erdos1069.erdos_1069.variants.lattice := by
  classical
  intro m hm
  let point (u : Fin 2 → Fin m) := coords fun i => (u i).val
  have hinj : Function.Injective point := fun u v huv => funext fun i =>
    Fin.ext (Nat.cast_injective (congrArg (fun p : ℝ² => p i) huv))
  let grid := Finset.univ.map ⟨point, hinj⟩
  refine ⟨grid, by simp [grid], ?_⟩
  let line (u : Fin 2 × Fin m) := axis u.1 u.2.val
  have linj : Function.Injective line := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have test (y : ℝ) : (if j = i then (u.val : ℝ) else y) = (v.val : ℝ) := by
      let p := coords fun t => if t = i then u.val else y
      exact (mem_axis j _ p).mp ((show axis i _ = axis j _ from h) ▸ (mem_axis i _ p).mpr (by simp [p, coords]))
    refine Prod.ext ?_ (Fin.ext (Nat.cast_injective (R := ℝ) (by simpa using test u.val)))
    by_contra hij
    simpa [Ne.symm hij] using test (v.val + 1)
  have subset : Set.range line ⊆ Erdos1069.richLines grid m := by
    rintro _ ⟨⟨i, u⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have nz : project i ≠ 0 := fun e =>
        (one_ne_zero : (1 : ℝ) ≠ 0) (DFunLike.congr_fun e (coords fun _ => 1))
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero nz
      rw [finrank_euclideanSpace_fin] at h
      unfold IsLine line axis
      rw [AffineSubspace.direction_mk']
      exact Nat.succ.inj h
    let row (v : Fin m) (j : Fin 2) := if j = i then u else v
    have rinj : Function.Injective row := fun v w h => by
      obtain ⟨j, hj⟩ := exists_ne i
      simpa [row, hj] using congrFun h j
    have included : Set.range (point ∘ row) ⊆ (grid : Set ℝ²) ∩ (line (i, u) : Set ℝ²) := by
      rintro _ ⟨v, rfl⟩
      simp [grid, line, mem_axis, point, row, coords]
    simpa [Set.ncard_range_of_injective (hinj.comp rinj), Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard included ((Finset.finite_toSet grid).inter_of_left _)
  simpa [Set.ncard_range_of_injective linj, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard subset (Erdos1069.richLines_finite grid hm)
