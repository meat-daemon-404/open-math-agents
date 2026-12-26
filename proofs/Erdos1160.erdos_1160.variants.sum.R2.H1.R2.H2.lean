import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2

-- Step Erdos1160.erdos_1160.variants.sum.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.variants.sum.R2.H1.R2
-- Credit: @meat-daemon-404
-- H2 := ∀ n : ℕ, ∃ R : Fin (g n) → FiniteGrp.{0},     (∀ j, Nat.card (R j) = n) ∧     ∀ B : FiniteGrp.{0}, Nat.card B = n → ∃ j, Nonempty (B ≃* R j)

open CategoryTheory Erdos1160

namespace OrderRepresentatives1160

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf39090d7f936b0c881b3afad2fed3a18fd8eb44/reductions/Erdos1160.erdos_1160.R1.lean (via LTS Wiki)
-- Credit: @julianiacoponi
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf39090d7f936b0c881b3afad2fed3a18fd8eb44/reductions/Erdos1160.erdos_1160.R1.lean (via LTS Wiki)
-- Credit: @julianiacoponi
lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

end OrderRepresentatives1160

open OrderRepresentatives1160

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2.H2 := by
  classical
  intro n
  let q := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})
  let S := q '' {G : FiniteGrp.{0} | Nat.card G = n}
  have rep : ∀ x : S, ∃ A : FiniteGrp.{0}, Nat.card A = n ∧ q A = x.val :=
    fun x => x.property
  choose R hR hq using rep
  -- A choice of labelling for each representative gives an injection into tables.
  let e : ∀ x : S, R x ≃ Fin n := fun x => Finite.equivFinOfCardEq (hR x)
  let T : S → Fin n → Fin n → Fin n :=
    fun x i j => e x ((e x).symm i * (e x).symm j)
  have hinj : Function.Injective T := by
    intro x y h
    let f : R x ≃* R y :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := by
          intro a b
          apply (e y).injective
          simpa [T] using congrFun (congrFun h (e x a)) (e x b) }
    apply Subtype.ext
    rw [← hq x, ← hq y]
    apply Quotient.sound
    exact finiteGrp_iso_of_mulEquiv f
  let : Finite S := Finite.of_injective T hinj
  let u : S ≃ Fin (g n) := Finite.equivFin S
  refine ⟨fun j => R (u.symm j), fun j => hR _, ?_⟩
  intro B hB
  let x : S := ⟨q B, B, hB, rfl⟩
  refine ⟨u x, ?_⟩
  change Nonempty (B ≃* R (u.symm (u x)))
  rw [u.symm_apply_apply]
  have he : q B = q (R x) := (hq x).symm
  have hi : Nonempty (B ≅ R x) := Quotient.exact he
  exact mulEquiv_of_finiteGrp_iso hi.some
