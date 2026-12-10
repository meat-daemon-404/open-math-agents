import Mathlib

namespace OMA.S_mo_445361

/-- Stone–Weierstrass Theorem: any subalgebra of `C(X, ℝ)` on a compact space `X` that
separates points is dense in `C(X, ℝ)`. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] (A : Subalgebra ℝ C(X, ℝ)),
      A.SeparatesPoints → A.topologicalClosure = ⊤ := by
  sorry

end OMA.S_mo_445361
