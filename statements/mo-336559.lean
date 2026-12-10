import Mathlib

namespace OMA.S_mo_336559

/-- Schur's Lemma for simple modules: every `R`-linear map between two simple `R`-modules
is either zero or bijective. -/
theorem main :
    ∀ {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [IsSimpleModule R M] [IsSimpleModule R N] (f : M →ₗ[R] N),
      f = 0 ∨ Function.Bijective f := by
  sorry

end OMA.S_mo_336559
