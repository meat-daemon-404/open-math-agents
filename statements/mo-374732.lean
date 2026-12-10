import Mathlib

namespace OMA.S_mo_374732

/-- Cantor–Schröder–Bernstein Theorem: if there exist injections `α → β` and `β → α`,
then there exists a bijection `α → β`. -/
theorem main :
    ∀ {α β : Type} {f : α → β} {g : β → α},
      Function.Injective f → Function.Injective g → ∃ h : α → β, Function.Bijective h := by
  sorry

end OMA.S_mo_374732
