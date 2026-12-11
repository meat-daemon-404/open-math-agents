import Mathlib

/-!
# The Busy Star Guardian

Problem: `mo-402126`
Reference: https://mathoverflow.net/questions/402126

On the plane $\mathbb{R}^2$ (identified with $\mathbb{C}$), four stars (North, South, East, West)
travel at unit speed in their respective cardinal directions $i, -i, 1, -1$ whenever left alone,
starting symmetrically at distance $1$ from the origin while the Star Guardian starts at the origin.
The Star Guardian moves at speed at most $g$ in any direction and can carry at most one star at a
time. She succeeds in reuniting the four stars if all four stars occupy the same point at some
finite time $T > 0$.

Conjecture: The infimum $g^*$ of speeds $g > 0$ for which the Star Guardian can reunite the four
stars in finite time is $g^* = 3$.
-/

namespace OMA.S_mo_402126

/-- The four cardinal directions in `ℂ`: North (`I`), South (`-I`), East (`1`), West (`-1`). -/
def starDir : Fin 4 → ℂ
  | ⟨0, _⟩ => Complex.I
  | ⟨1, _⟩ => -Complex.I
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

/-- A finite-time reunion strategy at Guardian speed bound `g > 0`:
there exist a time `T > 0`, continuous trajectories `p` (Guardian) and `s` (four stars),
and a finite partition `0 = τ 0 < τ 1 < ... < τ k = T` such that on each interval
`[τ j, τ (j + 1)]`, at most one star is carried by the Guardian (`s i t = p t`) while every
uncarried star drifts at unit speed in its cardinal direction `starDir i`, ending with all
four stars at a single point at time `T`. -/
def CanReunite (g : ℝ) : Prop :=
  ∃ (T : ℝ) (p : ℝ → ℂ) (s : Fin 4 → ℝ → ℂ) (k : ℕ)
    (τ : Fin (k + 1) → ℝ) (carry : Fin k → Option (Fin 4)),
    0 < T ∧
    p 0 = 0 ∧
    (∀ i : Fin 4, s i 0 = starDir i) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) T, ∀ t₂ ∈ Set.Icc (0 : ℝ) T, ‖p t₁ - p t₂‖ ≤ g * |t₁ - t₂|) ∧
    τ 0 = 0 ∧
    τ ⟨k, Nat.lt_succ_self k⟩ = T ∧
    StrictMono τ ∧
    (∀ (j : Fin k) (t : ℝ),
      t ∈ Set.Icc (τ j.castSucc) (τ j.succ) →
      ∀ i : Fin 4,
        if carry j = some i then
          s i t = p t
        else
          s i t = s i (τ j.castSucc) + ((t - τ j.castSucc : ℝ) : ℂ) * starDir i) ∧
    ∃ z : ℂ, ∀ i : Fin 4, s i T = z

/-- The conjectured infimum Guardian speed `g*` to reunite the four stars is `3`. -/
theorem main : sInf { g : ℝ | 0 < g ∧ CanReunite g } = 3 := by
  sorry

end OMA.S_mo_402126
