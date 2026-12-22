import OMAReductions.R_Erdos477_erdos_477_variants_X_pow_three_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos477_erdos_477_variants_X_pow_three_R1.H1 := by
  intro h A
  by_contra hall
  push_neg at hall
  have rep : ∀ z : ℤ, ∃ a ∈ A, ∃ k : ℤ, z = a + k ^ 3 := by
    intro z
    obtain ⟨⟨a, c⟩, ⟨⟨ha, k, hk⟩, hz⟩, -⟩ := hall z
    have hk' : k ^ 3 = c := by simpa using hk
    exact ⟨a, ha, k, by rw [hk']; exact hz⟩
  have uniq : ∀ a ∈ A, ∀ b ∈ A, ∀ x y : ℤ, a + x ^ 3 = b + y ^ 3 → a = b := by
    intro a ha b hb x y hxy
    obtain ⟨p, -, hp⟩ := hall (a + x ^ 3)
    have e1 := hp (a, x ^ 3) ⟨⟨ha, x, by simp⟩, rfl⟩
    have e2 := hp (b, y ^ 3) ⟨⟨hb, y, by simp⟩, hxy⟩
    exact congrArg Prod.fst (e1.trans e2.symm)
  obtain ⟨a, ha, k, hk⟩ := rep 0
  obtain ⟨b, hb, m, hm⟩ := rep (a + 2)
  have hab : a ≠ b := by
    intro hab
    subst hab
    have hm3 : m ^ 3 = 2 := by linarith
    have hmod : (m : ZMod 9) ^ 3 = 2 := by
      simpa using congrArg (fun z : ℤ => (z : ZMod 9)) hm3
    exact (by decide : ∀ x : ZMod 9, x ^ 3 ≠ 2) _ hmod
  obtain ⟨a0, a1, h0, h1, hlt⟩ : ∃ a0 a1 : ℤ, a0 ∈ A ∧ a1 ∈ A ∧ a0 < a1 := by
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact ⟨a, b, ha, hb, hl⟩
    · exact ⟨b, a, hb, ha, hl⟩
  apply h
  refine ⟨{t | t + a0 ∈ A}, ?_, ⟨a1 - a0, ?_, ?_⟩, ?_, ?_⟩
  · show 0 + a0 ∈ A
    rw [zero_add]; exact h0
  · show a1 - a0 + a0 ∈ A
    rw [sub_add_cancel]; exact h1
  · linarith
  · intro z
    obtain ⟨c, hc, k, hk⟩ := rep (z + a0)
    refine ⟨k, ?_⟩
    show z - k ^ 3 + a0 ∈ A
    rwa [show z - k ^ 3 + a0 = c by linarith]
  · intro s hs t ht hst x y hxy
    apply hst
    have := uniq (s + a0) hs (t + a0) ht y x (by linarith)
    linarith
