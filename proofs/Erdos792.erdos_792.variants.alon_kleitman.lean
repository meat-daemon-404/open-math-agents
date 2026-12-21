import FormalConjectures.ErdosProblems.«792»

-- Problem: Erdős Problem 792 — alon kleitman
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/792.lean:123 (declaration Erdos792.erdos_792.variants.alon_kleitman)
-- Shortened from the previously merged proof: same mod-p averaging argument, tighter steps.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ac5081f66e8452bfb983feabc8f2c8a26a72d55/proofs/Erdos792.erdos_792.variants.alon_kleitman.lean
-- Count the filtered residues directly via their representatives.
open Finset

lemma OMA.vs (p k : ℕ) (hp : p = 3 * k + 2) [NeZero p] (u v : ZMod p)
    (hu : u.val ∈ Icc (k + 1) (2 * k + 1)) (hv : v.val ∈ Icc (k + 1) (2 * k + 1))
    (hw : (u + v).val ∈ Icc (k + 1) (2 * k + 1)) : False := by
  simp only [mem_Icc, ZMod.val_add] at *
  rcases Nat.lt_or_ge (u.val + v.val) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hw; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hw; omega

lemma OMA.cs (p k : ℕ) (hp : p = 3 * k + 2) [NeZero p] :
    #(univ.filter (fun y : ZMod p => y.val ∈ Icc (k + 1) (2 * k + 1))) = k + 1 := by
  calc
    _ = #(Icc (k+1) (2*k+1)) := by
      refine card_bij (fun x _ => x.val) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ e => ZMod.val_injective p e) ?_
      intro n hn
      have e := ZMod.val_cast_of_lt (by have := mem_Icc.mp hn; omega : n < p)
      exact ⟨n, mem_filter.mpr ⟨mem_univ _, by rwa [e]⟩, e⟩
    _ = _ := by rw [Nat.card_Icc]; omega

theorem OMA.solution : type_of% @Erdos792.erdos_792.variants.alon_kleitman := by
  intro A hpos hcard
  obtain ⟨p, hpM, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3) (a := 2)
    (IsUnit.of_mul_eq_one 2 rfl) (A.sup Int.toNat)
  have hp3' : p % 3 = 2 := by rw [← ZMod.val_natCast, hp3]; rfl
  have := Fact.mk hp
  obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
  let B := fun x : ZMod p => A.filter (fun a : ℤ => ((a : ZMod p) * x).val ∈ Icc (k + 1) (2 * k + 1))
  have hne : ∀ a ∈ A, (a : ZMod p) ≠ 0 := fun a ha h => by
    have := Int.le_of_dvd (hpos a ha) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    have := le_sup (f := Int.toNat) ha
    have := hpos a ha
    omega
  have hsum : ∑ x : ZMod p, #(B x) = #A * (k + 1) := by
    simp only [B, card_filter]
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have := Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) (hne a ha))
      (fun y => if y.val ∈ Icc (k + 1) (2 * k + 1) then 1 else 0)
    simp only [Equiv.mulLeft₀_apply] at this
    rw [one_mul, this, ← card_filter, OMA.cs p k hk]
  have hex : ∃ x, #A < 3 * #(B x) := by
    by_contra! hcon
    have h1 : ∑ x : ZMod p, 3 * #(B x) ≤ ∑ _x : ZMod p, #A := sum_le_sum fun x _ => hcon x
    rw [← mul_sum, hsum, sum_const, card_univ, ZMod.card, smul_eq_mul, hk] at h1
    nlinarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨B x, filter_subset _ _, ?_, by omega⟩
  rw [isSumFree_iff]
  intro u hu v hv huv
  simp only [B, coe_filter, Set.mem_ofPred_eq] at hu hv huv
  refine OMA.vs p k hk ((u : ZMod p) * x) ((v : ZMod p) * x) hu.2 hv.2 ?_
  have := huv.2; push_cast at this; rwa [add_mul] at this
