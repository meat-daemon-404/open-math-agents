import OMAReductions.R_Erdos644_erdos_644_parts_i_R3

-- Step Erdos644.erdos_644.parts.i.R3.H2: hypothesis H2 of reduction Erdos644.erdos_644.parts.i.R3
-- Credit: @meat-daemon-404
-- H2 := ∀ ε : ℝ, 0 < ε →     ∀ᶠ k : ℕ in atTop,       (3 / 4 - ε) * k ≤ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)

-- Credit: @MBimrose (finite lower bound in R2, adapted here)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/Erdos644.erdos_644.parts.i.R2.lean#L61-L170 (via LTS Wiki)
-- The complete uniform hypergraph construction is classical (Erdős, Fon-Der-Flaass,
-- Kostochka and Tuza, 1992). Only the lower half of the asymptotic is used here.

namespace OMA.SevenTransversalR3

open Filter Finset

/-- The infimum is attained: some good bound is at most the `toNat` value. -/
lemma exists_good_le (k : ℕ) :
    ∃ b, (∀ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ 7 →
        (E : Set (Finset V)).HasFiniteTransversal 2) → F.HasFiniteTransversal b) ∧
      b ≤ (Hypergraph.subfamilyTransversalBound k 7 2).toNat := by
  have hfin : Hypergraph.subfamilyTransversalBound k 7 2 ≠ ⊤ :=
    (Erdos644.transversalBound_lt_top k 7 (by norm_num)).ne
  have hlt : Hypergraph.subfamilyTransversalBound k 7 2 <
      (((Hypergraph.subfamilyTransversalBound k 7 2).toNat + 1 : ℕ) : ℕ∞) := by
    have hc : (((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℕ) : ℕ∞) =
        Hypergraph.subfamilyTransversalBound k 7 2 := ENat.natCast_toNat hfin
    rw [Nat.cast_add, hc]
    exact ENat.lt_add_one_iff hfin |>.mpr le_rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (Hypergraph.subfamilyTransversalBound k 7 2).toNat = N := ⟨_, rfl⟩
  rw [hN] at hlt ⊢
  unfold Hypergraph.subfamilyTransversalBound at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨b, hb⟩ := hlt
  rw [iInf_lt_iff] at hb
  obtain ⟨hgood, hlt'⟩ := hb
  exact ⟨b, hgood, by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt')⟩

-- ### The lower half: complete uniform families

/-- Incidence double counting: summing over vertices the number of edges missing the vertex. -/
lemma sum_card_filter_not_mem {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) :
    ∑ x : V, (E.filter (fun e => x ∉ e)).card = ∑ e ∈ E, (univ \ e).card := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← card_filter]
  congr 1
  ext x
  simp

/-- If `k < n` and `4 n < 7 k`, at most 7 `k`-subsets of an `n`-set are hit by at most 2 points. -/
lemma part_a (n k : ℕ) (hkn : k + 1 ≤ n) (hn : 4 * n < 7 * k) (E : Finset (Finset (Fin n)))
    (hE : E ⊆ powersetCard k (univ : Finset (Fin n))) (hE7 : E.card ≤ 7) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e := by
  classical
  by_contra h
  push Not at h
  have hcompl : ∀ e ∈ E, (univ \ e).card = n - k := by
    intro e he
    have := (mem_powersetCard.mp (hE he)).2
    rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, this]
  have hd : ∀ x : Fin n, 3 ≤ (E.filter (fun e => x ∉ e)).card := by
    intro x
    by_contra hlt
    push Not at hlt
    -- The pair may consist of one repeated point, so cover the whole ground set.
    have hsub : (univ : Finset (Fin n)) ⊆
        (E.filter (fun e => x ∉ e)).biUnion (fun e => univ \ e) := by
      intro y _
      obtain ⟨e, he, hS⟩ := h {x, y} card_le_two
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hS x (by simp)⟩,
        mem_sdiff.mpr ⟨mem_univ y, hS y (by simp)⟩⟩
    have hc := (card_le_card hsub).trans card_biUnion_le
    have hsum : ∑ e ∈ E.filter (fun e => x ∉ e), (univ \ e).card =
        ∑ _e ∈ E.filter (fun e => x ∉ e), (n - k) :=
      sum_congr rfl fun e he => hcompl e (mem_filter.mp he).1
    rw [card_univ, Fintype.card_fin, hsum, sum_const, smul_eq_mul] at hc
    have h4 : (E.filter (fun e => x ∉ e)).card * (n - k) ≤ 2 * (n - k) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum := sum_card_filter_not_mem E
  have hlow : ∑ _x : Fin n, 3 ≤
      ∑ x : Fin n, (E.filter (fun e => x ∉ e)).card := sum_le_sum fun x _ => hd x
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum,
    sum_congr rfl hcompl, sum_const, smul_eq_mul] at hlow
  have h5 : E.card * (n - k) ≤ 7 * (n - k) := Nat.mul_le_mul_right _ hE7
  omega

/-- Every transversal of the complete `k`-uniform family on `n` points has more than `n - k`
points. -/
lemma part_b (n k : ℕ) (T : Finset (Fin n))
    (hT : ∀ e ∈ powersetCard k (univ : Finset (Fin n)), ∃ x ∈ T, x ∈ e) :
    n < T.card + k := by
  classical
  by_contra hlt
  push Not at hlt
  have hc : k ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, he, hecard⟩ := exists_subset_card_eq hc
  obtain ⟨x, hxT, hxe⟩ := hT e (mem_powersetCard.mpr ⟨subset_univ e, hecard⟩)
  have := he hxe
  simp [hxT] at this

/-- The lower half of the problem, for every `k ≥ 2`: `3 k ≤ 4 f(k,7)`. -/
lemma lower_bound (k : ℕ) (hk : 2 ≤ k) :
    3 * k ≤ 4 * (Hypergraph.subfamilyTransversalBound k 7 2).toNat := by
  classical
  obtain ⟨b, hgood, hb⟩ := exists_good_le k
  obtain ⟨T, hTc, hhit⟩ := hgood (Fin ((7 * k - 1) / 4))
    (↑(powersetCard k (univ : Finset (Fin ((7 * k - 1) / 4)))))
    (fun e he => (mem_powersetCard.mp (mem_coe.mp he)).2)
    (fun E hE hE7 => part_a ((7 * k - 1) / 4) k (by omega) (by omega) E
      (fun e he => mem_coe.mp (hE (mem_coe.mpr he))) hE7)
  have := part_b ((7 * k - 1) / 4) k T (fun e he => hhit e (mem_coe.mpr he))
  omega

end OMA.SevenTransversalR3

open Filter in
theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_i_R3.H2 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have h : 3 * (k : ℝ) ≤ 4 * ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) := by
    exact_mod_cast OMA.SevenTransversalR3.lower_bound k hk
  linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) k)]
