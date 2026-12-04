import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.NP_ne_coNP.R1 of NP != coNP
-- Credit: @meat-daemon-404
-- Cook-Reckhow (1979) proof complexity reduction: NP != coNP follows from SAT in NP and super-polynomial proof length lower bounds for UNSAT.

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1

open ComplexityTheory

/-- A propositional literal: `(var, polarity)` where `true` is positive and `false` is negated. -/
abbrev Literal := ℕ × Bool

/-- A disjunctive clause of literals. -/
abbrev Clause := List Literal

/-- A conjunctive normal form (CNF) formula as a list of clauses. -/
abbrev CNF := List Clause

/-- Decode a natural number from a bitstring in little-endian binary. -/
def decodeNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNat bs

/-- Split a bitstring on occurrences of `[false, false]` delimiters, decoding escaped pairs
`[true, b]` as a single bit `b`. -/
def splitEscaped : List Bool → List Bool → List (List Bool)
  | [], acc => if acc.isEmpty then [] else [acc.reverse]
  | [b], acc => [(b :: acc).reverse]
  | false :: false :: rest, acc => acc.reverse :: splitEscaped rest []
  | true :: b :: rest, acc => splitEscaped rest (b :: acc)
  | false :: true :: rest, acc => splitEscaped rest (true :: acc)

/-- Decode a single literal from a bitstring: head bit is polarity, tail is variable index. -/
def decodeLiteral : List Bool → Literal
  | [] => (0, true)
  | pol :: rest => (decodeNat rest, pol)

/-- Decode a CNF formula from a bitstring using two-level escaped delimiters. -/
def decodeCNF (bits : List Bool) : CNF :=
  (splitEscaped bits []).map fun clauseBits =>
    (splitEscaped clauseBits []).map decodeLiteral

/-- Maximum variable index occurring in a CNF formula (or `0` if empty). -/
def maxVar (φ : CNF) : ℕ :=
  φ.foldl (fun acc c => c.foldl (fun m lit => max m lit.1) acc) 0

/-- Evaluate a clause under a Boolean assignment. -/
def evalClause (a : ℕ → Bool) (c : Clause) : Bool :=
  c.any fun lit => a lit.1 == lit.2

/-- Evaluate a CNF formula under a Boolean assignment. -/
def evalCNF (a : ℕ → Bool) (φ : CNF) : Bool :=
  φ.all (evalClause a)

/-- Decidable satisfiability of a CNF formula by checking assignments on `Fin (maxVar φ + 1)`. -/
def isSatCNF (φ : CNF) : Bool :=
  decide (∃ a : Fin (maxVar φ + 1) → Bool,
    evalCNF (fun i => if h : i < maxVar φ + 1 then a ⟨i, h⟩ else false) φ = true)

/-- The canonical CNF satisfiability decision problem `SAT`. -/
def SAT : DecisionProblem := fun x => isSatCNF (decodeCNF x)

/-- The canonical CNF unsatisfiability decision problem `UNSAT = SATᶜ`. -/
def UNSAT : DecisionProblem := SATᶜ

/-- A polynomially bounded Cook-Reckhow proof system `(p, V)` for a decision problem `L`:
a polynomial-time verifier `V` that is sound on `p(|x|)`-bounded proofs and complete for `L`. -/
def IsPolyBoundedProofSystem (L : DecisionProblem) (p : Polynomial ℕ)
    (V : (List Bool × List Bool) → Bool) : Prop :=
  IsPolyTime V ∧
  (∀ x π, π.length ≤ p.eval x.length → V (x, π) = true → L x = true) ∧
  (∀ x, L x = true → ∃ π : List Bool, π.length ≤ p.eval x.length ∧ V (x, π) = true)

private lemma evalClause_congr {a b : ℕ → Bool} {c : Clause}
    (h : ∀ lit ∈ c, a lit.1 = b lit.1) :
    evalClause a c = evalClause b c := by
  unfold evalClause
  induction c with
  | nil => rfl
  | cons lit cs ih =>
    simp only [List.any_cons]
    have h1 : a lit.1 = b lit.1 := h lit (List.mem_cons_self ..)
    have h2 : cs.any (fun l => a l.1 == l.2) = cs.any (fun l => b l.1 == l.2) :=
      ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    rw [h1, h2]

private lemma foldl_max_ge (c : Clause) (m : ℕ) :
    m ≤ c.foldl (fun acc lit => max acc lit.1) m := by
  induction c generalizing m with
  | nil => exact le_rfl
  | cons lit cs ih =>
    exact le_trans (le_max_left m lit.1) (ih (max m lit.1))

private lemma foldl_max_mem {c : Clause} {m : ℕ} {lit : Literal} (hl : lit ∈ c) :
    lit.1 ≤ c.foldl (fun acc l => max acc l.1) m := by
  induction c generalizing m with
  | nil => cases hl
  | cons l cs ih =>
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact le_trans (le_max_right m lit.1) (foldl_max_ge cs (max m lit.1))
    · exact ih hmem

private lemma maxVar_ge_mem {φ : CNF} {c : Clause} {lit : Literal}
    (hc : c ∈ φ) (hl : lit ∈ c) : lit.1 ≤ maxVar φ := by
  have hgen : ∀ (ψ : CNF) (acc : ℕ),
      (∀ d ∈ ψ, ∀ l ∈ d, l.1 ≤ ψ.foldl (fun a d => d.foldl (fun m x => max m x.1) a) acc) ∧
      acc ≤ ψ.foldl (fun a d => d.foldl (fun m x => max m x.1) a) acc := by
    intro ψ
    induction ψ with
    | nil =>
      intro acc
      exact ⟨fun _ h => False.elim (List.not_mem_nil h), le_rfl⟩
    | cons d ds ih =>
      intro acc
      set acc' := d.foldl (fun m x => max m x.1) acc
      have ⟨hds, hge⟩ := ih acc'
      refine ⟨fun e he l hl => ?_, le_trans (foldl_max_ge d acc) hge⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact le_trans (foldl_max_mem hl) hge
      · exact hds e hmem l hl
  exact (hgen φ 0).1 c hc lit hl

lemma isSatCNF_eq_true_iff (φ : CNF) :
    isSatCNF φ = true ↔ ∃ a : ℕ → Bool, evalCNF a φ = true := by
  unfold isSatCNF
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i => if h : i < maxVar φ + 1 then a ⟨i, h⟩ else false, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i.1, ?_⟩
    unfold evalCNF at ha ⊢
    rw [List.all_eq_true] at ha ⊢
    intro c hc
    rw [← ha c hc]
    refine evalClause_congr fun lit hlit => ?_
    have hlt : lit.1 < maxVar φ + 1 := Nat.lt_succ_of_le (maxVar_ge_mem hc hlit)
    simp [hlt]

private lemma unsat_compl : UNSATᶜ = SAT := by
  unfold UNSAT
  exact compl_compl SAT

lemma mem_NP_iff_proofSystem (L : DecisionProblem) :
    L ∈ NP ↔ ∃ p V, IsPolyBoundedProofSystem L p V := by
  constructor
  · rintro ⟨p, R, hpoly, hiff⟩
    refine ⟨p, R, hpoly, ?_, ?_⟩
    · intro x π hlen hR
      exact (hiff x).mpr ⟨π, hlen, hR⟩
    · intro x hx
      exact (hiff x).mp hx
  · rintro ⟨p, V, hpoly, hsound, hcomp⟩
    refine ⟨p, V, hpoly, fun x => ⟨hcomp x, ?_⟩⟩
    rintro ⟨π, hlen, hV⟩
    exact hsound x π hlen hV

/-- H1: Canonical CNF satisfiability `SAT` belongs to `NP`. -/
def H1 : Prop := SAT ∈ NP

/-- H2: Cook-Reckhow proof complexity lower bound for `UNSAT`: no polynomial-time
sound proof verifier admits polynomially bounded proofs for all unsatisfiable CNF formulas. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool), IsPolyTime V →
    (∀ x π, π.length ≤ p.eval x.length → V (x, π) = true → UNSAT x = true) →
    ∃ x : List Bool, UNSAT x = true ∧
      ∀ π : List Bool, π.length ≤ p.eval x.length → V (x, π) = false

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  intro h1 h2 heq
  have hunsat_coNP : UNSAT ∈ coNP := by
    change UNSATᶜ ∈ NP
    rw [unsat_compl]
    exact h1
  have hunsat_NP : UNSAT ∈ NP := heq ▸ hunsat_coNP
  obtain ⟨p, V, hpoly, hsound, hcomp⟩ := (mem_NP_iff_proofSystem UNSAT).mp hunsat_NP
  obtain ⟨x, hx, hno⟩ := h2 p V hpoly hsound
  obtain ⟨π, hlen, hV⟩ := hcomp x hx
  have hfalse : V (x, π) = false := hno π hlen
  rw [hV] at hfalse
  exact Bool.noConfusion hfalse

end OMA.R_ComplexityTheory_NP_ne_coNP_R1
