import OMAReductions.R_oeis_a397903_R1_H2_R1

-- Credit: @dzako
-- Credit: @meat-daemon-404
-- A single table serves both conclusions. Avoid 19 and 1511 in every
-- pair, so either of them can be added as a distinct third summand.
open OMA.S_oeis_a397903 ParallelA397903

private def Good (a : ℕ) : Prop :=
  (a.Prime ∧ a ≠ 11 ∧ a ≠ 13 ∧ a ≠ 23) ∧ 2 < a

private def Free (a : ℕ) : Prop := Good a ∧ a ≠ 19 ∧ a ≠ 1511

-- Each byte gives the smaller summand for one even total, starting
-- at 32. Blocks of 32 entries keep the kernel checks small.
private def blocks : Array ℕ := #[
  0x503070503050307050303050307050303070503070503050303050307050303,
  0x705030325110705030307050305031f11112b07050305030305030305031f07,
  0x1d1d0705031f1111070503030503031d11070503030705030705030503070503,
  0x3030503070503030705030705030705031d110705030307050305030305031f,
  0x3111d0705030705033d11112b07050305030305031f1d291f070503111d0705,
  0x5031f07050305031f07050307050305030705030705031f0705030705030503,
  0x11250705030503030503250705030705030503070503031f1d070503031f1107,
  0x2b1111251f1d070503031f111f07050307050305032507050305031f07050311,
  0x50303070503070503111107050307050303070503070503112f070503070503,
  0x11070503030705030705030503031d290705031f111d07050303050307050307,
  0x70503250705031d11070503250705031d110705031f07050307050305031f1d,
  0x1d350705031f11291f07050305031f07050305030705032b0705030503070503,
  0x30305031f1d1d25070503111107050303050303352f07050303252f25070503,
  0x705032507050305031f1d112b11112507050305030305034311112b07050305,
  0x7050307050307050305031f1d112b07050307050307050305031f0705032b11,
  0x30311110705030705030329110705030307050305032b111d07050307050349,
  0x1f07050307050307050305030305032511351f1111070503070503031d1d0705,
  0x1d110705032b0705032935070503031d291f112949111d070503070503070503,
  0x110705030705030307050307050305032b1f110705031f070503070503070503,
  0x30503030503070503030705030503031d112529291f0705031d1d0705032511,
  0x7050307050329291f1d2f1f1d1d2b1129251111070503070503031111250705,
  0x50305030305032b292f250705031d2907050349111d431f110705033d070503,
  0x30705030503030503031d1d0705032b11110705030705030305034307050307,
  0x7050307050305030705033d2b110705032b0705031f1d1f1d111f1d11250705]

private def leftPart (j i : ℕ) := (blocks[j]! >>> (8*i)) % 256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem checkPairs : ∀ j : Fin 24, ∀ i ∈ List.range 32,
    let a := leftPart j.val i
    let b := 32 + 2*(32*j.val+i) - a
    Free a ∧ Free b ∧ a < b := by
  intro j
  simp only [Free, Good, Nat.prime_def_minFac]
  fin_cases j <;> decide +kernel

private theorem evenPair (e : ℕ) (h : 32 ≤ e ∧ e ≤ 1566 ∧ e % 2 = 0) :
    ∃ a b, Free a ∧ Free b ∧ a < b ∧ a + b = e := by
  let n := (e-32)/2
  have hn : e = 32 + 2*(32*(n/32)+n%32) := by dsimp [n]; omega
  have t := checkPairs ⟨n/32, by dsimp [n]; omega⟩ (n%32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change Free (leftPart (n/32) (n%32)) ∧
    Free (32 + 2*(32*(n/32)+n%32) - leftPart (n/32) (n%32)) ∧
    leftPart (n/32) (n%32) < 32 + 2*(32*(n/32)+n%32) - leftPart (n/32) (n%32) at t
  rw [← hn] at t
  have lt := t.2.2
  exact ⟨leftPart (n/32) (n%32), e - leftPart (n/32) (n%32), t.1, t.2.1, lt, by omega⟩

private theorem three (a b c : ℕ)
    (h : Good a ∧ Good b ∧ Good c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = a+b+c ∧
      ∀ q ∈ s, RecursivePrime q ∧ 2 < q := by
  obtain ⟨ha,hb,hc,x,y,z⟩ := h
  refine ⟨{a,b,c}, by simp [x,y,z], by simp [x,y,z,add_assoc], ?_⟩
  intro q hq
  have g : Good q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  exact ⟨(decomposition_facts.1 q).mpr g.1, g.2⟩

theorem OMA.solution : OMA.R_oeis_a397903_R1_H2_R1.H1 := by
  constructor
  · intro p hp lo hi
    by_cases small : p ≤ 50
    · have r : ∀ n ∈ List.range 51, n.Prime → 23 < n →
          n = 29 ∨ n = 31 ∨ n = 37 ∨ n = 41 ∨ n = 43 ∨ n = 47 := by decide +kernel
      rcases r p (List.mem_range.mpr (by omega)) hp lo with rfl | rfl | rfl | rfl | rfl | rfl
      · exact three 3 7 19 (by unfold Good; decide)
      · exact three 5 7 19 (by unfold Good; decide)
      · exact three 3 5 29 (by unfold Good; decide)
      · exact three 3 7 31 (by unfold Good; decide)
      · exact three 5 7 31 (by unfold Good; decide)
      · exact three 3 7 37 (by unfold Good; decide)
    have od := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    obtain ⟨c, hc, h⟩ : ∃ c : ℕ, (c = 19 ∨ c = 1511) ∧
        32 ≤ p-c ∧ p-c ≤ 1566 ∧ (p-c)%2 = 0 := by
      by_cases b : p < 1543
      · exact ⟨19, Or.inl rfl, by omega⟩
      · exact ⟨1511, Or.inr rfl, by omega⟩
    obtain ⟨a,b,ha,hb,lt,eq⟩ := evenPair (p-c) h
    have gc : Good c := by rcases hc with rfl | rfl <;> norm_num [Good]
    have ne : ∀ u, Free u → u ≠ c := by
      intro u hu
      rcases hc with rfl | rfl
      · exact hu.2.1
      · exact hu.2.2
    rw [show p = a+b+c by omega]
    exact three a b c ⟨ha.1, hb.1, gc, lt.ne, ne a ha, ne b hb⟩
  · intro e lo hi he
    obtain ⟨a,b,ha,hb,lt,eq⟩ := evenPair e (by omega)
    exact ⟨a,b,ha.1.2,lt,eq,(decomposition_facts.1 a).mpr ha.1.1,
      (decomposition_facts.1 b).mpr hb.1.1⟩
