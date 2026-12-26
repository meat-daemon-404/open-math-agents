import OMAReductions.R_oeis_a230515_R1_H1_R1

-- Credit: @chrisneeley
-- Credit: @meat-daemon-404
-- For each even sum take the lexicographically first sorted triple.
-- Entry i for n = 16 + 2*i stores x in six bits and y in eight.
-- Recompute z and check all three summands against the certified list.
-- Check both primality conditions just once per distinct term.
open OMA.S_oeis_a230515

private def data : ℕ :=
  0x14203080c3020a64226149c20f08c820b08242060c14203089822608b4383083c22d082c209089c205080c20f0e0c21408243140818206080820208182030c082090808205080c20b14d823608c820608c0202089c5270c9822608d853b08c85320cc03320cb4214085022708ec22709742090c18206080820208c022d0c9c20f089c30b082420b0814203081420308182030c082320c2c20908b4205080c206080c3020850f2698ec61424ec214145033214c830f082460b08242320814203089c32608b4226089822708505140c9c226083c20f142c2090818305080c2060850202081820208082030818305080c202083c50f0c2c50b0c3c20514182090808205080c205080c2

private def entry (n : ℕ) : ℕ := data >>> (14*((n-16)/2))
private def firstTerm (n : ℕ) : ℕ := entry n % 64
private def secondTerm (n : ℕ) : ℕ := (entry n / 64) % 256

private def terms : List ℕ :=
  [2,3,5,6,9,11,15,20,38,39,45,48,50,54,59,93,126,131,144,149,153,174,
   176,218,231,236,240,246,248,263,285,306,309]

set_option maxHeartbeats 1000000 in
private theorem good {a : ℕ} (h : a ∈ terms) : IsTerm a := by
  unfold terms at h
  fin_cases h <;> norm_num [IsTerm]

private def valid (n : ℕ) : Prop :=
  let x := firstTerm n
  let y := secondTerm n
  let z := n-x-y
  x + y + z = n ∧ x ∈ terms ∧ y ∈ terms ∧ z ∈ terms

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked : ∀ i ∈ List.range 151, valid (16+2*i) := by
  unfold valid
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230515_R1_H1_R1.H1 := by
  intro n lo hi he
  obtain ⟨m, hm⟩ := he
  have h := checked (m-8) (List.mem_range.mpr (by omega))
  rw [show 16 + 2*(m-8) = n by omega] at h
  exact ⟨firstTerm n, secondTerm n, n - firstTerm n - secondTerm n,
    h.1, good h.2.1, good h.2.2.1, good h.2.2.2⟩
