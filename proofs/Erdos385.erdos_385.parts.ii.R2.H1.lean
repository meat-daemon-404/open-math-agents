import OMAReductions.R_Erdos385_erdos_385_parts_ii_R2

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos385_erdos_385_parts_ii_R2.H1 := by
  intro hcore
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hcore M] with n hn
  obtain ⟨m, hcomp, hmn, hle⟩ := hn
  have hbdd : BddAbove {m + m.minFac | (m < n) (_ : m.Composite)} := by
    refine ⟨2 * n, ?_⟩
    rintro x ⟨k, hkn, hkcomp, rfl⟩
    have h1 : 0 < k := by have := hkcomp.1; omega
    have hmf : k.minFac ≤ k := Nat.minFac_le h1
    omega
  have hF : m + m.minFac ≤ Erdos385.F n := le_csSup hbdd ⟨m, hmn, hcomp, rfl⟩
  omega
