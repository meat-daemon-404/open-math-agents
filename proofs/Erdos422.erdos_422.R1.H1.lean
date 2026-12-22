import OMAReductions.R_Erdos422_erdos_422_R1
import Mathlib

-- Step Erdos422.erdos_422.R1.H1: hypothesis H1 of reduction Erdos422.erdos_422.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R1.H1 := by
  rintro H f ⟨h1, h2, hrec⟩
  let g : ℕ → ℕ := fun n => if h : 0 < n then ((f ⟨n, h⟩ : ℕ+) : ℕ) else 0
  have hg' (p : ℕ+) : g p = (f p : ℕ) := dif_pos p.pos
  have gpos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ g n := by
    rw [show g n = (f ⟨n, hn⟩ : ℕ) from dif_pos hn]
    exact PNat.pos _
  have gsub {p q : ℕ+} (h : q < p) : g ((p : ℕ) - q) = (f (p - q) : ℕ) := by
    simpa [PNat.sub_coe, h] using hg' (p - q)
  have grec : ∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2)) := by
    intro n hn
    obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
    have hp : 2 < p := by change 2 < (p : ℕ); omega
    obtain ⟨a, b, c⟩ := hrec p hp
    have q1 : g ((p : ℕ) - 1) = (f (p - 1) : ℕ) := by
      simpa only [PNat.val_ofNat] using
        gsub (p := p) (q := 1) (by change 1 < (p : ℕ); omega)
    have q2 : g ((p : ℕ) - 2) = (f (p - 2) : ℕ) := by
      simpa only [PNat.val_ofNat] using gsub hp
    rw [q1, q2]
    rw [gsub a, gsub b, hg', c, PNat.add_coe]
    exact ⟨a, b, rfl⟩
  have key := H g (by simp [g]) (by simpa [h1] using hg' 1)
    (by simpa [h2] using hg' 2) gpos grec
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hm, hmx⟩ := key a
  refine ⟨⟨m, a.pos.trans hm⟩, ?_, hm⟩
  intro x hx
  apply hmx x x.pos
  rw [hg' x, hx]
  rfl
