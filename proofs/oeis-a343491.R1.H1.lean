import OMAReductions.R_oeis_a343491_R1

open OMA.S_oeis_a343491

-- Credit: @KoaOkano (witnesses from PR #354175)
-- The tetrahedral indices are in nondecreasing order; zero is allowed.
private def pick (n : ℕ) : ℕ × ℕ × ℕ :=
  [(0,0,1), (0,0,1), (0,1,1), (1,1,2),
   (0,2,4), (0,0,8), (4,4,15), (6,19,27),
   (18,30,58), (15,82,116), (76,98,272), (69,93,619),
   (564,694,1330), (388,594,3334), (783,2702,7951), (548,6599,19624),
   (320,1510,50070)].getD n (0,0,0)

theorem OMA.solution : OMA.R_oeis_a343491_R1.H1 := by
  intro n hn
  have h : ∀ i : ℕ, i < 17 →
      i.factorial = tetra (pick i).1 + tetra (pick i).2.1 + tetra (pick i).2.2 := by
    decide +kernel
  exact ⟨_, _, _, h n hn⟩
