import OMAReductions.R_Erdos120_erdos_120_R3
import Mathlib

-- Credit: @PhantasticUniverse (#210599), @faddat (receipt 77775)
-- Source: https://lefttosolve.com/r/77775
-- Step Erdos120.erdos_120.R3.H1: countable subadditivity leaves positive measure in [0,1].

open MeasureTheory Set in
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro U hU hsum
  refine ⟨measurableSet_Icc.diff (MeasurableSet.iUnion fun m => (hU m).measurableSet), ?_⟩
  refine lt_of_lt_of_le (tsub_pos_of_lt ?_) le_measure_sdiff
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact (measure_iUnion_le _).trans_lt hsum
