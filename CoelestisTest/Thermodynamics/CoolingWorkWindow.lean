import Coelestis.Thermodynamics.CoolingWorkWindow

/-! # TH-23 · A ladder with exactly three accessible ground levels -/

set_option autoImplicit false

namespace CoelestisTest.Thermodynamics

open Coelestis.Thermodynamics Finset

example : coolingWorkSlots (Icc (0 : ℤ) 4) id 2 2 1 = Icc (1 : ℤ) 3 := by
  ext x
  simp only [coolingWorkSlots, mem_filter, mem_Icc, id_eq]
  omega

example : (coolingWorkSlots (Icc (0 : ℤ) 4) id 2 2 1).card ≤ 3 := by
  simpa using cooling_work_slots_card_le (Icc (0 : ℤ) 4) id 2 2 1
    (Set.injOn_id _)

end CoelestisTest.Thermodynamics
