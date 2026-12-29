import CoelestisStatements.CriticalPhenomena.MerminWagnerOddOpenParent

/-! A unit horizontal wrap is removed from the odd side of a 3×2 box. -/
set_option autoImplicit false
open Coelestis.CriticalPhenomena

example : ((2 : ZMod 3), (0 : ZMod 2)) ∈ mwOpenRectangleCut 3 2 (1, 0) := by decide

example : ((1 : ZMod 3), (0 : ZMod 2)) ∉ mwOpenRectangleCut 3 2 (1, 0) := by decide
