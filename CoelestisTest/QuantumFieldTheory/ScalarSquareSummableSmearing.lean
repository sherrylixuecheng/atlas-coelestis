import Coelestis.QuantumFieldTheory.ScalarSquareSummableSmearing

/-! QF-01 · Infinite countable smearing on the vacuum and its one-mode check. -/

open Coelestis.QuantumFieldTheory
open scoped Classical ENNReal

example (a : lp (fun _ : ℕ => ℂ) 2) :
    Summable (fun i => scalarNumberModeField (a i) (0 : ℕ →₀ ℕ) i) :=
  scalar_number_mode_field_summable a 0

example (a : ℂ) (i : ℕ) :
    scalarNumberModeField a (0 : ℕ →₀ ℕ) i =
      lp.single 2 (Finsupp.single i 1) a := by
  apply Subtype.ext
  funext n
  by_cases hn : n = Finsupp.single i 1 <;>
    simp [scalarNumberModeField, BosonicLean.Fock.sqrtC, hn]
