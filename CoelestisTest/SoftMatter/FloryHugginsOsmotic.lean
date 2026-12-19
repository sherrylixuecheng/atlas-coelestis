import Coelestis.SoftMatter.FloryHugginsOsmotic

/-! Tests for PS-108: hypotheses are jointly satisfiable, and known values of the
definitions. -/

open Coelestis.SoftMatter Filter Asymptotics
open scoped Topology

/-- Witness: `k = T = v = 1`, `N = 100` satisfy all hypotheses. -/
example : (0:ℝ) < 1 ∧ (0:ℝ) < 1 ∧ (0:ℝ) < 1 ∧ (1:ℝ) ≤ 100 := by norm_num

/-- Known answer: at the theta point `χ = 1/2` the second virial coefficient is zero. -/
example : secondVirial 2 3 (1 / 2) = 0 := by norm_num [secondVirial]

/-- Known answer: athermal solvent `χ = 0`, `N = 2`, `v = 1` gives `A₂ = N² v/2 = 2`. -/
example : secondVirial 1 2 0 = 2 := by norm_num [secondVirial]

/-- Known answer: the pure solvent has zero osmotic pressure. -/
example (N χ : ℝ) : reducedOsmotic N χ 0 = 0 := by simp [reducedOsmotic]

/-- Known answer: `Π(c = 0) = 0`. -/
example (k T v N χ : ℝ) : osmoticPressureConc k T v N χ 0 = 0 := by
  simp [osmoticPressureConc, Stoodfast.Chemistry.floryHugginsPi]

/-- The theta theorem applies at the witness parameters. -/
example : (fun c => osmoticPressureConc 1 1 1 100 (1 / 2) c / (1 * 1) - c)
    =o[𝓝 0] (fun c => c ^ 2) :=
  (theta_condition (k := 1) (T := 1) (v := 1) (N := 100) (χ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mpr rfl

/-- Good solvent at the witness parameters. -/
example : 0 < secondVirial 1 100 (1 / 4) :=
  (secondVirial_pos_iff (by norm_num) (by norm_num)).mpr (by norm_num)
