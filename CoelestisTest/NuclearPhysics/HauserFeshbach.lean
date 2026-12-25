import Coelestis.NuclearPhysics.HauserFeshbach
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! NP-22 non-vacuity and known answers for one active sector and two exit channels. -/

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics
open scoped BigOperators

private noncomputable def transmission (c : Fin 2) : ℝ := if c = 0 then 1 / 2 else 1 / 4
private noncomputable def decay (c : Fin 2) : ℝ := if c = 0 then 2 / 3 else 1 / 3

private theorem transmission_nonneg (c : Fin 2) : 0 ≤ transmission c := by
  fin_cases c <;> norm_num [transmission]

private theorem transmission_total : 0 < ∑ c, transmission c := by
  norm_num [Fin.sum_univ_two, transmission]

/-- Known answer: the total transmission of the two exit channels is `3/4`. -/
example : ∑ c, transmission c = 3 / 4 := by
  norm_num [Fin.sum_univ_two, transmission]

/-- NP-22.1 and NP-22.2 in one sector with `k = 1`, `g = 1`, entrance channel 0. -/
private theorem sigma_one (formation : Unit → ℝ) (σ : Fin 2 → ℝ)
    (hFormation : ∀ s, formation s = Real.pi / 2)
    (hFactor : ∀ c, σ c = ∑ s, formation s * decay c) :
    σ 1 = Real.pi / 6 := by
  have hDecay := (hauserFeshbach_branching_iff transmission decay
    transmission_nonneg transmission_total).mpr (by
      intro c
      fin_cases c <;> norm_num [decay, transmission, Fin.sum_univ_two])
  calc
    σ 1 = Real.pi / (1 : ℝ)^2 *
        ∑ _s : Unit, (1 : ℝ) * transmission 0 * transmission 1 / ∑ c, transmission c :=
      hauserFeshbach_cross_section (fun (_ : Unit) => transmission) (fun _ => decay)
        (fun _ => 1) formation σ 0 1 1 (fun _ => transmission_nonneg)
        (fun _ => transmission_total) (fun _ => hDecay)
        (fun s => by rw [hFormation]; norm_num [transmission]; ring) hFactor
    _ = Real.pi / 6 := by
      norm_num [transmission, Fin.sum_univ_two]
      ring

/-- The cross section with concrete formation `π/2` and factorized partial cross sections:
the exit-1 cross section is `π/6`. -/
example : (fun c : Fin 2 => ∑ _s : Unit, (Real.pi / 2) * decay c) 1 = Real.pi / 6 :=
  sigma_one (fun _ => Real.pi / 2) (fun c => ∑ _s : Unit, (Real.pi / 2) * decay c)
    (fun _ => rfl) (fun _ => rfl)

/-- NP-22.3 for the same sector: summing over exits recovers the formation cross section. -/
example :=
  hauserFeshbach_sum_exits (fun (_ : Unit) => transmission) (fun _ => 1) 0 1
    (fun _ => transmission_total)

end CoelestisTest.NuclearPhysics

/-!
## Tests: the decay law from reciprocity

Witness: two exit channels with transmissions `1` and `3`, decay distribution `T / 4` and
`W a b = T a * p b`. These satisfy normalization, independence and reciprocity together.
Known answer: the derived decay law gives branching `3 / 4` to the second channel.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.Test

open scoped BigOperators

example : (![1, 3] : Fin 2 → ℝ) 1 / ∑ d, (![1, 3] : Fin 2 → ℝ) d = 3 / 4 := by
  rw [← np22_decay_of_reciprocity (![1, 3] : Fin 2 → ℝ) (fun c => (![1, 3] : Fin 2 → ℝ) c / 4)
    (fun a b => (![1, 3] : Fin 2 → ℝ) a * ((![1, 3] : Fin 2 → ℝ) b / 4))
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])
    (fun _ _ => rfl) (fun a b => by beta_reduce; ring) 1]
  norm_num

end Coelestis.NuclearPhysics.Test
