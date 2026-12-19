import Coelestis.Plasma.DebyeYukawa

/-!
# Tests for PL-24 · Three-dimensional Debye screening

A symmetric monovalent mixture has c₊ = c₋ = 1/2, I = 1/2 and zero bulk charge.
With eps0 = epsR = kB = T = NA = e = 1, the Debye length is one. A unit test charge
then gives exp(-1)/(4 π) at distance one and unit displacement flux at the source.
-/

namespace Coelestis.Plasma.Test

open Filter Topology Stoodfast.Chemistry.Electrolyte
open scoped BigOperators

private def valence (i : Fin 2) : ℝ := if i = 0 then 1 else -1
private noncomputable def concentration (_ : Fin 2) : ℝ := 1 / 2

private theorem mixture_neutral : ∑ i, valence i * concentration i = 0 := by
  norm_num [Fin.sum_univ_two, valence, concentration]

private theorem mixture_strength : ionicStrength valence concentration = 1 / 2 := by
  norm_num [ionicStrength, Fin.sum_univ_two, valence, concentration]

private theorem mixture_debye_length :
    debyeLength 1 1 1 1 1 1 (ionicStrength valence concentration) = 1 := by
  rw [mixture_strength]
  norm_num [debyeLength]

example : debyeYukawaPotential 1 (1 * 1)
    (debyeLength 1 1 1 1 1 1 (ionicStrength valence concentration)) 1 =
    Real.exp (-1) / (4 * Real.pi) := by
  rw [mixture_debye_length]
  norm_num [debyeYukawaPotential]

example :
    Tendsto (fun r => -(4 * Real.pi * r ^ 2) * deriv (debyeYukawaPotential 1 1 1) r)
      (𝓝[>] 0) (𝓝 1) := by
  have h := debye_yukawa_solution valence concentration 1
    (eps0 := 1) (epsR := 1) (kB := 1) (T := 1) (NA := 1) (e := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num [concentration]) (by rw [mixture_strength]; norm_num) mixture_neutral
  simpa only [one_mul, mixture_debye_length] using h.2.1

end Coelestis.Plasma.Test
