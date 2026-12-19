import Coelestis.QuantumFieldTheory.FeynmanPowerCounting

/-! Concrete QED self-energy and φ⁴ sunset counts, plus a degree with derivative vertices. -/

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The one-loop electron self-energy has one internal photon, one internal fermion,
and two external fermion lines. -/
example :
    superficialDegree 4 1 (![1, 1] : Fin 2 → ℕ) ![2, 1] (fun _ : Fin 2 => 0) = 1 := by
  have h := qed_superficialDegree_four (V := Fin 2) 1 ![1, 1] ![0, 2]
    (by decide) (by decide) (by decide)
  norm_num at h
  omega

/-- The scalar sunset has two loops, three internal lines and two external lines. -/
example :
    superficialDegree 4 2 (fun _ : Fin 1 => 3) (fun _ => 2) (fun _ : Fin 2 => 0) = 2 := by
  simpa using phi4_superficialDegree_four (V := Fin 2) 2 3 2 (by decide) (by decide)

/-- Giving each of the two quartic vertices two derivative powers increases the
degree of a one-loop four-point graph from zero to four. -/
example :
    superficialDegree 4 1 (fun _ : Fin 1 => 2) (fun _ => 2) (fun _ : Fin 2 => 2) = 4 := by
  have h := superficialDegree_eq_external_and_vertices (V := Fin 2) 4 1
    (fun _ : Fin 1 => 2) (fun _ => 4) (fun _ => 2) (fun _ _ => 4) (fun _ => 2)
    (by decide) (fun _ => by decide)
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two] at h
  omega

end Coelestis.QuantumFieldTheory
