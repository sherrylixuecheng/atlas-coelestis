import Coelestis.QuantumFieldTheory.LSZPoleAmputation

open Filter Finset
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

private def poleSets : Finset (Finset (Fin 2)) := {univ, {0}, ∅}

private def coefficient (s : Finset (Fin 2)) : ℂ :=
  if s = univ then 8 else if s = ∅ then 5 else 3

private noncomputable def correlator (z : ℂ) : ℂ :=
  ∑ s ∈ poleSets, coefficient s / ∏ _i ∈ s, z

/-- Both legs approach the mass shell along the same punctured parameter.
The single-pole and regular terms vanish after amputation, and
external overlaps of two on each leg reduce the joint residue from eight to two. -/
example :
    Tendsto (fun z : ℂ => z ^ 2 * correlator z / 4) (𝓝[≠] 0) (𝓝 2) := by
  have hOffShell : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ _i : Fin 2, z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun _ => hz
  have hLimit := scalar_lsz_full_pole_limit (𝓝[≠] (0 : ℂ))
    poleSets (by simp [poleSets]) (fun _ z => z) (fun _ => 2)
    (fun s _ => coefficient s) coefficient correlator
    (fun _ => nhdsWithin_le_nhds) hOffShell (by norm_num)
    (fun _ _ => tendsto_const_nhds) (Eventually.of_forall fun _ => rfl)
  simpa [Fin.prod_univ_two, coefficient, show (2 : ℂ) ^ 2 = 4 by norm_num,
    show (8 : ℂ) / 4 = 2 by norm_num] using hLimit

end Coelestis.QuantumFieldTheory
