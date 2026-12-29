import Coelestis.ClassicalMechanics.BertrandOrbitClosure

/-!
# Tests for CM-11 · Bertrand condition from closure of the true orbits

1. **Known answer, linear force** (`J(u) = 4 - 3u`, `β = 2`, Morse coordinate `h = id`): the
   orbit built by `binet_orbit_of_morse` with amplitude `1/2` solves `u'' + u = 4 - 3u` and has
   period `∫₀^{2π} 1/2 dφ = π`, the period of `u'' + 4u = 4`.
2. **Non-vacuity and known answer** (`J(u) = 4 - 3u`, `J₁ = -3`, `J₂ = J₃ = 0`): the hypotheses of
   `morse_coordinate_exists` hold together, and `morse_coordinate_coefficients` then returns the
   coefficients `h₂ = h₃ = 0` of any Morse coordinate of a linear force.
-/

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics Filter Topology Asymptotics Set Real

example : ∃ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) ∧
    (∀ θ, HasDerivAt u' ((4 - 3 * u θ) - u θ) θ) ∧ Function.Periodic u π := by
  obtain ⟨u, u', hu, hu', -, hper, -⟩ := binet_orbit_of_morse (J := fun u => 4 - 3 * u)
    (h := id) (h' := fun _ => 1) (β := 2) (ρ := 1) (a := 1 / 2) (by norm_num)
    (fun s _ => hasDerivAt_id s) continuousOn_const (fun _ _ => one_pos)
    (fun s _ => by simp only [id, mul_one]; ring) (by norm_num [abs_of_pos])
  refine ⟨u, u', hu, hu', ?_⟩
  have h : (∫ φ in (0 : ℝ)..2 * π, (fun _ : ℝ => (1 : ℝ)) (1 / 2 * sin φ) / 2) = π := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  rwa [h] at hper

example : ∃ ρ > (0 : ℝ), ∃ h h' : ℝ → ℝ, ∃ h₂ h₃ : ℝ, h 0 = 0 ∧
    (∀ s ∈ Ioo (-ρ) ρ, (4 - 3 * (1 + h s) - 1 - h s) * h' s = -2 ^ 2 * s) ∧
    h₂ = 0 ∧ h₃ = 0 := by
  have hJd : HasDerivAt (fun u : ℝ => 4 - 3 * u) (1 - 2 ^ 2) 1 := by
    exact (((hasDerivAt_id' (1 : ℝ)).const_mul 3).const_sub 4).congr_deriv (by norm_num)
  obtain ⟨ρ, hρ, h, h', h₂, h₃, h0, hh, -, -, hM, hT⟩ :=
    morse_coordinate_exists (J := fun u => 4 - 3 * u) (β := 2) two_pos
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (by norm_num) hJd
  have hc := morse_coordinate_coefficients (J := fun u => 4 - 3 * u) (J₁ := -3) (J₂ := 0)
    (J₃ := 0) (by norm_num)
    ((isLittleO_zero (fun x : ℝ => x ^ 3) (𝓝 0)).congr (fun x => by ring) (fun _ => rfl))
    hρ hh h0 hM hT
  refine ⟨ρ, hρ, h, h', h₂, h₃, h0, hM, ?_, ?_⟩
  · have := hc.1; norm_num at this; linarith
  · have := hc.2; norm_num at this; linarith

end Coelestis.ClassicalMechanics.Test
