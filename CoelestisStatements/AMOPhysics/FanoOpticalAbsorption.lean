import CoelestisStatements.AMOPhysics.FanoAffineContinuum
import Mathlib

/-!
# AM-55 · Driven continuum absorption from the Friedrichs equations (part of AM-28)

On a finite band the real continuum transition is t times the real
coupling c(u), with discrete transition d. Write B = ∫ c(u) ψ(u) du.
The measured spectral response in this convention is minus the imaginary
part of d A + t B. Eliminate the channels before taking the upper boundary
limit. The normalized absorption is the Fano profile, with half-width Γ
and effective q = (d/t + shift)/Γ. The shift and width may vary with x.
This is a single channel with proportional drive, not a claim of a
constant line parameter for arbitrary optical matrix elements.
-/

set_option autoImplicit false
open Complex Filter
open scoped Topology
namespace Coelestis.AMOPhysics

/-- The field equations give the optical matrix element without assuming
a Breit–Wigner amplitude or a phase condition on its residue. -/
theorem fano_optical_elimination (a b E d t : ℝ) (c : ℝ → ℝ)
    (z A : ℂ) (ψ : ℝ → ℂ) (hz : 0 < z.im)
    (hd : (z - E) * A - (∫ u in a..b, (c u : ℂ) * ψ u) = d)
    (hc : ∀ u : ℝ, (z - (u : ℂ)) * ψ u = (c u : ℂ) * (A + t)) :
    let selfEnergy := ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z - (u : ℂ))
    ((d : ℂ) * A + t * (∫ u in a..b, (c u : ℂ) * ψ u)) * (z - E - selfEnergy) =
      ((d : ℂ) + t * (z - E)) ^ 2 -
      (2 * (d : ℂ) * t + (t : ℂ) ^ 2 * (z - E)) * (z - E - selfEnergy) := by
  sorry

/-- The optical identity at a real energy. -/
theorem fano_optical_normalization (w Δ Γ d t : ℝ) (hΓ : 0 < Γ) (ht : t ≠ 0) :
    let D : ℂ := ((w - Δ : ℝ) : ℂ) + (Γ : ℂ) * I
    let ε := (w - Δ) / Γ
    let q := (d / t + Δ) / Γ;
    -(Complex.im ((((d + t * w : ℝ) : ℂ) ^ 2 / D) - ((2*d*t + t^2*w : ℝ) : ℂ))) /
      (t^2 * Γ) = (q + ε)^2 / (1 + ε^2) := by
  sorry

/-- Boundary-value theorem for any band with a given self-energy limit. -/
theorem fano_optical_absorption (a b E d t x Δ Γ : ℝ) (c : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (hΓ : 0 < Γ) (ht : t ≠ 0)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hc : ∀ r : ℝ, 0 < r → ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t))
    (hs : Tendsto (fun r : ℝ => ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) /
      ((x : ℂ) + (r : ℂ) * I - u)) (𝓝[>] 0) (𝓝 ((Δ : ℂ) - (Γ : ℂ) * I))) :
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
      (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  sorry

/-- For affine coupling density the shift and width follow from the band
integral itself. Nonnegativity on the band follows from the real coupling. -/
theorem fano_affine_optical_profile (a b m k E d t x : ℝ) (c : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hg : 0 < m*x+k) (ht : t ≠ 0)
    (hband : ∀ u ∈ Set.Icc a b, c u ^ 2 = m*u+k)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hc : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t)) :
    let Δ := fanoFlatShift a b (m*x+k) x - m * (b-a)
    let Γ := Real.pi * (m*x+k)
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
      (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  sorry

end Coelestis.AMOPhysics
