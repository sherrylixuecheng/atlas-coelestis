import Mathlib

/-!
# QF-33 · Endpoint Ward identity for lattice path amplitudes

A local U(1) phase changes every hopping amplitude on a finite path by
the phase difference of its endpoints. All interior phases cancel even
for repeated vertices. Differentiating a finite sum of path amplitudes
therefore produces the same endpoint Ward factor as differentiating one
hop. This is an exact finite-regulator identity for such kernels.
A path representation for the full interacting QED kernel and regulator
removal are separate.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.QuantumFieldTheory

/-- Product of hopping amplitudes along a path with specified intermediate vertices. -/
def wardPathAmplitude {ι : Type*} (K : ι → ι → ℂ) :
    ι → ι → List ι → ℂ
  | i, j, [] => K i j
  | i, j, k :: path => K i k * wardPathAmplitude K k j path

/-- Local U(1) change of hopping amplitudes. -/
noncomputable def wardGaugeHop {ι : Type*} (K : ι → ι → ℂ)
    (θ : ι → ℝ) (t : ℝ) (i j : ι) : ℂ :=
  Complex.exp ((t : ℂ) * I * ((θ i : ℂ) - θ j)) * K i j

/-- Every interior gauge phase cancels, without any restriction on path revisits. -/
theorem ward_path_gauge_covariance {ι : Type*} (K : ι → ι → ℂ)
    (θ : ι → ℝ) (t : ℝ) (i j : ι) (path : List ι) :
    wardPathAmplitude (wardGaugeHop K θ t) i j path =
      Complex.exp ((t : ℂ) * I * ((θ i : ℂ) - θ j)) * wardPathAmplitude K i j path := by
  sorry
/-- Finite path sums obey the infinitesimal Ward identity. In particular,
a local gauge variation supported away from both endpoints contributes zero. -/
theorem ward_pathSum_derivative {ι σ : Type*} (paths : Finset σ)
    (asPath : σ → List ι) (weight : σ → ℂ)
    (K : ι → ι → ℂ) (θ : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ =>
      ∑ p ∈ paths, weight p * wardPathAmplitude (wardGaugeHop K θ t) i j (asPath p))
      ((I * ((θ i : ℂ) - θ j)) *
        ∑ p ∈ paths, weight p * wardPathAmplitude K i j (asPath p)) 0 := by
  sorry
end Coelestis.QuantumFieldTheory
