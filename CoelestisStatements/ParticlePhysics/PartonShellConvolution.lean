import CoelestisStatements.ParticlePhysics.PartonTensor
import CoelestisStatements.QuantumFieldTheory.ScalarPropagatorJump

/-!
# PP-24 · Affine shell normalization of the collinear parton convolution

For a null parent momentum, the outgoing virtuality is the affine shell
2(P·q)(ξ−x). A weak propagator jump on that shell generates the Jacobian
1/(2P·q). With the incoming density measure dξ/ξ, this gives the weight
ρ(x)/(2x P·q) multiplying the existing spin-half numerator and hence the
Callan–Gross coefficients. The test function is a bounded continuous
extension of the weighted numerator near the interior shell. The
leading-order parton convolution and its incoming density are the model.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace Coelestis.ParticlePhysics

open Coelestis.QuantumFieldTheory

private theorem parton_jump_scale (a x ε : ℝ) (ha : a ≠ 0) :
    scalarPropagatorJump (a * x) ε =
      (a : ℂ)⁻¹ * scalarPropagatorJump x (ε / a) := by
  have hc := Complex.ofReal_ne_zero.mpr ha
  unfold scalarPropagatorJump
  push_cast
  have h₁ : (a : ℂ) * x + ε * Complex.I =
      (a : ℂ) * ((x : ℂ) + (ε : ℂ) / a * Complex.I) := by
    field_simp [hc]
  have h₂ : (a : ℂ) * x - ε * Complex.I =
      (a : ℂ) * ((x : ℂ) - (ε : ℂ) / a * Complex.I) := by
    field_simp [hc]
  rw [h₁, h₂, mul_inv_rev, mul_inv_rev]
  ring

/-- The weak affine shell jump contains the reciprocal slope factor. -/
theorem parton_affine_shell_jump (g : ℝ →ᵇ ℝ) (x a : ℝ) (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ∫ ξ, scalarPropagatorJump (a * (ξ - x)) ε * (g ξ : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * g x / a) : ℂ) * Complex.I)) := by
  have hScale : Tendsto (fun ε : ℝ => ε / a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const a).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact div_pos hε ha
  have h := ((scalarPropagatorJump_tendsto g x).comp hScale).const_mul ((a : ℂ)⁻¹)
  have hEq (ε : ℝ) :
      ((a : ℂ)⁻¹ * ∫ ξ, scalarPropagatorJump (ξ - x) (ε / a) * (g ξ : ℂ)) =
        ∫ ξ, scalarPropagatorJump (a * (ξ - x)) ε * (g ξ : ℂ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [parton_jump_scale _ _ _ ha.ne']
    ring
  have hVal : (a : ℂ)⁻¹ * ((↑(-2 * Real.pi * g x) : ℂ) * Complex.I) =
      (↑(-2 * Real.pi * g x / a) : ℂ) * Complex.I := by
    push_cast
    rw [div_eq_mul_inv]
    ring
  simpa only [Function.comp_def, hEq, hVal] using h

/-- For a shell-supported massless collinear convolution, the affine
Jacobian and the incoming factor 1/ξ yield the Callan–Gross tensor. -/
theorem spin_half_parton_weak_convolution
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ) (μ ν : Fin 1 ⊕ Fin 3)
    (g : ℝ →ᵇ ℝ) (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun i => x * P i + q i) (fun i => x * P i + q i) = 0)
    (hDensity : g x = (ρ x / x) *
      spinHalfPartonNumerator (fun i => x * P i) (fun i => x * P i + q i) μ ν) :
    Tendsto (fun ε : ℝ => ∫ ξ,
      scalarPropagatorJump ((2 * disDot P q) * (ξ - x)) ε * (g ξ : ℂ))
      (𝓝[>] 0)
      (𝓝 ((↑(-2 * Real.pi * transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν) : ℂ) *
        Complex.I)) ∧ x * ρ x = 2 * x * (ρ x / 2) := by
  have hx := parton_fraction_on_shell P q x hP hPq hOut
  have ht := (spin_half_parton_tensor_decomposition P q x ρ hP hPq hq hOut).1
  rw [← hx] at ht
  have htμν := congrArg (fun A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ => A μ ν) ht
  change (ρ x / (2 * x * disDot P q)) *
      spinHalfPartonNumerator (fun i => x * P i) (fun i => x * P i + q i) μ ν =
    transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν at htμν
  have hxpos : 0 < x := hx.symm ▸ div_pos (neg_pos.mpr hq) (by positivity)
  have hVal : -2 * Real.pi * g x / (2 * disDot P q) =
      -2 * Real.pi * transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν := by
    rw [← htμν, hDensity]
    field_simp [hxpos.ne', hPq.ne']
    <;> ring
  have h := parton_affine_shell_jump g x (2 * disDot P q) (by positivity)
  rw [hVal] at h
  exact ⟨h, by ring⟩

end Coelestis.ParticlePhysics
