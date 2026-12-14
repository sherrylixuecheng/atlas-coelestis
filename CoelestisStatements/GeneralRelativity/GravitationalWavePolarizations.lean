import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# GR-08 · Linearized gravity: two transverse-traceless polarizations (statement)

**Theory.** For a nonzero null Fourier mode of a linearized vacuum gravitational wave, residual
harmonic-gauge transformations give a transverse-traceless representative with two independent
tensor-polarization coefficients. The standard Fourier ansatz is complex; this file formalizes real
coefficient arrays with the common Fourier factor suppressed. A real perturbation is obtained
by taking the real part of the complex mode. With null `k`, the harmonic-gauge condition
`k^μ h̄_μν = 0` cuts
the 10 components of a symmetric amplitude down to 6; the residual shifts
`h ↦ h + k_μ ξ_ν + k_ν ξ_μ` preserve that condition, and the quotient is 2-dimensional. Every
harmonic-gauge amplitude is gauge-equivalent to exactly one transverse-traceless amplitude
`a · h₊ + b · h×` in the `xy` block.

**Setting.** Signature `(−, +, +, +)`, Minkowski metric `η = diag(−1, 1, 1, 1)` written as an
explicit `Matrix (Fin 4) (Fin 4) ℝ`; indices lowered and raised with `η` (which is its own inverse),
coordinates ordered `(t, x, y, z)`. The amplitude `h` is a real `4 × 4` matrix with lower indices,
required to be symmetric. The wave moves along `+z`: `k^μ = (ω, 0, 0, ω)`, so `k_μ = (−ω, 0, 0, ω)`
and `k^μ k_μ = 0`. The frequency is an explicit hypothesis `ω ≠ 0` wherever it is needed; the
gauge-preservation statements hold for every `ω`. The trace is `h = η^μν h_μν = tr (η h)` and the
trace reverse `h̄ = h − ½ η h`. The common factor `i` of a derivative acting on `e^{i k·x}` is
absorbed into the complex Fourier coefficient of the gauge vector before restricting to real
shift coefficients `ξ`.

**Proof sketch.** For `ω ≠ 0`, expanding `k^μ h̄_μν = 0` and using symmetry gives
`h_xx + h_yy = 0`, `h_tx + h_zx = 0`, `h_ty + h_zy = 0`, and
`2 h_tz + h_tt + h_zz = 0`. These leave six independent entries. The residual shift has rank four;
the choice `ξ = (h_tt / (2ω), h_tx / ω, h_ty / ω, −h_zz / (2ω))` clears every entry outside the
`xy` block. The gauge condition makes that block traceless, and its `xx` and `xy` entries fix `a`
and `b` uniquely.

**Form chosen.** The dimension counts are stated with `Module.finrank` of explicit submodules:
the harmonic-gauge submodule (`= 6`), the pure-gauge submodule, the image of `ξ ↦ k ⊗ ξ + ξ ⊗ k`
(`= 4`), and the quotient of the first by the second (`= 2`). The existence and uniqueness of the
transverse-traceless representative `(a, b)` is stated separately and explicitly.

**Not covered here.** The linearized Einstein equations themselves: their vacuum plane-wave equation
`□ h̄ = 0` implies `k^μ k_μ = 0` for a nonzero mode, but nullness is assumed here. Also not covered
are arbitrary complex amplitudes (and their independent phase information), superpositions of plane
waves and general wave packets, the helicity ±2 interpretation, or the quadrupole formula (GR-09).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/GeneralRelativity/GravitationalWavePolarizations.lean` under the
same names.
-/

namespace Coelestis.GeneralRelativity

open Matrix

/-- Minkowski metric `η = diag(−1, 1, 1, 1)`, signature `(−, +, +, +)`; it is its own inverse. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]

/-- Contravariant wave vector `k^μ = (ω, 0, 0, ω)` of a plane wave moving along `+z`. -/
def kUp (ω : ℝ) : Fin 4 → ℝ := ![ω, 0, 0, ω]

/-- Covariant wave vector `k_μ = η_μν k^ν = (−ω, 0, 0, ω)`. -/
def kDown (ω : ℝ) : Fin 4 → ℝ := eta *ᵥ kUp ω

/-- Trace reverse `h̄_μν = h_μν − ½ η_μν h`, with trace `h = η^μν h_μν = tr (η h)`. -/
noncomputable def traceReverse (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h - ((1 / 2 : ℝ) * trace (eta * h)) • eta

/-- Symmetric amplitudes `h_μν` obeying the harmonic (Lorenz) gauge `k^μ h̄_μν = 0`. -/
def harmonicGauge (ω : ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {h | hᵀ = h ∧ kUp ω ᵥ* traceReverse h = 0}
  add_mem' := by
    rintro h g ⟨hS, hG⟩ ⟨gS, gG⟩
    refine ⟨by rw [transpose_add, hS, gS], ?_⟩
    simp only [traceReverse, trace_add, mul_add, add_smul] at hG gG ⊢
    rw [show h + g - (((1 / 2 : ℝ) * trace (eta * h)) • eta + ((1 / 2 : ℝ) * trace (eta * g)) • eta)
      = (h - ((1 / 2 : ℝ) * trace (eta * h)) • eta) + (g - ((1 / 2 : ℝ) * trace (eta * g)) • eta)
      by abel, vecMul_add, hG, gG, add_zero]
  zero_mem' := by simp [traceReverse]
  smul_mem' := by
    rintro c h ⟨hS, hG⟩
    refine ⟨by rw [transpose_smul, hS], ?_⟩
    simp only [traceReverse, Matrix.mul_smul, trace_smul, smul_eq_mul] at hG ⊢
    rw [show c • h - ((1 / 2 : ℝ) * (c * trace (eta * h))) • eta
      = c • (h - ((1 / 2 : ℝ) * trace (eta * h)) • eta) by
        rw [smul_sub, smul_smul]; ring_nf, vecMul_smul, hG, smul_zero]

/-- Residual gauge transformation `ξ ↦ k_μ ξ_ν + k_ν ξ_μ` (the Fourier image of
`∂_μ ξ_ν + ∂_ν ξ_μ`, up to a factor `i`). -/
def gaugeShift (ω : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun ξ := vecMulVec (kDown ω) ξ + vecMulVec ξ (kDown ω)
  map_add' ξ ζ := by ext μ ν; simp [vecMulVec_apply]; ring
  map_smul' c ξ := by ext μ ν; simp [vecMulVec_apply]; ring

/-- Pure-gauge amplitudes: the image of `gaugeShift`. -/
def pureGauge (ω : ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) := LinearMap.range (gaugeShift ω)

/-- Plus polarization: `h_xx = −h_yy = 1`, all other entries zero. -/
def hPlus : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]

/-- Cross polarization: `h_xy = h_yx = 1`, all other entries zero. -/
def hCross : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

/-- Pure-gauge amplitudes satisfy the harmonic gauge (null `k`). -/
theorem pureGauge_le (ω : ℝ) : pureGauge ω ≤ harmonicGauge ω := by
  sorry

/-- **Residual gauge freedom.** A gauge transformation preserves the harmonic gauge condition,
in both directions. -/
theorem add_gaugeShift_mem_iff (ω : ℝ) (ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    h + gaugeShift ω ξ ∈ harmonicGauge ω ↔ h ∈ harmonicGauge ω := by
  sorry

/-- **10 → 6.** The harmonic gauge leaves a 6-dimensional space of symmetric amplitudes. -/
theorem finrank_harmonicGauge (ω : ℝ) (hω : ω ≠ 0) :
    Module.finrank ℝ (harmonicGauge ω) = 6 := by
  sorry

/-- The residual gauge directions form a 4-dimensional space. -/
theorem finrank_pureGauge (ω : ℝ) (hω : ω ≠ 0) : Module.finrank ℝ (pureGauge ω) = 4 := by
  sorry

/-- **Two physical polarizations.** Harmonic-gauge amplitudes modulo residual gauge
transformations form a 2-dimensional space. -/
theorem finrank_harmonicGauge_quotient_pureGauge (ω : ℝ) (hω : ω ≠ 0) :
    Module.finrank ℝ (harmonicGauge ω ⧸ (pureGauge ω).comap (harmonicGauge ω).subtype) = 2 := by
  sorry

/-- **Transverse-traceless representative.** Every harmonic-gauge amplitude is gauge-equivalent
to exactly one combination `a · h₊ + b · h×`. -/
theorem exists_unique_polarization (ω : ℝ) (hω : ω ≠ 0) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : h ∈ harmonicGauge ω) :
    ∃! ab : ℝ × ℝ, ∃ ξ : Fin 4 → ℝ, h + gaugeShift ω ξ = ab.1 • hPlus + ab.2 • hCross := by
  sorry

end Coelestis.GeneralRelativity
