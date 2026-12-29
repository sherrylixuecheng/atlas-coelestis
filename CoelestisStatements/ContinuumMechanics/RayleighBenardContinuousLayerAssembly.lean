import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousPlateAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousVerticalAssembly

/-!
# FL-20 · Continuous horizontal positive-mode trajectories on the layer

Inverse mixed Plancherel constructs the Cartesian velocity, temperature and
pressure on the horizontally infinite reflected layer from arbitrary
positive-mode L² data. The velocity and temperature parities are encoded
by the normalized sine and cosine modes. The vertical constant transverse
sector has its own scalar heat evolution.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory AddCircle
open scoped BigOperators ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Reconstruct actual continuous-horizontal velocity, temperature and pressure
on the doubled layer from arbitrary kinetic positive-mode data. The first two
velocity components and pressure are even. Vertical velocity and temperature
are odd. This construction is the positive vertical sector. -/
theorem rayleigh_continuous_positive_layer (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Layer := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let LayerFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Fin 5 → Layer, Continuous v ∧ ∀ t : ℝ≥0,
      ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ i : Fin 5,
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v t i) ξ)
        let mode (n : ℕ) := rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • ξ, n)
            (rayleighPositivePack (fun k => Fourier (u₀ k) ξ n)))
        let a (n : ℕ) := ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j * mode n j
        c 0 = 0 ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a n ∧
          c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a n := by
  sorry

set_option maxHeartbeats 1500000 in
/-- Cartesian initial values in the continuous horizontal layer are attained
by a strongly continuous Fourier evolution. Initial compatibility is expressed
in terms of the mixed Plancherel coefficients: horizontal velocities are even,
vertical velocity and temperature are odd, and velocity is solenoidal. -/
theorem rayleigh_continuous_cartesian_layer_initial_value (Pr Ra : ℝ) (hPr : 0 ≤ Pr) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Layer := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let LayerFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v₀ : Fin 4 → Layer,
      (∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
        let c (i : Fin 4) := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v₀ i) η)
        let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
        ∀ j : ℤ,
          (∀ i : Fin 4, c i (-j) = if i = 2 ∨ i = 3 then -c i j else c i j) ∧
          (ξ 0 : ℂ) * c 0 j + (ξ 1 : ℂ) * c 1 j + (((j : ℝ) * Real.pi : ℝ) : ℂ) * c 2 j = 0) →
      ∃ (u₀ : Fin 3 → H) (v : ℝ≥0 → Fin 5 → Layer), Continuous v ∧
        (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧ ∀ t : ℝ≥0,
        ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ i : Fin 5,
          let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v t i) η)
          let mode (n : ℕ) := rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
              (rayleighPositivePack (fun k => Fourier (u₀ k) η n)))
          let a (n : ℕ) := ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η, n) i j * mode n j
          (c 0 = if h : i.val < 2 then
            rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) η
              ((AddCircle.fourierBasis (T := (2 : ℝ))).repr
                (LayerFourier (v₀ ⟨i.val, h.trans (by decide)⟩) η) 0)
              else 0) ∧
          ∀ n : ℕ,
            c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a n ∧
            c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a n := by
  sorry

end Coelestis.ContinuumMechanics
