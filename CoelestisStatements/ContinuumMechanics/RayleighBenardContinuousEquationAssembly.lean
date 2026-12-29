import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousLayerAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly

/-!
# FL-20 · Continuous layer equations in mixed Fourier variables

The actual Cartesian L² trajectory has mixed Fourier representatives that
solve the divergence, momentum, temperature, and pressure equations. The
signed vertical frequencies use the normalized reflected sine/cosine phases.
Vertical index zero has horizontal heat evolution and zero pressure gauge.
The representatives also give uniqueness for the Fourier solution class.
Equivalence to the weak equations tested in physical space is separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory AddCircle
open scoped BigOperators ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- One Cartesian Fourier trajectory, in the order of three velocities,
temperature and pressure. Wavenumbers are angular. -/
def RayleighLayerModeAt (x y z Pr Ra t : ℝ) (F : ℝ → Fin 5 → ℂ) : Prop :=
  let a := x ^ 2 + y ^ 2 + z ^ 2
  let U := fun τ => F τ 0
  let V := fun τ => F τ 1
  let W := fun τ => F τ 2
  let T := fun τ => F τ 3
  let P := F t 4
  (x : ℂ) * U t + (y : ℂ) * V t + (z : ℂ) * W t = 0 ∧
  HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * U t) t ∧
  HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * V t) t ∧
  HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * W t +
    ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
  HasDerivAt T (W t - (a : ℂ) * T t) t ∧
  (-(a : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t

variable [Fact (0 < (2 : ℝ))]

/-- Complex L² on the horizontal plane and the normalized doubled layer. -/
noncomputable abbrev RayleighContinuousLayer :=
  Lp (α := RayleighHorizontalFrequency) (Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))) 2

/-- The mixed Plancherel coefficient of a layer field. -/
noncomputable def rayleighLayerCoefficient (v : RayleighContinuousLayer)
    (η : RayleighHorizontalFrequency) (j : ℤ) : ℂ :=
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  (AddCircle.fourierBasis (T := (2 : ℝ))).repr
    ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical) v η) j

/-- An L² layer trajectory represented by the Cartesian Fourier equations.
There is a common full-measure set of horizontal frequencies for the
positive-time modal equations and continuity at the initial time. -/
def RayleighContinuousFourierEvolution (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ) : Prop :=
  Continuous v ∧
    (∀ t : ℝ≥0, ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ j i,
      rayleighLayerCoefficient (v t i) η j = F η j (t : ℝ) i) ∧
    ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
      let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
      ∀ j : ℤ,
        (∀ i : Fin 4, ContinuousOn (fun t => F η j t i.castSucc) (Set.Ici 0)) ∧
        ∀ t > 0, RayleighLayerModeAt (ξ 0) (ξ 1) ((j : ℝ) * Real.pi) Pr Ra t (F η j)

/-- Initial data on the reflected layer satisfy the free-plate Fourier parity
and the solenoidal constraint. -/
def RayleighCompatibleLayerData (v₀ : Fin 4 → RayleighContinuousLayer) : Prop :=
  ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
    let c (i : Fin 4) := rayleighLayerCoefficient (v₀ i) η
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    ∀ j : ℤ,
      (∀ i : Fin 4, c i (-j) = if i = 2 ∨ i = 3 then -c i j else c i j) ∧
      (ξ 0 : ℂ) * c 0 j + (ξ 1 : ℂ) * c 1 j + (((j : ℝ) * Real.pi : ℝ) : ℂ) * c 2 j = 0


set_option maxHeartbeats 1100000 in
/-- The same physical L² trajectory has both the explicit mixed Fourier
coefficients of the Cartesian layer construction and the Fourier evolution
witness. In particular the kinetic initial coefficients can be used to
prove regularity and trace facts for this trajectory. -/
theorem rayleigh_continuous_fourier_layer_exists_with_coefficients (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (v₀ : Fin 4 → RayleighContinuousLayer) (hComp : RayleighCompatibleLayerData v₀) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ (u₀ : Fin 3 → H) (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
      (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ),
      RayleighContinuousFourierEvolution Pr Ra v F ∧
      (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧ ∀ t : ℝ≥0,
        ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ i : Fin 5,
          let c := rayleighLayerCoefficient (v t i) η
          let mode (n : ℕ) := rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
              (rayleighPositivePack (fun k => Fourier (u₀ k) η n)))
          let a (n : ℕ) := ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η, n) i j * mode n j
          (c 0 = if h : i.val < 2 then
            rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) η
              (rayleighLayerCoefficient (v₀ ⟨i.val, h.trans (by decide)⟩) η 0)
              else 0) ∧
          ∀ n : ℕ,
            c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a n ∧
            c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a n := by
  sorry

/-- The actual L² layer trajectory for compatible data has representatives
solving the Cartesian Fourier equations at every vertical index, including
zero. The exceptional set is in horizontal Lebesgue frequency. -/
theorem rayleigh_continuous_fourier_layer_exists (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (v₀ : Fin 4 → RayleighContinuousLayer) (hComp : RayleighCompatibleLayerData v₀) :
    ∃ v F, RayleighContinuousFourierEvolution Pr Ra v F ∧ ∀ i : Fin 4, v 0 i.castSucc = v₀ i := by
  sorry

set_option maxHeartbeats 700000 in
/-- Velocity and temperature are unique on nonnegative time in the Fourier
solution class. Pressure is unique at positive times, since the horizontal
zero covector has Lebesgue measure zero. -/
theorem rayleigh_continuous_fourier_layer_unique (Pr Ra : ℝ)
    (v w : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F G : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (hG : RayleighContinuousFourierEvolution Pr Ra w G)
    (hInit : ∀ i : Fin 4, v 0 i.castSucc = w 0 i.castSucc) :
    (∀ (t : ℝ≥0) (i : Fin 4), v t i.castSucc = w t i.castSucc) ∧
      (∀ t : ℝ≥0, 0 < t → v t 4 = w t 4) := by
  sorry

end Coelestis.ContinuumMechanics
