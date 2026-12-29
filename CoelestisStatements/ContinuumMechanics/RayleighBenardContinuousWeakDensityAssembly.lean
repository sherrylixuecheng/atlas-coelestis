import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousWeakAssembly
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# FL-20 · Vertical Fourier approximation of reflected-layer tests

On the period-two reflected layer, the signed Fourier cutoffs of a
twice continuously differentiable vertical test converge with its first
and second vertical derivatives in normalized Haar L². The frequency
multiplier uses the physical vertical coordinate. Completeness and dominated
convergence give the same approximation in the spacetime L² derivative norms.
A Hölder L² pairing then extends the actual Cartesian weak equations from
one signed Fourier mode to any smooth periodic vertical factor multiplied
by a moving horizontal Schwartz test.
-/

set_option autoImplicit false
open MeasureTheory Set Filter LineDeriv
open scoped Topology ENNReal BigOperators NNReal InnerProductSpace lp SchwartzMap LineDeriv Laplacian

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

local notation "X" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => AddCircle.haarAddCircle (T := (2 : ℝ))
local notation "Vertical" => Lp ℂ 2 ν

/-- The modes kept by the symmetric cutoff in the period-two vertical variable. -/
def rayleighVerticalModes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Finite vertical Fourier synthesis as a vector in normalized Haar L². -/
noncomputable def rayleighVerticalCutoff (N : ℕ) (f : Vertical) : Vertical :=
  ∑ j ∈ rayleighVerticalModes N, AddCircle.fourierCoeff f j • AddCircle.fourierLp 2 j

/-- The Fourier cutoff and both of its classical normal derivatives converge
in L² to the test and its corresponding derivatives. The two derivative
identities differentiate the periodic lifts in the physical coordinate. -/
theorem rayleigh_vertical_smooth_cutoffs (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z) :
    let T := ContinuousMap.toLp 2 ν ℂ
    let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    Tendsto (fun N => rayleighVerticalCutoff N (T f)) atTop (𝓝 (T f)) ∧
    Tendsto (fun N => ∑ j ∈ rayleighVerticalModes N,
      (frequency j * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) atTop (𝓝 (T g)) ∧
    Tendsto (fun N => ∑ j ∈ rayleighVerticalModes N,
      ((frequency j)^2 * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) atTop (𝓝 (T h))
 := by
  sorry

/-- The same vertical cutoffs converge in spacetime L², expressed by the
integral of the squared vertical L² error. The outer measure can include
time and horizontal position, and no finite-measure assumption is needed. -/
theorem rayleigh_vertical_spacetime_cutoffs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → Vertical) (hf : MemLp f 2 μ) :
    Tendsto (fun N => ∫ w, ‖rayleighVerticalCutoff N (f w) - f w‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  sorry

/-- Each cutoff is a genuine trigonometric polynomial, with the first and
second derivatives given by multiplication of its coefficients by the
physical angular frequency and its square. -/
theorem rayleigh_vertical_cutoff_derivatives (N : ℕ) (a : ℤ → ℂ) (z : ℝ) :
    let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    let p (k : ℕ) (y : ℝ) := ∑ j ∈ rayleighVerticalModes N,
      ((frequency j)^k * a j) * AddCircle.fourier j (y : Circle₂)
    HasDerivAt (p 0) (p 1 z) z ∧ HasDerivAt (p 1) (p 2 z) z := by
  sorry

/-- A vertical weak functional continuous in the three L² test slots
extends from finite Fourier tests to a smooth periodic vertical test.
The three slots correspond to the test, its first derivative and its
second derivative. -/
theorem rayleigh_vertical_weak_test_limit (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z)
    (L : Vertical × Vertical × Vertical → ℂ) (hL : Continuous L)
    (hFinite : let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
      ∀ N : ℕ, L (rayleighVerticalCutoff N (ContinuousMap.toLp 2 ν ℂ f),
        ∑ j ∈ rayleighVerticalModes N, (frequency j * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j,
        ∑ j ∈ rayleighVerticalModes N, ((frequency j)^2 * AddCircle.fourierCoeff f j) • AddCircle.fourierLp 2 j) = 0) :
    L (ContinuousMap.toLp 2 ν ℂ f, ContinuousMap.toLp 2 ν ℂ g, ContinuousMap.toLp 2 ν ℂ h) = 0 := by
  sorry

/-- A bounded linear weak functional vanishing on each signed Fourier
mode and its derivative slots vanishes on every smooth periodic vertical
test with the corresponding derivative slots. -/
theorem rayleigh_vertical_weak_mode_density (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z)
    (L : Vertical × Vertical × Vertical →L[ℂ] ℂ)
    (hMode : let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
      ∀ j : ℤ, L (AddCircle.fourierLp 2 j, frequency j • AddCircle.fourierLp 2 j,
        (frequency j)^2 • AddCircle.fourierLp 2 j) = 0) :
    L (ContinuousMap.toLp 2 ν ℂ f, ContinuousMap.toLp 2 ν ℂ g, ContinuousMap.toLp 2 ν ℂ h) = 0 := by
  sorry

/-- Smooth vertical tests may vary with the outer spacetime parameter.
If the test and its two vertical derivatives are square integrable in
spacetime, the same cutoffs approximate all three in that norm. -/
theorem rayleigh_vertical_spacetime_smooth_cutoffs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f g h : Ω → C(Circle₂, ℂ))
    (hfg : ∀ w : Ω, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => f w (y : Circle₂)) (g w (z : Circle₂)) z)
    (hgh : ∀ w : Ω, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => g w (y : Circle₂)) (h w (z : Circle₂)) z)
    (hf : MemLp (fun w => ContinuousMap.toLp 2 ν ℂ (f w)) 2 μ)
    (hg : MemLp (fun w => ContinuousMap.toLp 2 ν ℂ (g w)) 2 μ)
    (hh : MemLp (fun w => ContinuousMap.toLp 2 ν ℂ (h w)) 2 μ) :
    let T := ContinuousMap.toLp 2 ν ℂ
    let frequency (j : ℤ) : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    let p (k N : ℕ) (w : Ω) : Vertical := ∑ j ∈ rayleighVerticalModes N,
      ((frequency j)^k * AddCircle.fourierCoeff (f w) j) • AddCircle.fourierLp 2 j
    Tendsto (fun N => ∫ w, ‖p 0 N w - T (f w)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ w, ‖p 1 N w - T (g w)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ w, ‖p 2 N w - T (h w)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  sorry

/-- The conjugate of the physical layer pairing, linear in the vertical
test. The horizontal factor and layer field appear conjugated, which
allows the same Fourier index in the weak equation and in the vertical test. -/
noncomputable def rayleighLayerVerticalPairing (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) : Vertical →L[ℂ] ℂ :=
  innerSL ℂ ((ContinuousLinearMap.lsmul ℂ ℂ (E := Vertical)).lpPairing μH 2 2 (φ.toLp 2) u)

/-- The layer test pairing is the conjugate of the horizontal integral of
the Schwartz test times the vertical L² inner product. -/
theorem rayleigh_layer_vertical_pairing_integral (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) (ψ : Vertical) :
    rayleighLayerVerticalPairing u φ ψ =
      starRingEnd ℂ (∫ x : X, φ x * ⟪ψ, u x⟫_ℂ ∂μH) := by
  sorry

/-- The Cartesian weak momentum and heat equations tested against a moving
horizontal Schwartz field and any twice continuously differentiable
periodic vertical factor. The pairing is the conjugate weak pairing; its
vertical derivatives are taken in the physical coordinate. -/
theorem rayleigh_continuous_layer_weak_smooth_vertical_test (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (φ φ' : ℝ → RayleighHorizontalTest)
    (hφ : ContinuousOn φ (Set.Icc a b)) (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (φ s).toLp 1) ((φ' t).toLp 1) t)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (f g h : C(Circle₂, ℂ))
    (hfg : ∀ z : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle₂)) (g (z : Circle₂)) z)
    (hgh : ∀ z : ℝ, HasDerivAt (fun y : ℝ => g (y : Circle₂)) (h (z : Circle₂)) z) :
    let T := ContinuousMap.toLp 2 ν ℂ
    let P := rayleighLayerVerticalPairing
    ∫ t in a..b, P (v t.toNNReal i.castSucc) (φ' t) (T f) +
      (∑ k : Fin 5, P (v t.toNNReal k) (rayleighLayerAdjointTests Pr Ra 0 i (φ t) k) (T f)) +
      (if i = 2 then P (v t.toNNReal 4) (φ t) (T g) else 0) +
      ((if i = 3 then 1 else Pr : ℝ) : ℂ) * P (v t.toNNReal i.castSucc) (φ t) (T h) = 0 := by
  sorry

end Coelestis.ContinuumMechanics
