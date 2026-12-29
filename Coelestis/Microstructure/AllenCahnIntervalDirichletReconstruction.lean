import PDE.Analysis.Fourier.SineSeries.IntervalData
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# MK-14 · Classical spatial reconstruction from Dirichlet sine coefficients

For continuous right-hand side, take two interval primitives and
adjust by an affine term so the resulting profile vanishes at both
unit-interval endpoints. This gives a twice continuously differentiable
Dirichlet inverse. The verified PDEAtlas twice-integrated sine identity
and Fourier completeness identify any other continuous zero-trace
profile with the same second-derivative sine coefficients.

This is a spatial reconstruction at a fixed time. Its use in the
forced Allen–Cahn evolution still needs a continuous right-hand-side
representative from frozen-source cancellation and a time derivative.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries PDE.Representations
open scoped ENNReal Topology Interval ContDiff

namespace Coelestis.Microstructure

/-- Twice integrate the forcing and remove its affine boundary trace. -/
noncomputable def allenCahnUnitDirichletInverse (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, g z) -
    x * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, g z)

set_option maxHeartbeats 900000 in
/-- The unit Dirichlet inverse has classical second derivative equal
to its continuous input. -/
theorem allenCahn_unit_dirichlet_inverse_classical (g : ℝ → ℝ) (hg : Continuous g) :
    let w := allenCahnUnitDirichletInverse g
    ContDiff ℝ 2 w ∧ w 0 = 0 ∧ w 1 = 0 ∧ deriv (deriv w) = g := by
  let G := fun y : ℝ => ∫ z in (0 : ℝ)..y, g z
  let a := ∫ y in (0 : ℝ)..1, G y
  let w := allenCahnUnitDirichletInverse g
  have hG (y : ℝ) : HasDerivAt G (g y) y := (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hGC : Continuous G := continuous_iff_continuousAt.mpr fun y => (hG y).continuousAt
  have hW (x : ℝ) : HasDerivAt w (G x - a) x := by
    change HasDerivAt (fun r => (∫ y in (0 : ℝ)..r, G y) - r * a) (G x - a) x
    have hAffine : HasDerivAt (fun r => r * a) a x := by
      simpa only [one_mul] using (hasDerivAt_id' x).mul_const a
    exact (hGC.integral_hasStrictDerivAt 0 x).hasDerivAt.sub hAffine
  have hDeriv : deriv w = fun x => G x - a := funext fun x => (hW x).deriv
  have hSecond (x : ℝ) : HasDerivAt (deriv w) (g x) x := by
    rw [hDeriv]
    exact (hG x).sub_const a
  have hSecondEq : deriv (deriv w) = g := funext fun x => (hSecond x).deriv
  have hCFirst : ContDiff ℝ 1 (deriv w) := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hSecond x).differentiableAt, by rw [hSecondEq]; exact hg⟩
  have hCTwo : ContDiff ℝ 2 w := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hW x).differentiableAt, by simp, hCFirst⟩
  exact ⟨hCTwo, by simp [allenCahnUnitDirichletInverse], by simp [allenCahnUnitDirichletInverse],
    hSecondEq⟩

set_option maxHeartbeats 1300000 in
/-- A continuous zero-trace profile with the sine coefficients of a
continuous second derivative agrees with the classical inverse. -/
theorem allenCahn_unit_dirichlet_reconstruct (u g : ℝ → ℝ)
    (hu : ContinuousOn u (Icc 0 1)) (huZero : u 0 = 0) (huOne : u 1 = 0)
    (hg : Continuous g)
    (hMode : ∀ k : ℤ, ((k : ℝ) * Real.pi) ^ 2 *
        (∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)) =
      -(∫ x in (0 : ℝ)..1, g x * Real.sin ((k : ℝ) * Real.pi * x))) :
    EqOn u (allenCahnUnitDirichletInverse g) (Icc 0 1) ∧
      ContDiffOn ℝ 2 u (Icc 0 1) ∧ EqOn (deriv (deriv u)) g (Ioo 0 1) := by
  let w := allenCahnUnitDirichletInverse g
  obtain ⟨hw, hwZero, hwOne, hDeriv⟩ := allenCahn_unit_dirichlet_inverse_classical g hg
  have hwC : ContinuousOn w (Icc 0 1) := hw.continuous.continuousOn
  have hWithin : EqOn (derivWithin (derivWithin w (Icc 0 1)) (Icc 0 1)) g (Ioo 0 1) := by
    intro x hx
    have hLocal : derivWithin w (Icc 0 1) =ᶠ[𝓝 x] deriv w := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    calc
      _ = deriv (derivWithin w (Icc 0 1)) x := derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
      _ = deriv (deriv w) x := hLocal.deriv_eq
      _ = g x := congrFun hDeriv x
  have hWSine (k : ℤ) : ((k : ℝ) * Real.pi) ^ 2 *
        (∫ x in (0 : ℝ)..1, w x * Real.sin ((k : ℝ) * Real.pi * x)) =
      -(∫ x in (0 : ℝ)..1, g x * Real.sin ((k : ℝ) * Real.pi * x)) := by
    have h := integral_sine_eq_neg_second_derivative hw.contDiffOn
      hwZero hwOne k
    have hi : (∫ x in (0 : ℝ)..1, derivWithin (derivWithin w (Icc 0 1)) (Icc 0 1) x *
        Real.sin ((k : ℝ) * Real.pi * x)) =
        ∫ x in (0 : ℝ)..1, g x * Real.sin ((k : ℝ) * Real.pi * x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      dsimp only
      rw [hWithin hx]
    rw [← hi]
    exact h
  have hSin (k : ℤ) : (∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)) =
      ∫ x in (0 : ℝ)..1, w x * Real.sin ((k : ℝ) * Real.pi * x) := by
    by_cases hZero : k = 0
    · simp [hZero]
    · have hFreq : ((k : ℝ) * Real.pi) ^ 2 ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (Int.cast_ne_zero.mpr hZero) Real.pi_ne_zero)
      exact mul_left_cancel₀ hFreq ((hMode k).trans (hWSine k).symm)
  let U := oddIntervalMap u hu huZero huOne
  let W := oddIntervalMap w hwC hwZero hwOne
  have hCoeff (k : ℤ) : AddCircle.fourierCoeff U k = AddCircle.fourierCoeff W k := by
    change AddCircle.fourierCoeff (oddIntervalMap u hu huZero huOne) k =
      AddCircle.fourierCoeff (oddIntervalMap w hwC hwZero hwOne) k
    rw [fourierCoeff_oddIntervalMap, fourierCoeff_oddIntervalMap, hSin]
  have hCircle : U = W := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    apply AddCircle.fourierBasis.repr.injective
    ext k
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U),
      AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle W)]
    exact hCoeff k
  have hEq : EqOn u w (Icc 0 1) := by
    intro x hx
    calc
      u x = oddRealPart U x := (oddRealPart_oddIntervalMap hu huZero huOne hx).symm
      _ = oddRealPart W x := by rw [hCircle]
      _ = w x := oddRealPart_oddIntervalMap hwC hwZero hwOne hx
  have hInterior : EqOn u w (Ioo 0 1) := hEq.mono Ioo_subset_Icc_self
  refine ⟨hEq, hw.contDiffOn.congr hEq, ?_⟩
  intro x hx
  exact ((hInterior.deriv isOpen_Ioo).deriv isOpen_Ioo hx).trans (congrFun hDeriv x)

end Coelestis.Microstructure
