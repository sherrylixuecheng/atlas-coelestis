import GravityInLean.Birkhoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Birkhoff's theorem on a signed diagonal areal chart (GR-10 extension)

The supplied open time and radius intervals contain a reference point. The metric is
`-A(t,r) dt² + B(t,r) dr² + r² dΩ²`, with twice continuously differentiable nonzero coefficients.
Away from the angular poles the angular entries are positive, and `A * B > 0` gives the
Lorentzian signature `(-+++)`. Both the exterior and the interior signs are allowed.
This is a diagonal areal-chart result, with the initial chart supplied as a hypothesis.

The GravityInLean vacuum characterization gives `B = f⁻¹` and `A = k(t) f`, where
`f = 1 - 2 M / r`. The product `A * B` gives a positive `k` in either sign sector.
Integrating `√k` gives the coordinate relabelling, with radius and angles fixed.
The diagonal chart omits the Schwarzschild horizon, as follows from the nonzero radial coefficient.
The integration argument follows `GravityInLean.birkhoff_resetClocks` for the exterior.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GravityInLean Set

/-- A vacuum Lorentzian diagonal areal chart admits a strictly increasing Schwarzschild coordinate
relabeling of `t` on the whole time interval, including when the radial coordinate is timelike.
The equality holds on every tangent vector under the derivative of the relabelling. -/
theorem birkhoff_signed_areal_clock {A B : ℝ → ℝ → ℝ} {J I : Set ℝ} {t₀ r₀ : ℝ}
    (h : Setting A B J I) (ht₀ : t₀ ∈ J) (hr₀ : r₀ ∈ I)
    (hLorentz : ∀ t ∈ J, ∀ r ∈ I, 0 < A t r * B t r) (hVacuum : IsEmptyOn A B J I) :
    ∃ M : ℝ, ∃ T : ℝ → ℝ,
      T t₀ = 0 ∧ ContDiffOn ℝ 1 T J ∧ StrictMonoOn T J ∧
      (∀ t ∈ J, 0 < deriv T t) ∧ (∀ r ∈ I, r ≠ 2 * M) ∧
      ∀ x : Coords 4, x 0 ∈ J → x 1 ∈ I → ∀ v : Coords 4,
        stepLength (changingG A B) x v =
          stepLength (roundG (schwA M) (schwB M)) (resetTime T x)
            (fderiv ℝ (resetTime T) x v) := by
  obtain ⟨M, k, hCoeffs⟩ := (birkhoff h).mp hVacuum
  have hLapse : ∀ r ∈ I, schwA M r ≠ 0 := by
    intro r hr hZero
    have eqB := (hCoeffs t₀ ht₀ r hr).1
    change B t₀ r = (schwA M r)⁻¹ at eqB
    exact h.B_ne t₀ ht₀ r hr (by simpa [hZero] using eqB)
  have hProduct : ∀ t ∈ J, ∀ r ∈ I, A t r * B t r = k t := by
    intro t ht r hr
    obtain ⟨eqB, eqA⟩ := hCoeffs t ht r hr
    rw [eqA, eqB]
    change k t * schwA M r * (schwA M r)⁻¹ = k t
    rw [mul_assoc, mul_inv_cancel₀ (hLapse r hr), mul_one]
  have hDensityPos : ∀ t ∈ J, 0 < Real.sqrt (k t) := by
    intro t ht
    exact Real.sqrt_pos.2 (hProduct t ht r₀ hr₀ ▸ hLorentz t ht r₀ hr₀)
  have hProductCont : ContinuousOn (fun t => A t r₀ * B t r₀) J := by
    intro t ht
    exact ((h.smoothA t ht r₀ hr₀).slopeT.continuousAt.mul
      (h.smoothB t ht r₀ hr₀).slopeT.continuousAt).continuousWithinAt
  have hDensityCont : ContinuousOn (fun t => Real.sqrt (k t)) J :=
    Real.continuous_sqrt.comp_continuousOn (hProductCont.congr fun t ht => (hProduct t ht r₀ hr₀).symm)
  let T (u : ℝ) := ∫ s in t₀..u, Real.sqrt (k s)
  have hT : ∀ t ∈ J, HasDerivAt T (Real.sqrt (k t)) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right
      ((hDensityCont.mono (h.onePieceJ.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hDensityCont.stronglyMeasurableAtFilter h.openJ t ht)
      (hDensityCont.continuousAt (h.openJ.mem_nhds ht))
  have hDerivPos : ∀ t ∈ J, 0 < deriv T t := by
    intro t ht
    rw [(hT t ht).deriv]
    exact hDensityPos t ht
  have hTimeSmooth : ContDiffOn ℝ 1 T J := by
    apply (contDiffOn_one_iff_derivWithin h.openJ.uniqueDiffOn).2
    refine ⟨fun t ht => (hT t ht).differentiableAt.differentiableWithinAt, ?_⟩
    exact hDensityCont.congr fun t ht => (hT t ht).hasDerivWithinAt.derivWithin
      (h.openJ.uniqueDiffWithinAt ht)
  refine ⟨M, T, by simp [T], hTimeSmooth, ?_, hDerivPos, ?_, ?_⟩
  · exact strictMonoOn_of_deriv_pos h.onePieceJ.ordConnected.convex hTimeSmooth.continuousOn
      fun t ht => hDerivPos t (interior_subset ht)
  · intro r hr hHorizon
    have hRadius : r ≠ 0 := (h.pos r hr).ne'
    apply hLapse r hr
    unfold schwA
    rw [← hHorizon, div_self hRadius, sub_self]
  · intro x ht hr v
    have hPush : fderiv ℝ (resetTime T) x v = resetStep T x v := by
      let proj (i : Fin 4) : Coords 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
      let D (i : Fin 4) := if i = 0 then deriv T (x 0) • proj 0 else proj i
      have hDifferential : HasFDerivAt (resetTime T) (ContinuousLinearMap.pi D) x := by
        apply hasFDerivAt_pi.2
        intro i
        by_cases hi : i = 0
        · subst i
          simpa [D, resetTime, proj, Function.comp_def] using
            (hT (x 0) ht).differentiableAt.hasDerivAt.comp_hasFDerivAt x (proj 0).hasFDerivAt
        · simpa [D, resetTime, hi, proj] using hasFDerivAt_apply (𝕜 := ℝ) i x
      rw [hDifferential.fderiv]
      ext i
      by_cases hi : i = 0
      · subst i
        simp [D, resetStep, proj]
      · simp [D, resetStep, hi, proj]
    rw [hPush, stepLength_changing, stepLength_round]
    have hScale : deriv T (x 0) ^ 2 = k (x 0) := by
      rw [(hT (x 0) ht).deriv]
      exact Real.sq_sqrt (Real.sqrt_pos.1 (hDensityPos (x 0) ht)).le
    simp [resetTime, resetStep]
    rw [(hCoeffs (x 0) ht (x 1) hr).1, (hCoeffs (x 0) ht (x 1) hr).2, mul_pow, hScale]
    ring

end Coelestis.GeneralRelativity
