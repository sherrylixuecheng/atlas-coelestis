import Coelestis.Microstructure.AllenCahnIntervalModeTime
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# MK-14 · Time derivative from a continuous modal right-hand side

A jointly continuous representative of the forced heat right-hand
side determines the derivative of the jointly continuous Duhamel
profile. Integrating in the space of continuous circle profiles and
applying each continuous Fourier coordinate map identifies the
primitive with the Duhamel trajectory. The time derivative in the
sup norm follows from the fundamental theorem of calculus, with
one-sided derivatives at the two endpoints.

The result uses an explicitly supplied continuous representative
of the modal right-hand side. That continuity is a separate step in
the radial existence argument.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle
open scoped ENNReal Topology Interval

namespace Coelestis.Microstructure

/-- A jointly continuous modal right-hand side is the time derivative
of the continuous Duhamel profile in the uniform spatial norm. -/
theorem allenCahn_interval_duhamel_time_derivative (ell T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (U H : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ))
    (hU : ∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ (U.curry t) =
      allenCahnIntervalDuhamel ell g t)
    (hH : ∀ (t : Icc (0 : ℝ) T) (k : ℤ), AddCircle.fourierCoeff (H.curry t) k =
      allenCahnIntervalFourier (g t) k -
      ((((k : ℝ) * Real.pi / ell) ^ 2 : ℝ) : ℂ) *
        allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s : ℝ => U.curry (projIcc 0 T hT s))
        (H.curry t) (Icc 0 T) t := by
  let A := AddCircle (2 : ℝ)
  let L : C(A, ℂ) →L[ℂ] AllenCahnIntervalL2 :=
    ContinuousMap.toLp (α := A) (p := 2) haarAddCircle ℂ
  let F : ℝ → C(A, ℂ) := fun s => H.curry (projIcc 0 T hT s)
  let P : ℝ → C(A, ℂ) := fun t => ∫ s in (0 : ℝ)..t, F s
  have hF : Continuous F := H.curry.continuous.comp continuous_projIcc
  have hCurve := (allenCahn_interval_duhamel_continuous ell T g hg).1
  have hZero := (allenCahn_interval_duhamel_continuous ell T g hg).2
  have hIntegral (t : Icc (0 : ℝ) T) : P t = U.curry t := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) haarAddCircle
    apply AddCircle.fourierBasis.repr.injective
    ext k
    let Ck : AllenCahnIntervalL2 →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp
        AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap
    let Mk : C(A, ℂ) →L[ℂ] ℂ := Ck.comp L
    let m := fun s : ℝ => allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g s) k
    change Mk (∫ s in (0 : ℝ)..(t : ℝ), F s) = Ck (L (U.curry t))
    change _ = Ck (ContinuousMap.toLp 2 haarAddCircle ℂ (U.curry t))
    rw [hU t, ← Mk.intervalIntegral_comp_comm (hF.intervalIntegrable 0 t)]
    have hCoef (s : ℝ) (hs : s ∈ Icc 0 T) :
        Mk (F s) = allenCahnIntervalFourier (g s) k -
          ((((k : ℝ) * Real.pi / ell) ^ 2 : ℝ) : ℂ) * m s := by
      let ts : Icc (0 : ℝ) T := ⟨s, hs⟩
      have he : projIcc 0 T hT s = ts := projIcc_of_mem hT hs
      change allenCahnIntervalFourier (L (H.curry (projIcc 0 T hT s))) k = _
      rw [he, allenCahnIntervalFourier, AddCircle.fourierBasis_repr]
      rw [AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle (H.curry ts))]
      exact hH ts k
    have hOn : ContinuousOn m (Icc (0 : ℝ) t) :=
      (Ck.continuous.comp_continuousOn hCurve).mono (Icc_subset_Icc_right t.property.2)
    have hPrim : (∫ s in (0 : ℝ)..(t : ℝ), Mk (F s)) = m t - m 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1 hOn ?_
        ((Mk.continuous.comp hF).intervalIntegrable 0 t)
      intro s hs
      rw [hCoef s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
      have hMode := allenCahn_interval_duhamel_mode_hasDerivWithinAt ell s hs.1.le g hg k
      exact hMode.mono (fun r hr => hs.1.le.trans (le_of_lt hr))
    change (∫ s in (0 : ℝ)..(t : ℝ), Mk (F s)) = m t
    have hmZero : m 0 = 0 := by simp [m, hZero, allenCahnIntervalFourier]
    simpa only [hmZero, sub_zero] using hPrim
  intro t
  have hFTC : HasDerivAt P (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hId : projIcc 0 T hT t = t := projIcc_of_mem hT t.property
  change HasDerivWithinAt (fun s : ℝ => U.curry (projIcc 0 T hT s))
    (H.curry t) (Icc 0 T) t
  have hAt : F t = H.curry t := congrArg H.curry hId
  apply (hFTC.congr_deriv hAt).hasDerivWithinAt.congr_of_mem _ t.property
  intro s hs
  have he : projIcc 0 T hT s = (⟨s, hs⟩ : Icc (0 : ℝ) T) := projIcc_of_mem hT hs
  rw [he]
  exact (hIntegral ⟨s, hs⟩).symm

end Coelestis.Microstructure
