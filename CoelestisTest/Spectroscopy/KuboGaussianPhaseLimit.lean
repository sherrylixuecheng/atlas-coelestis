import Coelestis.Spectroscopy.KuboGaussianPhaseLimit

/-! # SP-21 tests

* `gaussian_law_of_dominated_ae_limit` (SP-21.1) on a non-degenerate example: under the standard
  normal law on `ℝ`, the Gaussian variables `(1 + 1/(n+1)) ω` are dominated by `2ω` and converge
  to `ω`.
* `kubo_gaussian_process_dephasing` with every hypothesis discharged for the zero frequency
  process (`Δ = 0`, `τ = 1`, `t = 1`): the Gaussian-process hypothesis, quadrature, domination,
  integrability, centring and covariance are all proved, and the phase factor is `1`.
* The original empty-quadrature example is kept. -/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P) :
    HasGaussianLaw (kuboRandomPhase X 0) P := by
  refine kubo_random_phase_gaussian_of_quadrature P X hX 0 (fun _ => ∅)
    (fun _ _ => 0) (fun _ => 0) (memLp_const 0) ?_ ?_
  · exact Eventually.of_forall (fun ω n => by simp)
  · exact Eventually.of_forall (fun ω => by
      simpa [kuboRandomPhase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

/-! ### SP-21.1 on the standard normal law -/

private noncomputable abbrev stdNormal : Measure ℝ := gaussianReal 0 1

private theorem stdNormal_id : HasGaussianLaw (id : ℝ → ℝ) stdNormal :=
  IsGaussian.hasGaussianLaw_id

example : HasGaussianLaw (id : ℝ → ℝ) stdNormal := by
  refine gaussian_law_of_dominated_ae_limit stdNormal
    (fun n ω => (1 + 1 / ((n : ℝ) + 1)) • id ω) id (fun ω => (2 : ℝ) • id ω)
    (fun n => stdNormal_id.fun_smul _) (stdNormal_id.fun_smul 2).memLp_two ?_ ?_
  · refine Eventually.of_forall fun ω n => ?_
    show ‖(1 + 1 / ((n : ℝ) + 1)) • id ω‖ ≤ ‖(2 : ℝ) • id ω‖
    rw [norm_smul, norm_smul]
    gcongr
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) by positivity),
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  · refine Eventually.of_forall fun ω => ?_
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const (id ω)
    simpa using h

/-! ### Full dephasing theorem for the zero frequency process -/

private theorem zeroProcess (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGaussianProcess (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) P where
  hasGaussianLaw I :=
    { aemeasurable :=
        show AEMeasurable (fun _ : ℝ => I.restrict (fun _ : ℝ => (0 : ℝ))) P from aemeasurable_const
      isGaussian_map := by
        show IsGaussian (P.map (fun _ : ℝ => I.restrict (fun _ : ℝ => (0 : ℝ))))
        rw [Measure.map_const, measure_univ, one_smul]
        infer_instance }

/-- Headline theorem (SP-21) with all hypotheses discharged: `X = 0`, `Δ = 0`. -/
example :
    (∫ ω, Complex.exp (Complex.I *
        (kuboRandomPhase (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) 1 ω : ℂ)) ∂stdNormal) =
      (Real.exp (-((0 : ℝ) ^ 2 * 1 ^ 2 * (Real.exp (-1 / 1) + 1 / 1 - 1))) : ℂ) := by
  refine kubo_gaussian_process_dephasing stdNormal (fun _ _ => 0) (zeroProcess stdNormal) 0
    one_pos zero_le_one (fun _ => ∅) (fun _ _ => 0) (fun _ => 0) (memLp_const 0)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun ω n => by simp)
  · exact Eventually.of_forall (fun ω => by
      simpa [kuboRandomPhase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  · simp
  · simp
  · intro u
    simp
  · intro u v
    simp

/-- Known answer: the zero-variance phase factor is `1`. -/
example : Real.exp (-((0 : ℝ) ^ 2 * 1 ^ 2 * (Real.exp (-1 / 1) + 1 / 1 - 1))) = 1 := by
  simp

/-- Known answer: the Kubo factor vanishes at `t = 0` for any `Δ`, `τ`. -/
example (Δ τ : ℝ) :
    Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-0 / τ) + 0 / τ - 1))) = 1 := by
  simp

end CoelestisTest.Spectroscopy
