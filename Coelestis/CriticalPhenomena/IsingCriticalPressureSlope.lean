import Coelestis.CriticalPhenomena.KramersWannierGridDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# CP-04 · Pressure differentiability at the self-dual Ising coupling

In the isotropic, zero-field square-lattice Onsager formula, put
`s = sinh (2K)` and `u = (s - 1) / √s`. The dispersion becomes
`arcosh (2 + u² - cos (2πt))`. At `u = 0` the momentum endpoints
are singular. Away from them the derivative in `u` is zero. A uniform
bound on the difference quotients permits integration of this derivative.

Consequently, if the square-grid pressure is identified with the Onsager
integral near the self-dual point, its derivative there is `√2`,
coming entirely from the explicit `log (2 sinh (2K)) / 2` term. The
spectral argument that identifies the physical pressure remains separate.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Coelestis.CriticalPhenomena

/-- The ordered or disordered Onsager dispersion written in the signed mass coordinate. -/
noncomputable def isingMassDispersion (u t : ℝ) : ℝ :=
  Real.arcosh (2 + u ^ 2 - Real.cos (2 * Real.pi * t))

private theorem arcosh_square_increment_bound {x : ℝ} (hx : 1 ≤ x) (u : ℝ) :
    0 ≤ Real.arcosh (x + u ^ 2) - Real.arcosh x ∧
    Real.arcosh (x + u ^ 2) - Real.arcosh x ≤ 2 * |u| := by
  have hArg : 1 ≤ x + u ^ 2 := by linarith [sq_nonneg u]
  refine ⟨sub_nonneg.2 ((Real.arcosh_le_arcosh (by linarith) (by linarith)).2
    (by linarith [sq_nonneg u])), ?_⟩
  have hs : |u| ≤ Real.sinh |u| := Real.self_le_sinh_iff.mpr (abs_nonneg u)
  have hs2 : u ^ 2 ≤ Real.sinh |u| ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hs 2
  have hb : 1 + u ^ 2 ≤ Real.cosh (2 * |u|) := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    linarith [sq_nonneg (Real.sinh |u|)]
  have hMul : 0 ≤ (x - 1) * (Real.cosh (2 * |u|) - 1) := by
    exact mul_nonneg (sub_nonneg.mpr hx) (by linarith [sq_nonneg u])
  have hSinh : 0 ≤ Real.sinh (Real.arcosh x) * Real.sinh (2 * |u|) := by
    exact mul_nonneg (Real.sinh_nonneg_iff.mpr (Real.arcosh_nonneg hx))
      (Real.sinh_nonneg_iff.mpr (by positivity))
  have hCosh : x + u ^ 2 ≤ Real.cosh (Real.arcosh x + 2 * |u|) := by
    rw [Real.cosh_add, Real.cosh_arcosh hx]
    nlinarith
  have hLe := (Real.arcosh_le_arcosh (by linarith : 0 < x + u ^ 2)
    (Real.cosh_pos _)).2 hCosh
  rw [Real.arcosh_cosh (by
    positivity [Real.arcosh_nonneg hx] : 0 ≤ Real.arcosh x + 2 * |u|)] at hLe
  linarith

private theorem massDispersion_continuous (u : ℝ) : Continuous (isingMassDispersion u) := by
  unfold isingMassDispersion
  exact Real.continuousOn_arcosh.comp_continuous (by fun_prop) fun t => by
    change 1 ≤ 2 + u ^ 2 - Real.cos (2 * Real.pi * t)
    linarith [sq_nonneg u, Real.cos_le_one (2 * Real.pi * t)]

private theorem massDispersion_slope_bound (u t : ℝ) :
    ‖slope (fun v => isingMassDispersion v t) 0 u‖ ≤ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  have hArg : 1 ≤ 2 - Real.cos (2 * Real.pi * t) := by
    linarith [Real.cos_le_one (2 * Real.pi * t)]
  have h := arcosh_square_increment_bound hArg u
  have hInc : 0 ≤ isingMassDispersion u t - isingMassDispersion 0 t ∧
      isingMassDispersion u t - isingMassDispersion 0 t ≤ 2 * |u| := by
    unfold isingMassDispersion
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_add_eq_add_sub] using h
  rw [slope_def_field, sub_zero, Real.norm_eq_abs, abs_div, abs_of_nonneg hInc.1]
  exact (div_le_iff₀ (abs_pos.mpr hu)).mpr hInc.2

/-- The momentum average of the Onsager dispersion has zero first derivative at zero mass. -/
theorem ising_massDispersion_integral_hasDerivAt :
    HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..1, isingMassDispersion u t) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope.2
  have hA (u : ℝ) : Continuous (fun t => slope (fun v => isingMassDispersion v t) 0 u) := by
    simp only [slope_def_field, sub_zero]
    exact ((massDispersion_continuous u).sub (massDispersion_continuous 0)).div_const u
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      Tendsto (slope (fun v => isingMassDispersion v t) 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht₁ ht
    rw [uIoc_of_le zero_le_one] at ht
    have hAngle : Real.cos (2 * Real.pi * t) < 1 := by
      apply (Real.cos_le_one _).lt_of_ne
      intro heq
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, lt_of_le_of_ne ht.2 ht₁])] at heq
      have hpos : 0 < 2 * Real.pi * t := by positivity [ht.1, Real.pi_pos]
      linarith
    have hIn : HasDerivAt (fun u : ℝ => 2 + u ^ 2 - Real.cos (2 * Real.pi * t)) 0 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 2).sub
        (hasDerivAt_const (0 : ℝ) (Real.cos (2 * Real.pi * t))) using 1 <;> first | rfl | simp
    have hx : 2 + (0 : ℝ) ^ 2 - Real.cos (2 * Real.pi * t) ∈ Ioi (1 : ℝ) := by
      rw [mem_Ioi]
      norm_num
      linarith
    have hPoint := (Real.hasDerivAt_arcosh hx).comp (0 : ℝ) hIn
    have hPoint' : HasDerivAt (fun u => isingMassDispersion u t) 0 0 := by
      exact hPoint.congr_deriv (mul_zero _)
    exact hPoint'.tendsto_slope
  have hInt := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun _ => (0 : ℝ))
    (F := fun u t => slope (fun v => isingMassDispersion v t) 0 u)
    (fun _ => 2)
    (Eventually.of_forall fun u => (hA u).aestronglyMeasurable)
    (Eventually.of_forall fun u => ae_of_all _ fun t _ => massDispersion_slope_bound u t)
    intervalIntegrable_const hAE
  simp only [intervalIntegral.integral_zero] at hInt
  refine hInt.congr fun u => ?_
  simp only [slope_def_field, sub_zero]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((massDispersion_continuous u).intervalIntegrable 0 1)
    ((massDispersion_continuous 0).intervalIntegrable 0 1)]

/-- A local Onsager integral identification implies the exact pressure derivative at the
self-dual coupling. The input is the integral identity on an open neighborhood. -/
theorem sqGridFreeEnergy_hasDerivAt_critical_of_onsager
    (hOnsager : ∀ᶠ K in 𝓝 criticalCoupling,
      sqGridFreeEnergy K = Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t)) :
    HasDerivAt sqGridFreeEnergy (Real.sqrt 2) criticalCoupling := by
  let s (K : ℝ) := Real.sinh (2 * K)
  let mass (K : ℝ) := (s K - 1) / Real.sqrt (s K)
  have hscrit : s criticalCoupling = 1 := sinh_two_mul_criticalCoupling
  have hc : 0 < criticalCoupling := criticalCoupling_pos
  have hmass0 : mass criticalCoupling = 0 := by simp [mass, hscrit]
  have hmass : DifferentiableAt ℝ mass criticalCoupling := by
    have hSPos : 0 < s criticalCoupling := by rw [hscrit]; norm_num
    have hSD : DifferentiableAt ℝ s criticalCoupling := by unfold s; fun_prop
    exact (hSD.sub (differentiableAt_const (1 : ℝ))).div (hSD.sqrt hSPos.ne')
      (Real.sqrt_ne_zero'.2 hSPos)
  have hDisp :
      HasDerivAt (fun K => ∫ t in (0 : ℝ)..1, isingMassDispersion (mass K) t)
        0 criticalCoupling := by
    have hAt : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..1, isingMassDispersion u t)
        0 (mass criticalCoupling) := by
      rw [hmass0]
      exact ising_massDispersion_integral_hasDerivAt
    exact (hAt.comp criticalCoupling hmass.hasDerivAt).congr_deriv (zero_mul _)
  have hS : HasDerivAt s (2 * Real.cosh (2 * criticalCoupling)) criticalCoupling :=
    ((Real.hasDerivAt_sinh (2 * criticalCoupling)).comp criticalCoupling
      ((hasDerivAt_id criticalCoupling).const_mul 2)).congr_deriv (by ring)
  have hCosh : Real.cosh (2 * criticalCoupling) = Real.sqrt 2 := by
    have hsquare := Real.cosh_sq (2 * criticalCoupling)
    change Real.sinh (2 * criticalCoupling) = 1 at hscrit
    rw [hscrit] at hsquare
    have hnonneg := (Real.cosh_pos (2 * criticalCoupling)).le
    symm
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) hnonneg).2 (by linarith)
  have hLog :
      HasDerivAt (fun K => Real.log (2 * s K) / 2) (Real.sqrt 2) criticalCoupling := by
    have h := ((hS.const_mul 2).log (by rw [hscrit]; norm_num)).div_const 2
    convert h using 1
    rw [hscrit, hCosh]
    ring
  convert (hLog.add (hDisp.const_mul (1 / 2))).congr_of_eventuallyEq ?_ using 1
  · ring
  · filter_upwards [hOnsager, Ioi_mem_nhds hc] with K hK hpos
    rw [hK]
    congr 2
    apply intervalIntegral.integral_congr
    intro t _
    symm
    unfold isingMassDispersion onsagerDispersion mass
    change Real.arcosh (2 + ((s K - 1) / Real.sqrt (s K)) ^ 2 -
      Real.cos (2 * Real.pi * t)) = Real.arcosh (s K + 1 / s K - Real.cos (2 * Real.pi * t))
    have hsPos : 0 < s K := Real.sinh_pos_iff.mpr (mul_pos (by norm_num) (mem_Ioi.1 hpos))
    rw [div_pow, Real.sq_sqrt hsPos.le]
    congr 1
    field_simp [hsPos.ne']
    ring

end Coelestis.CriticalPhenomena
