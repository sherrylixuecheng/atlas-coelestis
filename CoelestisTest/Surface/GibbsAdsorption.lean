import Coelestis.Surface.GibbsAdsorption

/-!
# Tests for SF-08 · Gibbs adsorption isotherm and the Szyszkowski equation

1. **The hypotheses can hold together.**
   * SF-08.1: a surface excess energy linear in `(S^σ, A, n^σ)`,
     `U = T₀ S + γ₀ A + μa n₀ + μb n₁` on all states, is extensive and differentiable, and the
     constant path of unit area has intensive variables `(T₀, -γ₀, (μa, μb))`; every hypothesis of
     `interfacial_gibbs_duhem` holds (with constant `γ` and `μ`).
   * SF-08.2: the Szyszkowski curve with `γ₀ = R = T = Γ_max = K = 1`, the ideal-dilute
     `μ₂ = ln c`, `Γ₁ = 0` and `Γ₂ = 1/2` satisfy every hypothesis of
     `gibbs_adsorption_isotherm` at `c = 1`.
   * SF-08.4: the Szyszkowski curve itself satisfies every hypothesis of `szyszkowski_of_langmuir`.
2. **Known answers.** At the half-saturation concentration `c = 1/K` the Szyszkowski curve has
   Gibbs excess `Γ_max / 2` and tension `γ₀ - R T Γ_max ln 2`.
-/

namespace Coelestis.Surface.Test

open Filter Set ChemPaperLib.Thermodynamics.GibbsDuhem ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
open scoped Topology

/-- Linear surface excess energy `T₀ S + γ₀ A + μa n₀ + μb n₁`. -/
private noncomputable def linU (T₀ γ₀ μa μb : ℝ) : State (Fin 2) →L[ℝ] ℝ :=
  T₀ • ContinuousLinearMap.fst ℝ ℝ _ +
    γ₀ • ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)) +
    μa • ((ContinuousLinearMap.proj 0).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))) +
    μb • ((ContinuousLinearMap.proj 1).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private theorem linU_extensive (T₀ γ₀ μa μb : ℝ) : ExtensiveOn (linU T₀ γ₀ μa μb) univ where
  isOpen := isOpen_univ
  smul_mem := fun _ _ _ _ => mem_univ _
  map_smul := fun y _ a _ => by rw [map_smul, smul_eq_mul]

private theorem linU_intensive (T₀ γ₀ μa μb : ℝ) (y : State (Fin 2)) :
    intensiveVariables (linU T₀ γ₀ μa μb) y = (T₀, -γ₀, fun i => ![μa, μb] i) := by
  unfold intensiveVariables
  rw [ContinuousLinearMap.fderiv]
  ext i
  · simp [linU]
  · simp [linU]
  · fin_cases i <;> simp [linU]

/-- SF-08.1 non-vacuity: every hypothesis of `interfacial_gibbs_duhem` holds for the linear
energy along the constant unit-area path. -/
example (T₀ γ₀ μa μb c : ℝ) :
    HasDerivAt (fun _ : ℝ => γ₀)
      (-(((0, 1, fun _ => 0) : State (Fin 2)).2.2 0 / ((0, 1, fun _ => 0) : State (Fin 2)).2.1 * 0)
        - ((0, 1, fun _ => 0) : State (Fin 2)).2.2 1 / ((0, 1, fun _ => 0) : State (Fin 2)).2.1 * 0)
      c :=
  interfacial_gibbs_duhem (U := linU T₀ γ₀ μa μb) (linU_extensive T₀ γ₀ μa μb)
    (linU T₀ γ₀ μa μb).differentiable.differentiableOn
    (x := fun _ => ((0, 1, fun _ => 0) : State (Fin 2))) (μ := fun i _ => ![μa, μb] i)
    (dμ := fun _ => 0) (T₀ := T₀)
    (mem_univ _) (by norm_num) (hasDerivAt_const c _) (differentiableAt_const _)
    (fun _ => hasDerivAt_const c _)
    (Eventually.of_forall fun _ => linU_intensive T₀ γ₀ μa μb _)

/-- Derivative of the unit Szyszkowski curve at `c = 1`. -/
private theorem szyszkowski_unit_hasDerivAt :
    HasDerivAt (szyszkowski 1 1 1 1 1) (-(0 * 0) - 1 / 2 * (1 * 1 * 1⁻¹)) 1 := by
  have h1 : HasDerivAt (fun c' : ℝ => 1 + 1 * c') 1 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 1).const_add 1
  have h2 := ((h1.log (by norm_num)).const_mul (1 * 1 * 1 : ℝ)).const_sub (1 : ℝ)
  exact h2.congr_deriv (by norm_num)

/-- SF-08.2 non-vacuity: all hypotheses hold at `c = 1`; the conclusion is the half coverage. -/
example : (1 / 2 : ℝ) = gibbsExcess 1 1 (szyszkowski 1 1 1 1 1) 1 :=
  (gibbs_adsorption_isotherm (μ₂ := fun c => 0 + 1 * 1 * Real.log c) (μ₀ := 0) (Γ₁ := 0)
    (dμ₁ := 0) one_pos one_pos one_pos
    (by simpa using Real.hasDerivAt_log (one_ne_zero (α := ℝ)))
    (Eventually.of_forall fun _ => rfl) szyszkowski_unit_hasDerivAt rfl).1

/-- The Szyszkowski curve is continuous from the right at zero. -/
private theorem szyszkowski_continuousWithinAt (γ₀ R T Γmax K : ℝ) :
    ContinuousWithinAt (szyszkowski γ₀ R T Γmax K) (Ici 0) 0 := by
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun c' : ℝ => 1 + K * c') 0 := by fun_prop
  exact continuousAt_const.sub (continuousAt_const.mul (h1.log (by simp)))

/-- SF-08.4 non-vacuity: the Szyszkowski curve satisfies every hypothesis. -/
example (γ₀ R T Γmax K : ℝ) (hR : 0 < R) (hT : 0 < T) (hK : 0 < K) :
    ∀ c, 0 ≤ c → szyszkowski γ₀ R T Γmax K c = szyszkowski γ₀ R T Γmax K c :=
  szyszkowski_of_langmuir hR hT hK
    (fun c hc => by
      have hpos : 0 < 1 + K * c := by positivity
      have h1 : DifferentiableAt ℝ (fun c' : ℝ => 1 + K * c') c := by fun_prop
      exact (differentiableAt_const _).sub ((differentiableAt_const _).mul (h1.log hpos.ne')))
    (fun c hc => szyszkowski_gibbsExcess hR hT hK hc)
    (szyszkowski_continuousWithinAt γ₀ R T Γmax K) (by simp [szyszkowski])

/-- Known answer: at half saturation `c = 1/K` the Gibbs excess of the Szyszkowski curve is
`Γ_max / 2`. -/
example (γ₀ R T Γmax K : ℝ) (hR : 0 < R) (hT : 0 < T) (hK : 0 < K) :
    gibbsExcess R T (szyszkowski γ₀ R T Γmax K) (1 / K) = Γmax / 2 := by
  rw [szyszkowski_gibbsExcess hR hT hK (by positivity)]
  unfold adsorbedAmount coverage
  field_simp
  norm_num

/-- Known answer: the tension at half saturation is `γ₀ - R T Γ_max ln 2`. -/
example (γ₀ R T Γmax K : ℝ) (hK : 0 < K) :
    szyszkowski γ₀ R T Γmax K (1 / K) = γ₀ - R * T * Γmax * Real.log 2 := by
  unfold szyszkowski
  rw [mul_one_div_cancel hK.ne']
  norm_num

end Coelestis.Surface.Test
