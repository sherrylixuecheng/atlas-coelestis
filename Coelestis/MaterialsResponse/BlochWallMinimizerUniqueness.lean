import Coelestis.MaterialsResponse.BlochWallEnergyBound
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# MR-22 · Equality and translation of a minimizing Bloch wall

For a real C¹ angle connecting 0 to π, with positive exchange and
anisotropy roots, equality in the symmetric whole-line energy bound implies
the first-order wall equation. A nonzero continuous square remainder would
cost positive energy on a fixed subinterval. Every equality profile crosses
π/2 and is then determined by a Lipschitz initial-value problem. Conversely
each translate attains the bound. The center is the unique π/2 crossing.
This uses the one-dimensional exchange–anisotropy energy.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Coelestis.MaterialsResponse

private lemma blochWall_interval_defect (θ v : ℝ → ℝ) (α κ a b : ℝ)
    (hd : ∀ x, HasDerivAt θ (v x) x) (hv : Continuous v) :
    (∫ x in a..b, (α * v x - κ * Real.sin (θ x)) ^ 2) =
      (∫ x in a..b, α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2) -
        2 * α * κ * (Real.cos (θ a) - Real.cos (θ b)) := by
  have ht : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hs : Continuous (fun x => Real.sin (θ x)) := Real.continuous_sin.comp ht
  have hi : IntervalIntegrable (fun x => Real.sin (θ x) * v x) volume a b :=
    (hs.mul hv).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -Real.cos (θ x)) (f' := fun x => Real.sin (θ x) * v x)
    (fun x _ => by simpa only [neg_mul, neg_neg] using ((hd x).cos.fun_neg)) hi
  have he : IntervalIntegrable (fun x => α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2)
      volume a b := (((hv.pow 2).const_mul _).add ((hs.pow 2).const_mul _)).intervalIntegrable _ _
  calc
    _ = ∫ x in a..b, (α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2) -
        (2 * α * κ) * (Real.sin (θ x) * v x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub he (hi.const_mul _), intervalIntegral.integral_const_mul, hFTC]
      ring

private lemma blochWall_boundary_term_limit (θ : ℝ → ℝ) (α κ : ℝ)
    (hl : Tendsto θ atBot (𝓝 0)) (hr : Tendsto θ atTop (𝓝 Real.pi)) :
    Tendsto (fun R : ℝ => 2 * α * κ * (Real.cos (θ (-R)) - Real.cos (θ R)))
      atTop (𝓝 (4 * α * κ)) := by
  have h := (((Real.continuous_cos.tendsto 0).comp (hl.comp tendsto_neg_atTop_atBot)).sub
    ((Real.continuous_cos.tendsto Real.pi).comp hr)).const_mul (2 * α * κ)
  rw [show 2 * α * κ * (Real.cos 0 - Real.cos Real.pi) = 4 * α * κ by
    rw [Real.cos_zero, Real.cos_pi]; ring] at h
  exact h

/-- The lower bound is attained exactly when the actual derivative solves the wall equation. -/
theorem blochWall_energy_eq_iff_first_order (θ v : ℝ → ℝ) (α κ : ℝ)
    (hd : ∀ x, HasDerivAt θ (v x) x) (hv : Continuous v)
    (hl : Tendsto θ atBot (𝓝 0)) (hr : Tendsto θ atTop (𝓝 Real.pi)) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,
      α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2) atTop (𝓝 (4 * α * κ)) ↔
      ∀ x, α * v x = κ * Real.sin (θ x) := by
  let defect (x : ℝ) := (α * v x - κ * Real.sin (θ x)) ^ 2
  have hdef (a b : ℝ) := blochWall_interval_defect θ v α κ a b hd hv
  have hb := blochWall_boundary_term_limit θ α κ hl hr
  constructor
  · intro he
    have hlim : Tendsto (fun R : ℝ => ∫ x in -R..R, defect x) atTop (𝓝 0) := by
      have hh := he.sub hb
      rw [sub_self] at hh
      exact hh.congr fun R => (hdef (-R) R).symm
    have ht : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have hcont : Continuous defect := ((hv.const_mul _).sub
      ((Real.continuous_sin.comp ht).const_mul _)).pow 2
    intro x
    by_contra hne
    have hp : 0 < defect x := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hopen : IsOpen {y : ℝ | 0 < defect y} := isOpen_lt continuous_const hcont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hp
    have hδhalf : 0 < δ / 2 := by positivity
    have hlt : x - δ / 2 < x + δ / 2 := by linarith
    have hsmall : 0 < ∫ y in (x - δ / 2)..(x + δ / 2), defect y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _) (fun y hy => ?_) hlt
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hzero : (∫ y in (x - δ / 2)..(x + δ / 2), defect y) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (max (-(x - δ / 2)) (x + δ / 2))] with R hR
      have hleft : -R ≤ x - δ / 2 := by linarith [(le_max_left _ _).trans hR]
      have hright : x + δ / 2 ≤ R := (le_max_right _ _).trans hR
      exact intervalIntegral.integral_mono_interval hleft hlt.le hright
        (Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable _ _)
    exact hsmall.not_ge hzero
  · intro hfirst
    refine hb.congr fun R => ?_
    have hzero : (∫ x in -R..R, defect x) = 0 := by
      have hpoint : defect = 0 := by
        funext x
        change (α * v x - κ * Real.sin (θ x)) ^ 2 = 0
        rw [hfirst x, sub_self]
        norm_num
      simp [hpoint]
    have hh := hdef (-R) R
    change (∫ x in -R..R, defect x) = _ at hh
    rw [hzero] at hh
    exact (sub_eq_zero.mp hh.symm).symm

private noncomputable def translatedBlochWall (α κ c x : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (κ / α * (x - c)))

private lemma translatedBlochWall_deriv (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ) (x : ℝ) :
    HasDerivAt (translatedBlochWall α κ c) (κ / α * Real.sin (translatedBlochWall α κ c x)) x := by
  have h := (blochWall_minimizer α κ hα hκ).2.2.1 (x - c)
  have hshift : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
  change HasDerivAt (fun t : ℝ => 2 * Real.arctan (Real.exp (κ / α * (t - c))))
    (κ / α * Real.sin (2 * Real.arctan (Real.exp (κ / α * (x - c))))) x
  simpa only [Function.comp_def, mul_one] using h.comp x hshift

private lemma translatedBlochWall_center (α κ c : ℝ) :
    translatedBlochWall α κ c c = Real.pi / 2 := by
  simp [translatedBlochWall, Real.arctan_one]
  ring

private lemma translatedBlochWall_strictMono (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ) :
    StrictMono (translatedBlochWall α κ c) := by
  intro x y hxy
  unfold translatedBlochWall
  exact mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy c) (div_pos hκ hα)))) (by norm_num)

/-- The attaining walls are exactly the translates of the explicit wall, with a unique center. -/
theorem blochWall_minimal_energy_iff_unique_translate (θ v : ℝ → ℝ) (α κ : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hd : ∀ x, HasDerivAt θ (v x) x) (hv : Continuous v)
    (hl : Tendsto θ atBot (𝓝 0)) (hr : Tendsto θ atTop (𝓝 Real.pi)) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,
      α ^ 2 * v x ^ 2 + κ ^ 2 * Real.sin (θ x) ^ 2) atTop (𝓝 (4 * α * κ)) ↔
      ∃! c : ℝ, θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))) := by
  rw [blochWall_energy_eq_iff_first_order θ v α κ hd hv hl hr]
  change (∀ x, α * v x = κ * Real.sin (θ x)) ↔ ∃! c, θ = translatedBlochWall α κ c
  constructor
  · intro hfirst
    have ht : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have hlo : θ ≤ᶠ[atBot] (fun _ => Real.pi / 2) :=
      (hl.eventually_lt_const (by positivity)).mono fun _ hh => hh.le
    have hhi : (fun _ => Real.pi / 2) ≤ᶠ[atTop] θ :=
      (hr.eventually_const_lt (by linarith [Real.pi_pos])).mono fun _ hh => hh.le
    obtain ⟨c, hc⟩ := intermediate_value_univ₂_eventually₂ ht continuous_const hlo hhi
    let K : ℝ≥0 := ‖κ / α‖₊ * 1
    have hLip : LipschitzWith K (fun u : ℝ => κ / α * Real.sin u) := by
      simpa only [K, Function.comp_def, smul_eq_mul] using
        (lipschitzWith_smul (β := ℝ) (κ / α)).comp Real.lipschitzWith_sin
    have hode (x : ℝ) : HasDerivAt θ (κ / α * Real.sin (θ x)) x := by
      refine (hd x).congr_deriv ?_
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hα.ne').2 (by rw [mul_comm, hfirst x])
    have hEq : θ = translatedBlochWall α κ c :=
      ODE_solution_unique_univ
        (v := fun _ u : ℝ => κ / α * Real.sin u) (s := fun _ => Set.univ)
        (fun _ => hLip.lipschitzOnWith)
        (fun x => ⟨hode x, Set.mem_univ _⟩)
        (fun x => ⟨translatedBlochWall_deriv α κ c hα hκ x, Set.mem_univ _⟩)
        (hc.trans (translatedBlochWall_center α κ c).symm)
    refine ⟨c, hEq, fun d hdEq => ?_⟩
    apply (translatedBlochWall_strictMono α κ c hα hκ).injective
    calc
      translatedBlochWall α κ c d = θ d := (congrFun hEq d).symm
      _ = translatedBlochWall α κ d d := congrFun hdEq d
      _ = Real.pi / 2 := translatedBlochWall_center α κ d
      _ = translatedBlochWall α κ c c := (translatedBlochWall_center α κ c).symm
  · rintro ⟨c, hc, _⟩ x
    have hw := translatedBlochWall_deriv α κ c hα hκ x
    rw [hc] at hd ⊢
    rw [← (hd x).deriv, hw.deriv]
    field_simp [hα.ne']

end Coelestis.MaterialsResponse
