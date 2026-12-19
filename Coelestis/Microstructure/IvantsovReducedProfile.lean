import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MK-17 · Ivantsov quadrature in the reduced parabolic coordinate

In the steady axisymmetric diffusion model, let `x` be the parabolic coordinate
rescaled so the interface is at the positive Péclet number `P`. The reduced
temperature equation is `x T'' + (1+x) T' = 0`; the flux condition in this
normalization is `T'(P) = -1`. The integrating factor `x exp(x)` gives the
temperature drop between the interface and any finite outer coordinate.
Passing to a prescribed far-field temperature gives the exponential integral
formula. We construct a profile for every P > 0 and verify the steady diffusion
equation in Cartesian coordinates outside the translating paraboloid.
We assume the normalized interfacial flux and do not prove tip selection.
-/

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Between the interface and a finite outer coordinate the drop is the
Ivantsov factor times the truncated exponential integral. -/
theorem ivantsov_reduced_temperature_drop (T w w' : ℝ → ℝ) (P R : ℝ)
    (hP : 0 < P) (hR : P ≤ R)
    (hT : ∀ x ∈ Set.Icc P R, HasDerivAt T (w x) x)
    (hw : ∀ x ∈ Set.Icc P R, HasDerivAt w (w' x) x)
    (hODE : ∀ x ∈ Set.Icc P R, x * w' x + (1 + x) * w x = 0)
    (hflux : w P = -1) :
    T P - T R = P * Real.exp P * ∫ x in P..R, Real.exp (-x) / x := by
  let factor : ℝ → ℝ := fun x => x * Real.exp x * w x
  have hfactor (x : ℝ) (hx : x ∈ Set.Icc P R) : HasDerivAt factor 0 x := by
    convert ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).mul (hw x hx) using 1
    all_goals first | rfl | (dsimp; linear_combination -Real.exp x * hODE x hx)
  have hconst : Set.EqOn factor (fun _ => factor P) (Set.Icc P R) := by
    intro x hx
    have hm : MonotoneOn factor (Set.Icc P R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc P R)
      · exact fun y hy => (hfactor y hy).continuousAt.continuousWithinAt
      · exact fun y hy => (hfactor y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hfactor y (interior_subset hy)).deriv]
    have ha : AntitoneOn factor (Set.Icc P R) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc P R)
      · exact fun y hy => (hfactor y hy).continuousAt.continuousWithinAt
      · exact fun y hy => (hfactor y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hfactor y (interior_subset hy)).deriv]
    exact le_antisymm (ha ⟨le_rfl, hR⟩ hx hx.1) (hm ⟨le_rfl, hR⟩ hx hx.1)
  have hprofile (x : ℝ) (hx : x ∈ Set.Icc P R) :
      w x = -(P * Real.exp P) * (Real.exp (-x) / x) := by
    have hc := hconst hx
    change x * Real.exp x * w x = P * Real.exp P * w P at hc
    rw [hflux, Real.exp_neg] at *
    field_simp [(hP.trans_le hx.1).ne', (Real.exp_pos x).ne']
    linear_combination hc
  have hint : IntervalIntegrable (fun x => Real.exp (-x) / x) volume P R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hR]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun x hx => (hP.trans_le hx.1).ne')
  have hInt : IntervalIntegrable w volume P R := by
    apply (hint.const_mul (-(P * Real.exp P))).congr
    exact fun x hx => (hprofile x (Set.uIcc_of_le hR ▸ Set.uIoc_subset_uIcc hx)).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := P) (b := R) (f := T) (f' := w)
    (by simpa only [Set.uIcc_of_le hR] using hT) hInt
  rw [intervalIntegral.integral_congr (fun x hx => hprofile x (by rwa [Set.uIcc_of_le hR] at hx)),
    intervalIntegral.integral_const_mul] at hFTC
  linarith

/-- The reduced diffusion equation and flux condition give the Ivantsov
undercooling relative to a prescribed far-field limit. -/
theorem ivantsov_reduced_undercooling (T w w' : ℝ → ℝ) (P Tfar : ℝ)
    (hP : 0 < P)
    (hT : ∀ x ≥ P, HasDerivAt T (w x) x)
    (hw : ∀ x ≥ P, HasDerivAt w (w' x) x)
    (hODE : ∀ x ≥ P, x * w' x + (1 + x) * w x = 0)
    (hflux : w P = -1) (hfar : Tendsto T atTop (𝓝 Tfar)) :
    T P - Tfar = P * Real.exp P * ∫ x in Set.Ioi P, Real.exp (-x) / x := by
  have hint : IntegrableOn (fun x => Real.exp (-x) / x) (Set.Ioi P) := by
    refine ((integrableOn_exp_neg_Ioi P).const_mul P⁻¹).mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hP.trans hx
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hxpos.le), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hxpos hP).2 hx.le) (Real.exp_pos _).le
  have hr : Tendsto (fun R => P * Real.exp P * ∫ x in P..R, Real.exp (-x) / x)
      atTop (𝓝 (P * Real.exp P * ∫ x in Set.Ioi P, Real.exp (-x) / x)) :=
    tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi P hint tendsto_id)
  have hl : Tendsto (fun R => T P - T R) atTop (𝓝 (T P - Tfar)) :=
    tendsto_const_nhds.sub hfar
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [eventually_ge_atTop P] with R hR
  exact (ivantsov_reduced_temperature_drop T w w' P R hP hR
    (fun x hx => hT x hx.1) (fun x hx => hw x hx.1) (fun x hx => hODE x hx.1) hflux).symm

/-- Existence of the temperature profile at every positive Péclet number,
with interface temperature zero. -/
theorem ivantsov_profile_exists (P : ℝ) (hp : 0 < P) :
    ∃ T w v : ℝ → ℝ, T P = 0 ∧ w P = -1 ∧
      (∀ x ≥ P, HasDerivAt T (w x) x) ∧ (∀ x ≥ P, HasDerivAt w (v x) x) ∧
      (∀ x ≥ P, x * v x + (1+x) * w x = 0) ∧
      Tendsto T atTop (𝓝 (-(P * Real.exp P * ∫ x in Set.Ioi P, Real.exp (-x) / x))) := by
  let f := fun x : ℝ => Real.exp (-x) / x
  let c := -(P * Real.exp P)
  let T := fun x => c * ∫ t in P..x, f t
  let w := fun x => c * f x
  let v := fun x => c * ((-Real.exp (-x) * x - Real.exp (-x)) / x^2)
  have hf (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((-Real.exp (-x) * x - Real.exp (-x)) / x^2) x := by
    simpa [f] using! (((hasDerivAt_id' x).neg.exp).div (hasDerivAt_id' x) hx.ne')
  have hm : Measurable f := (Real.continuous_exp.comp continuous_neg).measurable.div measurable_id
  refine ⟨T,w,v,by simp [T],?_,?_,?_,?_,?_⟩
  · unfold w c f
    rw [Real.exp_neg]
    field_simp
  · intro x hx
    have hint : IntervalIntegrable f volume P x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx]
      exact fun y hy => (hf y (hp.trans_le hy.1)).continuousAt.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right hint
      hm.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hf x (hp.trans_le hx)).continuousAt).const_mul c
  · exact fun x hx => (hf x (hp.trans_le hx)).const_mul c
  · intro x hx
    have h := hp.trans_le hx
    unfold v w f
    field_simp
    ring
  · have hint : IntegrableOn f (Set.Ioi P) := by
      refine ((integrableOn_exp_neg_Ioi P).const_mul P⁻¹).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h : 0 < x := hp.trans hx
      unfold f
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le h.le), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ h hp).2 hx.le) (Real.exp_pos _).le
    simpa only [T, c, neg_mul, f, id_eq] using
      (intervalIntegral_tendsto_integral_Ioi P hint tendsto_id).const_mul c

/-- The parabolic coordinate ξ=(r+z)/2 is constant on z=P−(x²+y²)/(4P). -/
theorem ivantsov_interface (P x y : ℝ) (hp : 0 < P) :
    let z := P - (x^2 + y^2)/(4*P)
    (Real.sqrt (x^2+y^2+z^2) + z)/2 = P := by
  intro z
  have h : 0 ≤ P + (x^2+y^2)/(4*P) := by positivity
  rw [show x^2+y^2+z^2 = (P+(x^2+y^2)/(4*P))^2 by unfold z; field_simp; ring,
    Real.sqrt_sq h]
  unfold z
  ring

private theorem ivantsov_axis (T w : ℝ → ℝ) (x b k l r v : ℝ) (hr : 0 < r)
    (he : x^2+b = r^2)
    (ht : ∀ᶠ u in 𝓝 ((r+k*x+l)/2), HasDerivAt T (w u) u)
    (hw : HasDerivAt w v ((r+k*x+l)/2)) :
    let f := fun t : ℝ => T ((Real.sqrt (t^2+b) + k*t+l)/2)
    deriv f x = w ((r+k*x+l)/2) * ((x/r+k)/2) ∧
    deriv (deriv f) x = v * ((x/r+k)/2)^2 + w ((r+k*x+l)/2) * (b/(2*r^3)) := by
  let R := fun t : ℝ => Real.sqrt (t^2+b)
  let X := fun t : ℝ => (R t + k*t+l)/2
  have heq : R x = r := by simp [R,he,Real.sqrt_sq hr.le]
  have hp : 0 < x^2+b := by rw [he]; positivity
  have hd (t : ℝ) (h : 0 < t^2+b) : HasDerivAt R (t/R t) t := by
    apply ((((hasDerivAt_id' t).pow 2).add_const b).sqrt h.ne').congr_deriv
    simp [R]; ring
  have hX (t : ℝ) (h : 0 < t^2+b) : HasDerivAt X ((t/R t+k)/2) t :=
    (((hd t h).add (hasDerivAt_const_mul k)).add_const l).div_const 2
  have hx := hX x hp
  have hlocal : deriv (T ∘ X) =ᶠ[𝓝 x] fun t => w (X t) * ((t/R t+k)/2) := by
    have hevent : ∀ᶠ u in 𝓝 (X x), HasDerivAt T (w u) u := by simpa [X,heq] using ht
    filter_upwards [hx.continuousAt.eventually hevent,
      (show Continuous (fun t : ℝ => t^2+b) by fun_prop).continuousAt.eventually (lt_mem_nhds hp)]
      with t h₁ h₂
    exact (h₁.comp t (hX t h₂)).deriv
  have hw' : HasDerivAt w v (X x) := by simpa [X,heq] using hw
  have hR : R x ≠ 0 := heq.symm ▸ hr.ne'
  have h2 : HasDerivAt (fun t => (t/R t+k)/2) (b/(2*r^3)) x := by
    apply ((((hasDerivAt_id' x).div (hd x hp) hR).add_const k).div_const 2).congr_deriv
    rw [heq]
    field_simp
    nlinarith
  constructor
  · simpa only [X,heq] using! hlocal.eq_of_nhds
  · have hh := (((hw'.comp x hx).mul h2).congr_of_eventuallyEq hlocal).deriv
    rw [show (w ∘ X) x = w ((r+k*x+l)/2) by simp [X,heq], heq] at hh
    exact hh.trans (by ring)

/-- With ξ=(r+z)/2 the reduced equation implies ΔT+∂z T=0 in the exterior. -/
theorem ivantsov_cartesian (T w v : ℝ → ℝ) (P x y z : ℝ) (hp : 0 < P)
    (ht : ∀ u ≥ P, HasDerivAt T (w u) u) (hw : ∀ u ≥ P, HasDerivAt w (v u) u)
    (ho : ∀ u ≥ P, u*v u+(1+u)*w u=0)
    (he : P < (Real.sqrt (x^2+y^2+z^2)+z)/2) :
    let F := fun a b c : ℝ => T ((Real.sqrt (a^2+b^2+c^2)+c)/2)
    deriv (deriv (fun a => F a y z)) x + deriv (deriv (fun b => F x b z)) y +
      deriv (deriv (F x y)) z + deriv (F x y) z = 0 := by
  let r := Real.sqrt (x^2+y^2+z^2)
  have hr2 : r^2 = x^2+y^2+z^2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := by
    change P < (r+z)/2 at he
    nlinarith [show 0 ≤ r from Real.sqrt_nonneg _,sq_nonneg x,sq_nonneg y]
  have ht' : ∀ᶠ u in 𝓝 ((r+z)/2), HasDerivAt T (w u) u :=
    (lt_mem_nhds he).mono fun _ h => ht _ (le_of_lt h)
  have hw' := hw _ he.le
  have hx := ivantsov_axis T w x (y^2+z^2) 0 z r _ hr (by linarith)
    (by simpa using ht') (by simpa using hw')
  have hy := ivantsov_axis T w y (x^2+z^2) 0 z r _ hr (by linarith)
    (by simpa using ht') (by simpa using hw')
  have hz := ivantsov_axis T w z (x^2+y^2) 1 0 r _ hr (by linarith)
    (by simpa using ht') (by simpa using hw')
  simp only [zero_mul,add_zero,one_mul, ← add_assoc] at hx hy hz
  intro F
  have fx : (fun a => F a y z) = (fun a => T ((Real.sqrt (a^2+y^2+z^2)+z)/2)) := rfl
  have fy : (fun b => F x b z) = (fun b => T ((Real.sqrt (b^2+x^2+z^2)+z)/2)) := by
    funext b; simp only [F, add_comm (b^2) (x^2)]
  have fz : F x y = (fun c => T ((Real.sqrt (c^2+x^2+y^2)+c)/2)) := by
    funext c; simp only [F, add_comm (c^2) (x^2),add_right_comm (x^2) (c^2)]
  rw [fx, fy, fz, hx.2,hy.2,hz.2,hz.1]
  have h := ho ((r+z)/2) he.le
  field_simp
  linear_combination (norm := ring) 4*r^2*h - (r*v ((r+z)/2)+4*w ((r+z)/2))*hr2

end Coelestis.Microstructure
