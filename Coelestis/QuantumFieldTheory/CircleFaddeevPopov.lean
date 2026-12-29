import Coelestis.QuantumFieldTheory.GaugeOrbitInsertion

/-!
# QF-27 · Faddeev–Popov insertion for a circle gauge action with a transverse slice

Theory: Faddeev–Popov gauge fixing (Faddeev–Popov 1967, doi:10.1016/0370-2693(67)90067-6) in its
finite-dimensional form: insert `1 = Δ_F(x) ∫_G δ(F(g·x)) dg` into an integral of a gauge-invariant
integrand, with `Δ_F` the Jacobian of the gauge condition along the orbit, and divide by the number
of slice crossings (Gribov copies). The version here is the compact one-parameter group `U(1)`
(a circle of length `T`) with a real gauge function and a smeared gauge condition `φ(F)`
(`φ` playing the role of `δ`); this is the plane-rotation example of Vandersickel–Zwanziger,
arXiv:1202.1491, Sec. 2.1.2, eqs. (2.10)–(2.17), including the sum over orbit crossings (2.11).

Setting. `act : ℝ → X ≃ᵐ X` is a `T`-periodic flow (`act (s+t) = act s ∘ act t`,
`act (t+T) = act t`) preserving `μ`; its normalized Haar measure is `circleHaar T`
(uniform on `(0, T]`). The gauge function `F : X → ℝ` is `C¹` along each orbit, and the
Faddeev–Popov determinant is `circleFPDet act F y = |∂_θ F(act θ y)|_{θ=0}|`. On almost every orbit
the slice is crossed exactly twice per period in the following sense: there are `a ≤ b ≤ a + T`
with `F` nondecreasing along the orbit on `[a, b]`, nonincreasing on `[b, a+T]`, and `φ` vanishing
outside the range `[F(act a x), F(act b x)]`. Two crossings are forced: a periodic real gauge
function cannot be monotone over a whole period.

Results.
* `gribov_two_copy` (QF-27.1): `∫_a^c |h'| φ(h) = 2 ∫_{h a}^{h b} φ` when `h' ≥ 0` on `[a, b]`,
  `h' ≤ 0` on `[b, c]` and `h a = h c`.
* `circle_faddeev_popov_insertion` (QF-27.2): `∫ f Δ_F φ(F) dμ = (2 ∫φ / T) ∫ f dμ` for every invariant `f`
  (with the joint integrability needed for Fubini).
* `circle_faddeev_popov_gauge_independent` (QF-27.3): two such gauge choices with `∫ φ₁ = ∫ φ₂` give the same
  gauge-fixed integral (gauge independence); with `∫ φ = T/2` the insertion is `1`.

Proof sketch. The orbit average of `Δ_F φ(F)` is `T⁻¹ ∫_0^T |h'| φ(h)` with `h(t) = F(act t x)`
(the determinant at `act t x` is `|h'(t)|` by the group law); periodicity moves the window to
`[a, a+T]`, the substitution `u = h(t)` on the two monotone pieces gives twice `∫ φ`, and
`gauge_orbit_insertion` (QF-27 draft) divides it out.

Not covered: non-abelian compact groups and multi-dimensional slices (the determinant
`det ∂F(g x)/∂g` and the Haar change of variables on `G`), slices with a non-constant number of
crossings, the Grassmann ghost representation of `Δ_F` (draft `GhostResponseDeterminant`) and
continuum Yang–Mills.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

/-- Normalized Haar measure of the circle `ℝ/Tℤ`, as the uniform probability on `(0, T]`. -/
noncomputable def circleHaar (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc 0 T)

/-- Faddeev–Popov determinant of the gauge function `F` along the circle orbit through `y`. -/
noncomputable def circleFPDet {X : Type*} [MeasurableSpace X] (act : ℝ → X ≃ᵐ X) (F : X → ℝ)
    (y : X) : ℝ :=
  |deriv (fun θ => F (act θ y)) 0|

theorem circleHaar_isProbability (T : ℝ) (hT : 0 < T) : IsProbabilityMeasure (circleHaar T) := by
  constructor
  rw [circleHaar, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top

private theorem circleHaar_integral (T : ℝ) (hT : 0 < T) (k : ℝ → ℝ) :
    ∫ g, k g ∂circleHaar T = T⁻¹ * ∫ t in (0 : ℝ)..T, k t := by
  rw [circleHaar, integral_smul_measure, intervalIntegral.integral_of_le hT.le, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le]

/-- **Two Gribov copies.** If `h' ≥ 0` on `[a, b]`, `h' ≤ 0` on `[b, c]` and `h a = h c`, then
`∫_a^c |h'| φ(h) = 2 ∫_{h a}^{h b} φ`. -/
theorem gribov_two_copy (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hac : h a = h c)
    (hup : ∀ t ∈ Icc a b, 0 ≤ deriv h t) (hdown : ∀ t ∈ Icc b c, deriv h t ≤ 0) :
    ∫ t in a..c, |deriv h t| * φ (h t) = 2 * ∫ y in h a..h b, φ y := by
  have hd : ∀ t, HasDerivAt h (deriv h t) t := fun t =>
    ((hh.differentiable one_ne_zero) t).hasDerivAt
  have hdc : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hcont : Continuous (fun t => |deriv h t| * φ (h t)) :=
    hdc.abs.mul (hφ.comp hh.continuous)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a b)
    (hcont.intervalIntegrable b c)]
  have h1 : ∫ t in a..b, |deriv h t| * φ (h t) = ∫ y in h a..h b, φ y := by
    rw [← intervalIntegral.integral_comp_mul_deriv (fun t _ => hd t) hdc.continuousOn hφ]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [Function.comp]
    rw [abs_of_nonneg (hup t ht)]
    ring
  have h2 : ∫ t in b..c, |deriv h t| * φ (h t) = ∫ y in h a..h b, φ y := by
    have hcv := intervalIntegral.integral_comp_mul_deriv (a := b) (b := c)
      (fun t _ => hd t) hdc.continuousOn hφ
    calc ∫ t in b..c, |deriv h t| * φ (h t)
        = -∫ t in b..c, (φ ∘ h) t * deriv h t := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hbc] at ht
          simp only [Function.comp]
          rw [abs_of_nonpos (hdown t ht)]
          ring
      _ = ∫ y in h a..h b, φ y := by
          rw [hcv, ← hac, ← intervalIntegral.integral_symm]
  rw [h1, h2]
  ring

/-- **Faddeev–Popov insertion for a circle action (QF-27).** -/
theorem circle_faddeev_popov_insertion {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (T : ℝ) (hT : 0 < T) (act : ℝ → X ≃ᵐ X)
    (hadd : ∀ s t x, act (s + t) x = act s (act t x)) (hper : ∀ t x, act (t + T) x = act t x)
    (hp : ∀ t, MeasurePreserving (act t) μ μ) (f : X → ℝ) (hi : ∀ t x, f (act t x) = f x)
    (F : X → ℝ) (hF : ∀ x, ContDiff ℝ 1 (fun t => F (act t x))) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hSlice : ∀ᵐ x ∂μ, ∃ a b, a ≤ b ∧ b ≤ a + T ∧
      (∀ t ∈ Icc a b, 0 ≤ deriv (fun t => F (act t x)) t) ∧
      (∀ t ∈ Icc b (a + T), deriv (fun t => F (act t x)) t ≤ 0) ∧
      (∀ y, φ y ≠ 0 → y ∈ Icc (F (act a x)) (F (act b x))))
    (hint : Integrable (fun q : X × ℝ =>
      f q.1 * (circleFPDet act F (act q.2 q.1) * φ (F (act q.2 q.1)))) (μ.prod (circleHaar T))) :
    ∫ x, f x * (circleFPDet act F x * φ (F x)) ∂μ = (2 * (∫ y, φ y) / T) * ∫ x, f x ∂μ := by
  have := circleHaar_isProbability T hT
  refine gauge_orbit_insertion (circleHaar T) μ act f
    (fun y => circleFPDet act F y * φ (F y)) _ hp hi ?_ hint
  filter_upwards [hSlice] with x hx
  obtain ⟨a, b, hab, hb, hup, hdown, hsupp⟩ := hx
  set h : ℝ → ℝ := fun t => F (act t x) with hhdef
  have hdet : ∀ t, circleFPDet act F (act t x) = |deriv h t| := by
    intro t
    unfold circleFPDet
    have hfun : (fun θ => F (act θ (act t x))) = fun θ => h (θ + t) := by
      funext θ
      simp only [hhdef, hadd]
    rw [hfun, deriv_comp_add_const, zero_add]
  have hhper : Function.Periodic h T := fun t => by simp only [hhdef, hper]
  have hdper : Function.Periodic (deriv h) T := by
    intro t
    have hfun : (fun s => h (s + T)) = h := funext hhper
    rw [← deriv_comp_add_const, hfun]
  have hkper : Function.Periodic (fun t => |deriv h t| * φ (h t)) T := by
    intro t
    simp only [hdper t, hhper t]
  rw [circleHaar_integral T hT]
  simp only [hdet]
  have hshift := hkper.intervalIntegral_add_eq 0 a
  rw [zero_add] at hshift
  rw [hshift, gribov_two_copy h (hF x) φ hφ a b (a + T) hab hb (hhper a).symm hup hdown]
  have hmono : h a ≤ h b :=
    (monotoneOn_of_deriv_nonneg (convex_Icc a b) (hF x).continuous.continuousOn
      ((hF x).differentiable one_ne_zero).differentiableOn
      (fun t ht => hup t (interior_subset ht))) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hwhole : ∫ y in h a..h b, φ y = ∫ y, φ y := by
    rw [intervalIntegral.integral_of_le hmono, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    by_contra hne
    exact hy (hsupp y hne)
  rw [hwhole]
  field_simp

/-- **Gauge independence for the circle action (QF-27).** Two gauge functions with slices as in
`circle_faddeev_popov_insertion` and smearings of equal total weight give the same gauge-fixed
integral; with total weight `T/2` both equal `∫ f`. -/
theorem circle_faddeev_popov_gauge_independent {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (T : ℝ) (hT : 0 < T) (act : ℝ → X ≃ᵐ X)
    (hadd : ∀ s t x, act (s + t) x = act s (act t x)) (hper : ∀ t x, act (t + T) x = act t x)
    (hp : ∀ t, MeasurePreserving (act t) μ μ) (f : X → ℝ) (hi : ∀ t x, f (act t x) = f x)
    (F₁ F₂ : X → ℝ) (hF₁ : ∀ x, ContDiff ℝ 1 (fun t => F₁ (act t x)))
    (hF₂ : ∀ x, ContDiff ℝ 1 (fun t => F₂ (act t x))) (φ₁ φ₂ : ℝ → ℝ)
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hSlice₁ : ∀ᵐ x ∂μ, ∃ a b, a ≤ b ∧ b ≤ a + T ∧
      (∀ t ∈ Icc a b, 0 ≤ deriv (fun t => F₁ (act t x)) t) ∧
      (∀ t ∈ Icc b (a + T), deriv (fun t => F₁ (act t x)) t ≤ 0) ∧
      (∀ y, φ₁ y ≠ 0 → y ∈ Icc (F₁ (act a x)) (F₁ (act b x))))
    (hSlice₂ : ∀ᵐ x ∂μ, ∃ a b, a ≤ b ∧ b ≤ a + T ∧
      (∀ t ∈ Icc a b, 0 ≤ deriv (fun t => F₂ (act t x)) t) ∧
      (∀ t ∈ Icc b (a + T), deriv (fun t => F₂ (act t x)) t ≤ 0) ∧
      (∀ y, φ₂ y ≠ 0 → y ∈ Icc (F₂ (act a x)) (F₂ (act b x))))
    (hint₁ : Integrable (fun q : X × ℝ =>
      f q.1 * (circleFPDet act F₁ (act q.2 q.1) * φ₁ (F₁ (act q.2 q.1)))) (μ.prod (circleHaar T)))
    (hint₂ : Integrable (fun q : X × ℝ =>
      f q.1 * (circleFPDet act F₂ (act q.2 q.1) * φ₂ (F₂ (act q.2 q.1)))) (μ.prod (circleHaar T)))
    (hnorm₁ : ∫ y, φ₁ y = T / 2) (hnorm₂ : ∫ y, φ₂ y = T / 2) :
    ∫ x, f x * (circleFPDet act F₁ x * φ₁ (F₁ x)) ∂μ =
        ∫ x, f x * (circleFPDet act F₂ x * φ₂ (F₂ x)) ∂μ ∧
      ∫ x, f x * (circleFPDet act F₁ x * φ₁ (F₁ x)) ∂μ = ∫ x, f x ∂μ := by
  have e₁ := circle_faddeev_popov_insertion μ T hT act hadd hper hp f hi F₁ hF₁ φ₁ hφ₁ hSlice₁ hint₁
  have e₂ := circle_faddeev_popov_insertion μ T hT act hadd hper hp f hi F₂ hF₂ φ₂ hφ₂ hSlice₂ hint₂
  have hc : 2 * (T / 2) / T = 1 := by field_simp
  rw [hnorm₁, hc, one_mul] at e₁
  rw [hnorm₂, hc, one_mul] at e₂
  exact ⟨e₁.trans e₂.symm, e₁⟩

end Coelestis.QuantumFieldTheory
