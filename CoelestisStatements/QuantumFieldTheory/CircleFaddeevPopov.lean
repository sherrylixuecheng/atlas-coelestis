import CoelestisStatements.QuantumFieldTheory.GaugeOrbitInsertion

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
  sorry

/-- **Two Gribov copies.** If `h' ≥ 0` on `[a, b]`, `h' ≤ 0` on `[b, c]` and `h a = h c`, then
`∫_a^c |h'| φ(h) = 2 ∫_{h a}^{h b} φ`. -/
theorem gribov_two_copy (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hac : h a = h c)
    (hup : ∀ t ∈ Icc a b, 0 ≤ deriv h t) (hdown : ∀ t ∈ Icc b c, deriv h t ≤ 0) :
    ∫ t in a..c, |deriv h t| * φ (h t) = 2 * ∫ y in h a..h b, φ y := by
  sorry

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
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
