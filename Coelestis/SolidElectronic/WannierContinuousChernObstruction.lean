import Mathlib

/-!
# BS-15 · Vanishing continuum Berry flux for a global periodic section

For a twice continuously differentiable rank-one orbital section on
a two-dimensional cell with opposite edges identified, take the
Berry connection from the imaginary part of the section paired with
its Cartesian partial derivatives. The curl has zero integral over the
cell because opposite-edge tangential connections agree. This gives the
continuum vanishing-Chern implication for such a global section, in the
periodic angular gauge. Constructing a section from vanishing Chern
numbers, the discrete refinement limit, and the analytic-frame
equivalence are separate.
-/

set_option autoImplicit false
namespace Coelestis.SolidElectronic

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

/-- Curvature of a real connection on a Cartesian momentum cell. -/
noncomputable def berryConnectionCurl (Ax Ay : ℝ × ℝ → ℝ) (k : ℝ × ℝ) : ℝ :=
  fderiv ℝ Ay k (1, 0) - fderiv ℝ Ax k (0, 1)

/-- Periodic tangential connection traces imply zero total Berry curvature. -/
theorem berry_connection_periodic_flux_zero (Ax Ay : ℝ × ℝ → ℝ) (a b : ℝ × ℝ)
    (hab : a ≤ b) (hx : ContDiff ℝ 1 Ax) (hy : ContDiff ℝ 1 Ay)
    (hEdgesX : ∀ y : ℝ, Ay (a.1, y) = Ay (b.1, y))
    (hEdgesY : ∀ x : ℝ, Ax (x, a.2) = Ax (x, b.2)) :
    (∫ k in Icc a b, berryConnectionCurl Ax Ay k) = 0 := by
  have hi : IntegrableOn (berryConnectionCurl Ax Ay) (Icc a b) := by
    have h1 := (hy.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const (y := ((1 : ℝ), (0 : ℝ)))))
    have h2 := (hx.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (1 : ℝ)))))
    exact (h1.sub h2).continuousOn.integrableOn_compact isCompact_Icc
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    Ay (fun k => -Ax k) (fderiv ℝ Ay) (fun k => -fderiv ℝ Ax k) a b hab
    hy.continuous.continuousOn hx.continuous.neg.continuousOn
    (fun k _ => (hy.differentiable one_ne_zero k).hasFDerivAt)
    (fun k _ => ((hx.differentiable one_ne_zero k).hasFDerivAt).neg)
    (by simpa only [berryConnectionCurl, sub_eq_add_neg, ContinuousLinearMap.neg_apply] using! hi)
  simpa only [← hEdgesY, ← hEdgesX, sub_self, zero_add, neg_add_cancel,
    ContinuousLinearMap.neg_apply, ← sub_eq_add_neg, berryConnectionCurl] using h

/-- Berry potential from a scalar-band section and a tangent direction. -/
noncomputable def berrySectionConnection {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (v : ℝ × ℝ) (k : ℝ × ℝ) : ℝ :=
  (∑ i, conj (u i k) * fderiv ℝ (u i) k v).im

/-- A global twice differentiable periodic section supplies a vanishing curvature integral. -/
theorem berry_periodic_section_curvature_zero {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (a b : ℝ × ℝ) (hab : a ≤ b)
    (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hEdgesX : ∀ i y, u i (a.1, y) = u i (b.1, y))
    (hEdgesY : ∀ i x, u i (x, a.2) = u i (x, b.2)) :
    (∫ k in Icc a b, berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0 := by
  have hConn (v : ℝ × ℝ) : ContDiff ℝ 1 (berrySectionConnection u v) := by
    unfold berrySectionConnection
    apply Complex.imCLM.contDiff.comp
    apply ContDiff.sum
    intro i _
    have hd := (hu i).fderiv_right (m := 1) (by norm_num)
    exact (Complex.conjCLE.contDiff.comp ((hu i).of_le (by norm_num))).mul
      (hd.clm_apply contDiff_const)
  have hDX (i : ι) (x y : ℝ) : deriv (fun t => u i (t, y)) x =
      fderiv ℝ (u i) (x, y) (1, 0) := by
    have hPath : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (((hu i).differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt x hPath).deriv
  have hDY (i : ι) (x y : ℝ) : deriv (fun t => u i (x, t)) y =
      fderiv ℝ (u i) (x, y) (0, 1) := by
    have hPath : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (((hu i).differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt y hPath).deriv
  apply berry_connection_periodic_flux_zero _ _ a b hab (hConn _) (hConn _)
  · intro y
    unfold berrySectionConnection
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hEdgesX, ← hDY, ← hDY, funext (hEdgesX i)]
  · intro x
    unfold berrySectionConnection
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hEdgesY, ← hDX, ← hDX, funext (hEdgesY i)]

end Coelestis.SolidElectronic
