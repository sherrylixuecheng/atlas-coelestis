import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# PP-32 · Yang–Mills Bianchi identity for second-order jets

For an associative algebra, regard A, D and S as connection values, first
derivatives and second derivatives. Assume equality of the two mixed
derivative orders, and expand the covariant curvature derivative using the
Leibniz rule. The three cyclic terms cancel by the commutator Jacobi identity.
The theorem can be applied to smooth connection germs and does not require
a choice of gauge or a field equation.
-/

namespace Coelestis.ParticlePhysics

/-- Curvature components of a connection with first derivatives D. -/
def ymJetCurvature {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (i j : Fin 3) : R :=
  D i j - D j i + (A i * A j - A j * A i)

/-- Covariant component ∇ᵢFⱼₖ, expanded by the product rule. -/
def ymJetCovariantCurvature {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (S : Fin 3 → Fin 3 → Fin 3 → R) (i j k : Fin 3) : R :=
  S i j k - S i k j + (D i j * A k - A k * D i j) + (A j * D i k - D i k * A j) +
    (A i * ymJetCurvature A D j k - ymJetCurvature A D j k * A i)

/-- The cyclic covariant derivative of curvature vanishes for commuting mixed jets. -/
theorem ym_jet_bianchi {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (S : Fin 3 → Fin 3 → Fin 3 → R) (hMixed : ∀ i j k, S i j k = S j i k) :
    ymJetCovariantCurvature A D S 0 1 2 + ymJetCovariantCurvature A D S 1 2 0 +
    ymJetCovariantCurvature A D S 2 0 1 = 0 := by
  unfold ymJetCovariantCurvature ymJetCurvature
  rw [hMixed 1 0 2, hMixed 2 1 0, hMixed 2 0 1]
  noncomm_ring

-- ==== appended: R-POOL-1 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## PP-32.5 · Gauge covariance of the field strength for smooth fields

Version: smooth (differentiable) gauge fields and gauge transformations, no formal jets.
Spacetime is any real normed space `E` (for instance `ℝ⁴`) with directions `e μ`, so that
`∂_μ f = fderiv ℝ f · (e μ)`. Fields and the transformation take values in a real normed algebra
`𝔸` (for instance `n × n` complex matrices with an operator norm), not necessarily commutative.
`F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]`; a differentiable `g` with a `C²` pointwise two-sided
inverse acts by `A_μ ↦ g A_μ g⁻¹ + g ∂_μ g⁻¹`. Theorem: the transformed field strength is
`g F_μν g⁻¹` at every point. Proof: noncommutative product rule, symmetry of the second
derivatives of `g⁻¹` (Schwarz), the differentiated relation `∂g g⁻¹ + g ∂g⁻¹ = 0` and ring
algebra. Not covered: principal bundles and Lie-group-valued transformations on manifolds.
Added by Claude Opus 5.5 medium (R-POOL-1, 2026-12-25); restores PP-01 for smooth fields.
-/

section SmoothGaugeCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable {ι : Type*}

/-- Field strength `F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` of a smooth gauge field, with partial
derivatives along the directions `e μ`. -/
noncomputable def ymFieldStrength (e : ι → E) (A : ι → E → 𝔸) (μ ν : ι) (x : E) : 𝔸 :=
  fderiv ℝ (A ν) x (e μ) - fderiv ℝ (A μ) x (e ν) + (A μ x * A ν x - A ν x * A μ x)

/-- Gauge transform `A_μ ↦ g A_μ g⁻¹ + g ∂_μ g⁻¹`, with `ginv` the pointwise inverse of `g`. -/
noncomputable def ymGaugeTransform (e : ι → E) (g ginv : E → 𝔸) (A : ι → E → 𝔸) (μ : ι) :
    E → 𝔸 :=
  fun x => g x * A μ x * ginv x + g x * fderiv ℝ ginv x (e μ)

/-- The noncommutative algebra behind the covariance law: the five product-rule terms of
`∂_μ A'_ν` minus those of `∂_ν A'_μ`, plus `[A'_μ, A'_ν]`, equal `g F h`, given `g h = h g = 1`
and the differentiated relation `∂g h + g ∂h = 0` in both directions. -/
private lemma gauge_algebra {R : Type*} [Ring R] (g h a b dab dba gm gn hm hn hmn : R)
    (hgh : g * h = 1) (hhg : h * g = 1) (hm0 : gm * h + g * hm = 0)
    (hn0 : gn * h + g * hn = 0) :
    (gm * b * h + g * dab * h + g * b * hm + (gm * hn + g * hmn)) -
        (gn * a * h + g * dba * h + g * a * hn + (gn * hm + g * hmn)) +
        ((g * a * h + g * hm) * (g * b * h + g * hn) -
          (g * b * h + g * hn) * (g * a * h + g * hm)) =
      g * (dab - dba + (a * b - b * a)) * h := by
  have hg' : ∀ X : R, h * (g * X) = X := fun X => by rw [← mul_assoc, hhg, one_mul]
  have em : hm = -(h * (gm * h)) := by
    rw [← hg' hm, eq_neg_of_add_eq_zero_right hm0, mul_neg]
  have en : hn = -(h * (gn * h)) := by
    rw [← hg' hn, eq_neg_of_add_eq_zero_right hn0, mul_neg]
  have hh' : ∀ X : R, g * (h * X) = X := fun X => by rw [← mul_assoc, hgh, one_mul]
  subst em en
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, hg', hh', neg_mul, mul_neg]
  noncomm_ring

/-- Gauge covariance of the Yang–Mills field strength for smooth fields: if `g` is differentiable
with a `C²` pointwise inverse `ginv` and every component `A μ` is differentiable, then the field
strength of `g A g⁻¹ + g ∂ g⁻¹` is `g F g⁻¹` at every point. -/
theorem ym_fieldStrength_gauge_covariant (e : ι → E) (g ginv : E → 𝔸) (A : ι → E → 𝔸)
    (hg : Differentiable ℝ g) (hginv : ContDiff ℝ 2 ginv)
    (hInv : ∀ x, g x * ginv x = 1 ∧ ginv x * g x = 1)
    (hA : ∀ μ, Differentiable ℝ (A μ)) (μ ν : ι) (x : E) :
    ymFieldStrength e (ymGaugeTransform e g ginv A) μ ν x =
      g x * ymFieldStrength e A μ ν x * ginv x := by
  have hh1 : Differentiable ℝ ginv := hginv.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ ginv) :=
    (hginv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ ginv x :=
    hginv.contDiffAt.isSymmSndFDerivAt (by simp)
  -- derivative of one transformed component along a direction
  have hderiv : ∀ α β : ι, fderiv ℝ (ymGaugeTransform e g ginv A β) x (e α) =
      fderiv ℝ g x (e α) * A β x * ginv x + g x * fderiv ℝ (A β) x (e α) * ginv x +
        g x * A β x * fderiv ℝ ginv x (e α) +
        (fderiv ℝ g x (e α) * fderiv ℝ ginv x (e β) +
          g x * fderiv ℝ (fderiv ℝ ginv) x (e α) (e β)) := by
    intro α β
    have hev : HasFDerivAt (fun y => fderiv ℝ ginv y (e β))
        ((fderiv ℝ ginv x).comp (0 : E →L[ℝ] E) + (fderiv ℝ (fderiv ℝ ginv) x).flip (e β)) x :=
      (hD x).hasFDerivAt.clm_apply (hasFDerivAt_const (e β) x)
    have H : HasFDerivAt (fun y => g y * A β y * ginv y + g y * fderiv ℝ ginv y (e β)) _ x :=
      ((((hg x).hasFDerivAt.mul' ((hA β) x).hasFDerivAt).mul'
        (hh1 x).hasFDerivAt).add ((hg x).hasFDerivAt.mul' hev))
    have hfun : ymGaugeTransform e g ginv A β =
        fun y => g y * A β y * ginv y + g y * fderiv ℝ ginv y (e β) := rfl
    rw [hfun, H.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      zero_apply, ContinuousLinearMap.flip_apply, Pi.mul_apply, map_zero, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      zero_add]
    noncomm_ring
  -- the differentiated inverse relation
  have hrel : ∀ α : ι, fderiv ℝ g x (e α) * ginv x + g x * fderiv ℝ ginv x (e α) = 0 := by
    intro α
    have H := (hg x).hasFDerivAt.mul' (hh1 x).hasFDerivAt
    have hconst : g * ginv = fun _ => (1 : 𝔸) := funext fun y => (hInv y).1
    rw [hconst] at H
    have h0 := H.unique (hasFDerivAt_const (1 : 𝔸) x)
    have := congrArg (fun L : E →L[ℝ] 𝔸 => L (e α)) h0
    simpa [add_apply, smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_comm] using this
  unfold ymFieldStrength
  rw [hderiv μ ν, hderiv ν μ, hsymm.eq (e ν) (e μ)]
  simp only [ymGaugeTransform]
  exact gauge_algebra (g x) (ginv x) (A μ x) (A ν x) _ _ _ _ _ _ _ (hInv x).1 (hInv x).2
    (hrel μ) (hrel ν)

end SmoothGaugeCovariance

end Coelestis.ParticlePhysics
