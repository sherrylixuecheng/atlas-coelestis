import Coelestis.SolidElectronic.EffectiveMassTaylorWindow
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# BS-09 · Continuum effective-mass residual on a compact momentum window

Take a one-dimensional compact momentum window with Lebesgue measure and
a continuum fibre equation with scalar convolution potential. Project its
given continuous solution onto a normalized Lipschitz Bloch band. The
quadratic effective-mass action differs from the projected energy by
explicit dispersion, Bloch-overlap and band-complement contributions.
This estimate takes the continuum fibre equation and band as inputs.

The projection and Taylor steps follow the finite-band envelope argument of
Luttinger and Kohn, 1955, *Motion of electrons and holes in perturbed
periodic fields*. The microscopic Bloch reduction remains an explicit input.
-/

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Continuum-momentum quadratic dispersion plus a scalar convolution
restricted to the specified window. -/
noncomputable def continuumEnvelopeAction (a b : ℝ) (ε : ℝ → ℝ)
    (V : ℝ → ℂ) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (ε p : ℂ) * f p + ∫ q in Icc a b, V (p - q) * f q

/-- The continuum fibre equation controls the residual of the quadratic
one-band action. The off-band input is the explicit norm of the actual
orthogonal complement of the given solution. -/
theorem effective_mass_continuum_window_residual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u ψ : ℝ → H)
    (hV : Continuous V) (hψ : Continuous ψ)
    (hu : ∀ q, ‖u q‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy M p : ℝ) (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ uIcc (0 : ℝ) p, |iteratedDeriv 3 ε t| ≤ M)
    (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric)
    (hband : A (u p) = (ε p : ℂ) • u p)
    (hEq : A (ψ p) + (∫ q in Icc a b, V (p - q) • ψ q) = (energy : ℂ) • ψ p) :
    let f := fun q => ⟪u q, ψ q⟫_ℂ
    let χ := fun q => ψ q - f q • u q
    ‖continuumEnvelopeAction a b (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V f p -
        (energy : ℂ) * f p‖ ≤
      (M * |p| ^ 3 / 6) * ‖f p‖ +
        ∫ q in Icc a b, ‖V (p - q)‖ * ((L : ℝ) * |p - q| * ‖f q‖ + ‖χ q‖) := by
  let f := fun q => ⟪u q, ψ q⟫_ℂ
  let χ := fun q => ψ q - f q • u q
  let U := fun q => V (p - q)
  let B := fun q => U q * ⟪u p, ψ q⟫_ℂ
  let F := fun q => U q * f q
  let D := envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)
  have hU : Continuous U := hV.comp (continuous_const.sub continuous_id)
  have hf : Continuous f := hLip.continuous.inner hψ
  have hχ : Continuous χ := hψ.sub (hf.smul hLip.continuous)
  have hB : IntegrableOn B (Icc a b) :=
    (hU.mul (continuous_const.inner hψ)).continuousOn.integrableOn_Icc
  have hF : IntegrableOn F (Icc a b) :=
    (hU.mul hf).continuousOn.integrableOn_Icc
  have hw : IntegrableOn (fun q => U q • ψ q) (Icc a b) :=
    (hU.smul hψ).continuousOn.integrableOn_Icc
  have hprojected : (ε p : ℂ) * f p + (∫ q in Icc a b, B q) = (energy : ℂ) * f p := by
    have hAinner : ⟪u p, A (ψ p)⟫_ℂ = (ε p : ℂ) * f p := by
      rw [← hA (u p) (ψ p), hband, inner_smul_left, Complex.conj_ofReal]
    have hIntegral : ⟪u p, (∫ q in Icc a b, U q • ψ q)⟫_ℂ = ∫ q in Icc a b, B q := by
      simpa only [innerSL_apply_apply, inner_smul_right, B] using
        ((innerSL ℂ (u p)).integral_comp_comm hw).symm
    have h := congrArg (fun v : H => ⟪u p, v⟫_ℂ) hEq
    simpa only [inner_add_right, inner_smul_right, hAinner, hIntegral, f, U] using h
  have hdiff :
      continuumEnvelopeAction a b D V f p - (energy : ℂ) * f p =
        ((D p - ε p : ℝ) : ℂ) * f p + ∫ q in Icc a b, (F q - B q) := by
    rw [← hprojected, integral_sub hF hB, Complex.ofReal_sub]
    unfold continuumEnvelopeAction
    change ((D p : ℂ) * f p + (∫ q in Icc a b, F q)) -
      ((ε p : ℂ) * f p + (∫ q in Icc a b, B q)) = _
    ring
  have hpoint (q : ℝ) : ‖F q - B q‖ ≤
      ‖U q‖ * ((L : ℝ) * |p - q| * ‖f q‖ + ‖χ q‖) := by
    have hsplit : ψ q = f q • u q + χ q := by dsimp [χ]; abel
    have hinner : ⟪u p, ψ q⟫_ℂ = f q * ⟪u p, u q⟫_ℂ + ⟪u p, χ q⟫_ℂ := by
      rw [← inner_smul_right, ← inner_add_right, ← hsplit]
    have he : F q - B q =
        U q * ((1 - ⟪u p, u q⟫_ℂ) * f q - ⟪u p, χ q⟫_ℂ) := by
      dsimp only [F, B]
      rw [hinner]
      ring
    rw [he, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_one_sub_blochOverlap_le u hu hLip p q) (norm_nonneg _)
    · simpa only [hu p, one_mul] using norm_inner_le_norm (u p) (χ q)
  have hmajor : IntegrableOn (fun q =>
      ‖U q‖ * ((L : ℝ) * |p - q| * ‖f q‖ + ‖χ q‖)) (Icc a b) :=
    (hU.norm.mul (((continuous_const.mul (continuous_const.sub continuous_id).abs).mul
      hf.norm).add hχ.norm)).continuousOn.integrableOn_Icc
  change ‖continuumEnvelopeAction a b D V f p - (energy : ℂ) * f p‖ ≤ _
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (effective_mass_taylor_cubic ε M p hsmooth hstationary hthird) (norm_nonneg _)
  · exact norm_integral_le_of_norm_le hmajor (Filter.Eventually.of_forall hpoint)

end Coelestis.SolidElectronic
