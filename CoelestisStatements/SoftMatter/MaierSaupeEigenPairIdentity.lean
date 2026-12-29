import Mathlib

/-!
# PS-14 · Rotation identity for Maier–Saupe critical points in the eigenframe

Setting (Fatkullin–Slastikov 2005, eqs. (31)–(33) and appendix A): a critical point of the
Maier–Saupe free energy on the unit sphere `S² ⊂ ℝ³` has density proportional to
`W(x) = exp(α Σₖ λₖ xₖ²)` in the eigenframe of its order tensor (`α = 1/τ`), and the eigenvalues
satisfy the self-consistency equations `λₖ ∫ W dμ = ∫ xₖ² W dμ` for the surface measure `μ`. Here
`μ` is any finite measure carried by the unit sphere and invariant under rotations of the
coordinate plane `(i, j)`; the normalized surface measure is one such measure.

Version: one step of the axial-symmetry theorem (Fatkullin–Slastikov, Lemma 1 (iii)). Invariance
under rotations in the `(i, j)` plane gives the identity
`∫ (xᵢ² − xⱼ²) W dμ = 2α(λᵢ − λⱼ) ∫ xᵢ² xⱼ² W dμ`.
For a critical point this becomes `(λᵢ − λⱼ)(Z − 2α ∫ xᵢ² xⱼ² W dμ) = 0`: two distinct eigenvalues
force `∫ xᵢ² xⱼ² W dμ = Z/(2α)`. Since `xᵢ² xⱼ² ≤ 1/4` on the sphere, for `α < 2` all eigenvalues
coincide, so the isotropic state is the only critical point there.

Proof sketch: differentiate `t ↦ ∫ G(Rₜ x) dμ`, `G = xᵢ xⱼ W`, at `t = 0` under the integral
(dominated, since everything is bounded on the sphere); the function is constant by invariance.

Not covered: the remaining case of three distinct eigenvalues for `α ≥ 2` (Fatkullin–Slastikov use
Bessel-function monotonicity, their Proposition 2), the reduction of an arbitrary critical density
to the eigenframe form, and the classification of the axial solutions (PS-51, PS-52).
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Filter

/-- Rotation by the angle `t` in the `(i, j)` coordinate plane of `ℝ³`. -/
noncomputable def maierSaupePlaneRotation (i j : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k => if k = i then Real.cos t * x i - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x j else x k)

/-- Maier–Saupe Boltzmann weight `exp(α Σₖ λₖ xₖ²)` in the eigenframe of the order tensor. -/
noncomputable def maierSaupeEigenWeight (α : ℝ) (lam : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (α * ∑ k, lam k * x k ^ 2)

/-- The infinitesimal-rotation identity for the eigenframe Maier–Saupe weight. -/
theorem maierSaupe_eigen_rotation_identity (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure μ] (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1) (i j : Fin 3) (hij : i ≠ j)
    (hrot : ∀ t : ℝ, μ.map (maierSaupePlaneRotation i j t) = μ) (α : ℝ) (lam : Fin 3 → ℝ) :
    ∫ x, (x i ^ 2 - x j ^ 2) * maierSaupeEigenWeight α lam x ∂μ =
      2 * α * (lam i - lam j) * ∫ x, x i ^ 2 * x j ^ 2 * maierSaupeEigenWeight α lam x ∂μ := by
  sorry

/-- At a Maier–Saupe critical point in its eigenframe, two distinct eigenvalues force
`2α ∫ xᵢ² xⱼ² W dμ = Z`. -/
theorem maierSaupe_eigen_pair_identity (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure μ] (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1) (i j : Fin 3) (hij : i ≠ j)
    (hrot : ∀ t : ℝ, μ.map (maierSaupePlaneRotation i j t) = μ) (α : ℝ) (lam : Fin 3 → ℝ)
    (hself : ∀ k : Fin 3, ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂μ =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂μ) :
    (lam i - lam j) * ((∫ x, maierSaupeEigenWeight α lam x ∂μ) -
      2 * α * ∫ x, x i ^ 2 * x j ^ 2 * maierSaupeEigenWeight α lam x ∂μ) = 0 := by
  sorry

/-- For `α < 2` (temperature `τ > 1/2`), every Maier–Saupe critical point in the eigenframe is
isotropic in the `(i, j)` plane: `λᵢ = λⱼ`. -/
theorem maierSaupe_eigen_equal_of_lt_two (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsProbabilityMeasure μ] (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1) (i j : Fin 3) (hij : i ≠ j)
    (hrot : ∀ t : ℝ, μ.map (maierSaupePlaneRotation i j t) = μ) (α : ℝ) (hα : α < 2)
    (lam : Fin 3 → ℝ)
    (hself : ∀ k : Fin 3, ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂μ =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂μ) :
    lam i = lam j := by
  sorry

end Coelestis.SoftMatter
