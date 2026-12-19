import Lightlike.Spacetime.KillingOrbitFLRW
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension


/-!
# AC-36.1 · A local chart on the translation section of the Killing orbit

Lightlike's local FLRW pullback uses time and all twelve Killing parameters. Restrict
the map by setting the rotation parameters to zero. In four ambient dimensions,
independence of the curve velocity and the three translation vectors yields an
invertible derivative. If the restricted map is locally C¹, the inverse function
theorem gives an open partial homeomorphism with a C¹ inverse at the base point.
The metric identities on the translation section come from the same orbit witness.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Astrophysics

open Lightlike Lightlike.SpaceForm Metric

/-- The FLRW pullback supplied by the Killing algebra restricts to time and the three
translation parameters and gives a local chart under local C¹ regularity. -/
theorem flrw_of_killing_algebra_translation_chart
    (k : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hDim : Module.finrank ℝ E = 4)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Y : Idx → E → E)
    (c c' : ℝ → E) (t₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hYc : ∀ i, ContDiffAt ℝ 1 (Y i) (c t₀))
    (hYd : ∀ i, ∀ y ∈ ball (c t₀) ρ, DifferentiableAt ℝ (Y i) y)
    (hGd : ∀ y ∈ ball (c t₀) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ i, ∀ y ∈ ball (c t₀) ρ, ∀ u w : E,
      fderiv ℝ G y (Y i y) u w + G y (fderiv ℝ (Y i) y u) w + G y u (fderiv ℝ (Y i) y w) = 0)
    (hS : ∀ i j, ∀ y ∈ ball (c t₀) ρ,
      VectorField.lieBracket ℝ (Y i) (Y j) y = ∑ e, S k i j e • Y e y)
    (hSym : ∀ y ∈ ball (c t₀) ρ, ∀ u w : E, G y u w = G y w u)
    (hc : ∀ t, HasDerivAt c (c' t) t)
    (hIso : ∀ t, ∀ a b : Fin 3, Y (.inr (a, b)) (c t) = 0)
    (hIndependent : LinearIndependent ℝ
      (Sum.elim (fun _ : Unit => c' t₀) (fun i : Fin 3 => Y (.inl i) (c t₀)))) :
    ∃ (ε : ℝ) (Φ : ℝ × (Idx → ℝ) → E) (o₂ : (Idx → ℝ) → (Fin 3 → ℝ)),
      let lift : (Fin 3 → ℝ) → (Idx → ℝ) := fun x => Sum.elim x (fun _ => 0)
      let F : ℝ × (Fin 3 → ℝ) → E := fun p => Φ (p.1, lift p.2)
      ε > 0 ∧ o₂ 0 = 0 ∧
      (∀ t ∈ ball t₀ ε, F (t, 0) = c t ∧
        ∀ x : Fin 3 → ℝ, lift x ∈ ball 0 ε →
          G (F (t, x)) (fderiv ℝ F (t, x) (1, 0)) (fderiv ℝ F (t, x) (1, 0)) =
            G (c t) (c' t) (c' t) ∧
          (∀ v, G (F (t, x)) (fderiv ℝ F (t, x) (1, 0)) (fderiv ℝ F (t, x) (0, v)) = 0) ∧
          ∀ v w, G (F (t, x)) (fderiv ℝ F (t, x) (0, v)) (fderiv ℝ F (t, x) (0, w)) =
            G (c t) (Y (.inl 0) (c t)) (Y (.inl 0) (c t)) *
              SpaceForm.metric k (o₂ (lift x)) (fderiv ℝ o₂ (lift x) (lift v))
                (fderiv ℝ o₂ (lift x) (lift w))) ∧
      (ContDiffAt ℝ 1 F (t₀, 0) →
        ∃ (D : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] E)
          (e : OpenPartialHomeomorph (ℝ × (Fin 3 → ℝ)) E),
          fderiv ℝ F (t₀, 0) = D.toContinuousLinearMap ∧
          (t₀, 0) ∈ e.source ∧ (e : (ℝ × (Fin 3 → ℝ)) → E) = F ∧
          ContDiffAt ℝ 1 (e.symm : E → (ℝ × (Fin 3 → ℝ))) (c t₀)) := by
  sorry

end Coelestis.Astrophysics
