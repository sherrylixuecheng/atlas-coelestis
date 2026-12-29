import Coelestis.Plasma.VlasovPhaseSpaceConservation

/-!
# Cutoff energy for the difference of two periodic Vlasov solutions (PL-16)

For two solutions evaluated at a given time, differentiate the velocity-cutoff
square of their difference along the first solution's characteristics. The two
volume transport terms vanish on the period cell and across the compact velocity
support. The resulting identity retains the velocity weight derivative and the
force difference acting on the second solution.

The unit-period coordinates are those of `vlasov_torus_integral_hasDerivAt`.
Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory

/-- Exact time derivative of the cutoff-weighted squared difference for two classical
periodic Vlasov equations. Compact support belongs to the weight. -/
theorem landauCutoffDifference_hasDerivAt {d : ℕ}
    (f g : ℝ → VlasovPhaseSpace d → ℝ)
    (E F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hE : ∀ s, Continuous (E s)) (hw : ContDiff ℝ 1 w)
    (hPerF : ∀ s x v i, f s (x + Pi.single i 1, v) = f s (x, v))
    (hPerG : ∀ s x v i, g s (x + Pi.single i 1, v) = g s (x, v))
    (hSupp : ∃ R : ℝ, ∀ v, R < ‖v‖ → w v = 0) (t : ℝ)
    (hPdeF : ∀ z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hPdeG : ∀ z, fderiv ℝ (Function.uncurry g) (t, z) (1, (z.2, F t z.1)) = 0) :
    HasDerivAt
      (fun s => ∫ z, w z.2 * (g s z - f s z) ^ 2 ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ w z.2 (E t z.1) * (g t z - f t z) ^ 2 +
        2 * w z.2 * (g t z - f t z) *
          fderiv ℝ (Function.uncurry g) (t, z) (0, (0, E t z.1 - F t z.1))
        ∂(vlasovTorusMeasure d)) t := by
  let Q (s : ℝ) (z : VlasovPhaseSpace d) := w z.2 * (g s z - f s z) ^ 2
  have hQ : ContDiff ℝ 1 (Function.uncurry Q) :=
    (hw.comp (contDiff_snd.comp contDiff_snd)).mul ((hg.sub hf).pow 2)
  obtain ⟨R, hR⟩ := hSupp
  have hSuppQ (t₀ : ℝ) : ∃ R' : ℝ, ∀ s ∈ Metric.ball t₀ 1, ∀ x v, R' < ‖v‖ →
      Q s (x, v) = 0 := by
    refine ⟨R, fun s _ x v hv => ?_⟩
    simp [Q, hR v hv]
  have hPerQ (s : ℝ) (x v : Fin d → ℝ) (i : Fin d) :
      Q s (x + Pi.single i 1, v) = Q s (x, v) := by
    simp only [Q, hPerF, hPerG]
  have h := vlasov_torus_integral_hasDerivAt Q E hQ hE hPerQ hSuppQ t
  refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  let e : ℝ × VlasovPhaseSpace d := (1, (z.2, E t z.1))
  let e' : ℝ × VlasovPhaseSpace d := (1, (z.2, F t z.1))
  let force : ℝ × VlasovPhaseSpace d := (0, (0, E t z.1 - F t z.1))
  have hSub : e - e' = force := by
    simp [e, e', force, Prod.sub_def]
  have hfAt := ((hf.differentiable one_ne_zero) (t, z)).hasFDerivAt
  have hgAt := ((hg.differentiable one_ne_zero) (t, z)).hasFDerivAt
  have hVel := (hasFDerivAt_snd (𝕜 := ℝ)
      (E := Fin d → ℝ) (F := Fin d → ℝ) (p := z)).comp (t, z)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := VlasovPhaseSpace d) (p := (t, z)))
  have hwAt := ((hw.differentiable one_ne_zero) z.2).hasFDerivAt.comp (t, z) hVel
  have hprod := hwAt.mul ((hgAt.sub hfAt).pow 2)
  have hfun : Function.uncurry Q =
      (w ∘ Prod.snd ∘ Prod.snd) *
        (fun p => (Function.uncurry g - Function.uncurry f) p ^ 2) := rfl
  have hForce :
      fderiv ℝ (Function.uncurry g) (t, z) e =
        fderiv ℝ (Function.uncurry g) (t, z) force := by
    rw [← hSub, map_sub, show fderiv ℝ (Function.uncurry g) (t, z) e' = 0 from hPdeG z, sub_zero]
  change fderiv ℝ (Function.uncurry Q) (t, z) e =
    fderiv ℝ w z.2 (E t z.1) * (g t z - f t z) ^ 2 +
      2 * w z.2 * (g t z - f t z) * fderiv ℝ (Function.uncurry g) (t, z) force
  rw [hfun, hprod.fderiv]
  simp only [Function.uncurry_apply_pair, Function.comp_apply, Pi.sub_apply,
    add_apply, sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul, e]
  rw [show fderiv ℝ (Function.uncurry g) (t, z) (1, (z.2, E t z.1)) = _ from hForce,
    hPdeF z]
  ring

end Coelestis.Plasma
