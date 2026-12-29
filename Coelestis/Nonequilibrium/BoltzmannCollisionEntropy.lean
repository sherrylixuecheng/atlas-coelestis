import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# NE-34 · Boltzmann collision entropy dissipation

On a collision measure space, let `a, b` be the strictly positive pre- and post-collision
population products, and `K` a nonnegative collision weight. Given the symmetrized entropy
balance for a differentiable H functional, the collision dissipation makes H antitone on a
convex time set. Vanishing dissipation is equivalent to equality of the products almost
everywhere on the positive-weight collisions.

The proof uses strict monotonicity of the logarithm, the integral of a nonnegative function,
and the mean value theorem.

Appended (NE-34.6–NE-34.7, Claude Opus 5.5 medium): Boltzmann's symmetrization is derived. If the
partner exchange `σ` and the pre/post exchange `τ` are commuting measure-preserving involutions of
the collision space that fix the kernel, the weak collision term tested with `log f` equals minus
the dissipation, so the weak Boltzmann equation for `dH/dt` makes `H` antitone. The weak form of
`dH/dt` stays a hypothesis, and the classification of collision invariants as Maxwellians is
outside this formulation.
-/

namespace Coelestis.Nonequilibrium

open MeasureTheory

set_option autoImplicit false

/-- The logarithmic dissipation of a pair of positive population products. -/
noncomputable def collisionEntropyPair (a b : ℝ) : ℝ :=
  (a - b) * (Real.log a - Real.log b)

theorem collisionEntropyPair_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ collisionEntropyPair a b := by
  unfold collisionEntropyPair
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log ha h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hb h))

theorem collisionEntropyPair_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    collisionEntropyPair a b = 0 ↔ a = b := by
  rw [collisionEntropyPair, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_iff_left_of_imp (Real.log_injOn_pos ha hb)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetrized dissipation, with the conventional factor of one quarter. -/
noncomputable def collisionEntropyDissipation (μ : Measure Ω) (K a b : Ω → ℝ) : ℝ :=
  (∫ x, K x * collisionEntropyPair (a x) (b x) ∂μ) / 4

theorem collisionEntropyDissipation_nonneg (μ : Measure Ω) (K a b : Ω → ℝ)
    (hK : 0 ≤ᵐ[μ] K) (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x) :
    0 ≤ collisionEntropyDissipation μ K a b := by
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  filter_upwards [hK, ha, hb] with x hKx hax hbx
  exact mul_nonneg hKx (collisionEntropyPair_nonneg hax hbx)

theorem collisionEntropyDissipation_eq_zero_iff (μ : Measure Ω) (K a b : Ω → ℝ)
    (hK : 0 ≤ᵐ[μ] K) (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x)
    (hIntegrable : Integrable (fun x => K x * collisionEntropyPair (a x) (b x)) μ) :
    collisionEntropyDissipation μ K a b = 0 ↔ ∀ᵐ x ∂μ, 0 < K x → a x = b x := by
  have hNonneg : 0 ≤ᵐ[μ] fun x => K x * collisionEntropyPair (a x) (b x) := by
    filter_upwards [hK, ha, hb] with x hKx hax hbx
    exact mul_nonneg hKx (collisionEntropyPair_nonneg hax hbx)
  rw [collisionEntropyDissipation, div_eq_zero_iff, or_iff_left_of_imp (by norm_num),
    integral_eq_zero_iff_of_nonneg_ae hNonneg hIntegrable]
  apply Filter.eventually_congr
  filter_upwards [hK, ha, hb] with x hKx hax hbx
  change K x * collisionEntropyPair (a x) (b x) = 0 ↔ _
  rw [mul_eq_zero, collisionEntropyPair_eq_zero_iff hax hbx]
  rcases hKx.eq_or_lt with hx | hx
  · simp [← hx]
  · exact ⟨fun h _ => h.resolve_left hx.ne', fun h => Or.inr (h hx)⟩

theorem boltzmannH_antitone_of_collision_balance (μ : Measure Ω) (K : Ω → ℝ)
    (a b : ℝ → Ω → ℝ) (H : ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s)
    (hContinuous : ContinuousOn H s) (hK : 0 ≤ᵐ[μ] K)
    (ha : ∀ t ∈ interior s, ∀ᵐ x ∂μ, 0 < a t x)
    (hb : ∀ t ∈ interior s, ∀ᵐ x ∂μ, 0 < b t x)
    (hBalance : ∀ t ∈ interior s,
      HasDerivAt H (-collisionEntropyDissipation μ K (a t) (b t)) t) :
    AntitoneOn H s := by
  apply antitoneOn_of_deriv_nonpos hs hContinuous
  · exact fun t ht => (hBalance t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hBalance t ht).deriv]
    exact neg_nonpos.mpr (collisionEntropyDissipation_nonneg μ K _ _ hK (ha t ht) (hb t ht))

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## NE-34.6–NE-34.7 · The symmetrized entropy balance derived from the collision symmetries

Boltzmann's symmetrization: on the collision space `Ω` (pairs of incoming velocities with the
collision parameters), let `v, w : Ω → V` be the two incoming velocities, `σ` the exchange of the
two partners and `τ` the exchange of incoming and outgoing pairs, so the outgoing velocities are
`v ∘ τ`, `w ∘ τ`. If `σ` and `τ` are commuting measure-preserving involutions that leave the
collision kernel `K` invariant, with `v ∘ σ = w` and `w ∘ σ = v`, then for every positive
distribution `f` the weak collision term tested with `log f`,
`∫ K (f'f'_* − f f_*) log f(v) dμ`, equals minus the dissipation
`(1/4) ∫ K (f f_* − f'f'_*)(log f f_* − log f'f'_*) dμ`. With the weak Boltzmann equation
`dH/dt = ∫ K (f'f'_* − f f_*) log f(v) dμ` this gives the H-theorem without assuming the
symmetrized balance. Version: spatially homogeneous, a general collision measure space; the
weak form of `dH/dt` (differentiation under the integral) is a hypothesis. -/

/-- Pre-collision population product `f(v) f(w)` on the collision space. -/
noncomputable def prePairProduct {V : Type*} (f : V → ℝ) (v w : Ω → V) (x : Ω) : ℝ :=
  f (v x) * f (w x)

/-- **Boltzmann symmetrization (NE-34.6).** Under the collision symmetries `σ` (partner
exchange) and `τ` (pre/post exchange), the weak collision term tested with `log f` equals minus
the symmetrized dissipation. -/
theorem collision_logMoment_eq_neg_dissipation {V : Type*} (μ : Measure Ω) (K : Ω → ℝ)
    (f : V → ℝ) (v w : Ω → V) (σ τ : Ω → Ω) (hf : ∀ u, 0 < f u)
    (hσ : MeasurePreserving σ μ μ) (hτ : MeasurePreserving τ μ μ)
    (hσσ : ∀ x, σ (σ x) = x) (hττ : ∀ x, τ (τ x) = x) (hστ : ∀ x, τ (σ x) = σ (τ x))
    (hKσ : ∀ x, K (σ x) = K x) (hKτ : ∀ x, K (τ x) = K x)
    (hvσ : ∀ x, v (σ x) = w x) (hwσ : ∀ x, w (σ x) = v x)
    (hInt : Integrable (fun x => K x * (prePairProduct f v w (τ x) - prePairProduct f v w x) *
      Real.log (f (v x))) μ) :
    ∫ x, K x * (prePairProduct f v w (τ x) - prePairProduct f v w x) * Real.log (f (v x)) ∂μ =
      -collisionEntropyDissipation μ K (prePairProduct f v w)
        (fun x => prePairProduct f v w (τ x)) := by
  set a : Ω → ℝ := prePairProduct f v w with ha_def
  have ha : ∀ x, 0 < a x := fun x => mul_pos (hf _) (hf _)
  have hlog : ∀ x, Real.log (a x) = Real.log (f (v x)) + Real.log (f (w x)) := fun x =>
    Real.log_mul (hf _).ne' (hf _).ne'
  have embOf : ∀ T : Ω → Ω, MeasurePreserving T μ μ → (∀ x, T (T x) = x) →
      MeasurableEmbedding T := fun T hT hTT =>
    MeasurableEmbedding.of_measurable_inverse hT.measurable
      (by rw [Function.RightInverse.surjective hTT |>.range_eq]; exact MeasurableSet.univ)
      hT.measurable hTT
  have hσe := embOf σ hσ hσσ
  have hτe := embOf τ hτ hττ
  set g : Ω → ℝ := fun x => K x * (a (τ x) - a x) with hg
  have haσ : ∀ x, a (σ x) = a x := fun x => by simp only [ha_def, prePairProduct, hvσ, hwσ, mul_comm]
  have hgσ : ∀ x, g (σ x) = g x := fun x => by simp only [hg, hKσ, haσ, hστ]
  have hgτ : ∀ x, g (τ x) = -g x := fun x => by simp only [hg, hKτ, hττ]; ring
  set F1 : Ω → ℝ := fun x => g x * Real.log (f (v x)) with hF1
  set F2 : Ω → ℝ := fun x => g x * Real.log (f (w x)) with hF2
  set F3 : Ω → ℝ := fun x => g x * Real.log (f (v (τ x))) with hF3
  set F4 : Ω → ℝ := fun x => g x * Real.log (f (w (τ x))) with hF4
  have i1 : Integrable F1 μ := hInt
  have e2 : F2 = F1 ∘ σ := by funext x; simp only [hF1, hF2, Function.comp, hgσ, hvσ]
  have e3 : F3 = fun x => -(F1 (τ x)) := by funext x; simp only [hF1, hF3, hgτ]; ring
  have e4 : F4 = fun x => -(F2 (τ x)) := by funext x; simp only [hF2, hF4, hgτ]; ring
  have i2 : Integrable F2 μ := by rw [e2]; exact hσ.integrable_comp_of_integrable i1
  have i3 : Integrable F3 μ := by
    rw [e3]; exact (hτ.integrable_comp_of_integrable i1).neg
  have i4 : Integrable F4 μ := by
    rw [e4]; exact (hτ.integrable_comp_of_integrable i2).neg
  have j2 : ∫ x, F2 x ∂μ = ∫ x, F1 x ∂μ := by rw [e2]; exact hσ.integral_comp hσe F1
  have j3 : ∫ x, F3 x ∂μ = -∫ x, F1 x ∂μ := by
    rw [e3, integral_neg, hτ.integral_comp hτe F1]
  have j4 : ∫ x, F4 x ∂μ = -∫ x, F2 x ∂μ := by
    rw [e4, integral_neg, hτ.integral_comp hτe F2]
  have hpt : (fun x => K x * collisionEntropyPair (a x) (a (τ x))) =
      fun x => -(F1 x + F2 x - F3 x - F4 x) := by
    funext x
    simp only [hF1, hF2, hF3, hF4, hg, collisionEntropyPair, hlog]
    ring
  have hsum : ∫ x, K x * collisionEntropyPair (a x) (a (τ x)) ∂μ =
      -(∫ x, F1 x ∂μ + ∫ x, F2 x ∂μ - ∫ x, F3 x ∂μ - ∫ x, F4 x ∂μ) := by
    rw [hpt, integral_neg,
      integral_sub (f := fun a => F1 a + F2 a - F3 a) (g := F4) (by exact (i1.add i2).sub i3) i4,
      integral_sub (f := fun a => F1 a + F2 a) (g := F3) (by exact i1.add i2) i3,
      integral_add i1 i2]
  show ∫ x, F1 x ∂μ = _
  rw [collisionEntropyDissipation, hsum, j3, j4, j2]
  ring

/-- **H-theorem from the weak Boltzmann equation (NE-34.7).** If `f t` is positive and
`dH/dt = ∫ K (f'f'_* − f f_*) log f(v) dμ` (the weak homogeneous Boltzmann equation tested with
`log f`) at interior times, with the collision symmetries of NE-34.6, then `H` is antitone. -/
theorem boltzmannH_antitone_of_weak_collision {V : Type*} (μ : Measure Ω) (K : Ω → ℝ)
    (f : ℝ → V → ℝ) (v w : Ω → V) (σ τ : Ω → Ω) (H : ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s)
    (hContinuous : ContinuousOn H s) (hK : 0 ≤ᵐ[μ] K) (hf : ∀ t u, 0 < f t u)
    (hσ : MeasurePreserving σ μ μ) (hτ : MeasurePreserving τ μ μ)
    (hσσ : ∀ x, σ (σ x) = x) (hττ : ∀ x, τ (τ x) = x) (hστ : ∀ x, τ (σ x) = σ (τ x))
    (hKσ : ∀ x, K (σ x) = K x) (hKτ : ∀ x, K (τ x) = K x)
    (hvσ : ∀ x, v (σ x) = w x) (hwσ : ∀ x, w (σ x) = v x)
    (hInt : ∀ t ∈ interior s, Integrable (fun x => K x *
      (prePairProduct (f t) v w (τ x) - prePairProduct (f t) v w x) * Real.log (f t (v x))) μ)
    (hWeak : ∀ t ∈ interior s, HasDerivAt H (∫ x, K x *
      (prePairProduct (f t) v w (τ x) - prePairProduct (f t) v w x) * Real.log (f t (v x)) ∂μ) t) :
    AntitoneOn H s := by
  refine boltzmannH_antitone_of_collision_balance μ K (fun t => prePairProduct (f t) v w)
    (fun t x => prePairProduct (f t) v w (τ x)) H s hs hContinuous hK
    (fun t _ => Filter.Eventually.of_forall fun x => mul_pos (hf t _) (hf t _))
    (fun t _ => Filter.Eventually.of_forall fun x => mul_pos (hf t _) (hf t _)) ?_
  intro t ht
  rw [← collision_logMoment_eq_neg_dissipation μ K (f t) v w σ τ (hf t) hσ hτ hσσ hττ hστ
    hKσ hKτ hvσ hwσ (hInt t ht)]
  exact hWeak t ht

end Coelestis.Nonequilibrium
