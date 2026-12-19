import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# NE-34 · Boltzmann collision entropy dissipation

On a collision measure space, let `a, b` be the strictly positive pre- and post-collision
population products, and `K` a nonnegative collision weight. Given the symmetrized entropy
balance for a differentiable H functional, the collision dissipation makes H antitone on a
convex time set. Vanishing dissipation is equivalent to equality of the products almost
everywhere on the positive-weight collisions.

The proof uses strict monotonicity of the logarithm, the integral of a nonnegative function,
and the mean value theorem. The symmetrization of the kinetic collision operator and the
classification of collision invariants as Maxwellians are outside this formulation.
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

end Coelestis.Nonequilibrium
