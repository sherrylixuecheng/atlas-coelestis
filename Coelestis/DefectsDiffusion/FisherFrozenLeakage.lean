import Coelestis.DefectsDiffusion.FisherQuasisteady
import Coelestis.DefectsDiffusion.DiffusionSolutions
import Mathlib

/-!
# DD-09 · Fisher leakage from the frozen half-space profile

For observation time t > 0 and bulk diffusivity D > 0, freeze the wall
concentration at its current depth-dependent value. The complementary
Gaussian profile in the transverse similarity coordinate is normalized by
√π. Its wall gradient gives the one-face Fick flux; two equal faces enter
the stationary slab balance. DD-06 supplies the heat equation, boundary
conditions and far-field behaviour of the transverse profile. This derives
the coefficient used by DD-17.
The fully time-dependent coupled diffusion equation and an estimate of the
freezing error remain unproved.

Local proof author: GPT-6.2 Sol medium.
-/
set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open MeasureTheory Filter
open scoped Topology

/-- The complementary Gaussian profile with prescribed wall concentration C. -/
noncomputable def fisherFrozenBulk (D t C x : ℝ) : ℝ :=
  C * (1 - erf (x / (2 * Real.sqrt (D * t))))

private theorem fisherFrozenBulk_eq_diffusionCouple (D C : ℝ) :
    (fun t => fisherFrozenBulk D t C) = diffusionCoupleProfile (2 * C) 0 D := by
  funext t x
  unfold fisherFrozenBulk diffusionCoupleProfile
  ring

/-- The frozen wall profile solves the transverse heat equation with the wall and far-field data. -/
theorem fisher_frozen_bulk_solution {D t C : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => fisherFrozenBulk D s C x)
        (D * deriv (deriv (fisherFrozenBulk D t C)) x) t ∧
      fisherFrozenBulk D t C 0 = C ∧
      Tendsto (fisherFrozenBulk D t C) atTop (𝓝 0) ∧
      (0 < x → Tendsto (fun s => fisherFrozenBulk D s C x) (𝓝[>] 0) (𝓝 0)) := by
  have heq (s : ℝ) : fisherFrozenBulk D s C = diffusionCoupleProfile (2 * C) 0 D s :=
    congrFun (fisherFrozenBulk_eq_diffusionCouple D C) s
  simp_rw [heq]
  refine ⟨(diffusionCouple_diffusion_equation hD ht x).2, ?_,
    diffusionCouple_tendsto_atTop hD ht, fun hx => diffusionCouple_tendsto_initial_pos hD hx⟩
  simp [diffusionCoupleProfile, erf] <;> ring

/-- Fick's law at the wall gives the one-face outward flux. -/
theorem fisher_frozen_wall_flux {D t C : ℝ} (hD : 0 < D) (ht : 0 < t) :
    -D * deriv (fisherFrozenBulk D t C) 0 =
      D * C / (Real.sqrt Real.pi * Real.sqrt (D * t)) := by
  rw [congrFun (fisherFrozenBulk_eq_diffusionCouple D C) t,
    deriv_diffusionCoupleProfile_x hD ht, thinFilmProfile, sqrt_pi_mul]
  simp <;> ring

/-- A frozen two-face slab balance yields the depth profile and its log slope. -/
theorem fisher_frozen_slab_profile {D t δ Db C₀ : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hδ : 0 < δ) (hDb : 0 < Db) (hC₀ : 0 < C₀)
    (C dC : ℝ → ℝ) (hfirst : ∀ x, HasDerivAt C (dC x) x)
    (hbalance : ∀ x, HasDerivAt dC
      (2 * (-D * deriv (fisherFrozenBulk D t (C x)) 0) / (δ * Db)) x)
    (hsurface : C 0 = C₀) (hdecay : Tendsto C atTop (𝓝 0)) :
    let k := Real.sqrt (2 * D / (Real.sqrt Real.pi * Real.sqrt (D * t) * (δ * Db)))
    ∀ x, C x = C₀ * Real.exp (-k * x) ∧ Real.log (C x) = Real.log C₀ - k * x := by
  dsimp only
  let a := 2 * D / (Real.sqrt Real.pi * Real.sqrt (D * t) * (δ * Db))
  have hwidth : 0 < Real.sqrt (D * t) := Real.sqrt_pos.2 (mul_pos hD ht)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have ha : 0 < a := by dsimp [a]; positivity
  apply fisher_quasisteady_profile (Real.sqrt a) C₀ (Real.sqrt_pos.2 ha) hC₀
    C dC hfirst _ hsurface hdecay
  intro x
  rw [Real.sq_sqrt ha.le]
  convert hbalance x using 1
  rw [fisher_frozen_wall_flux hD ht]
  dsimp [a]
  field_simp [hpi.ne', hwidth.ne', hδ.ne', hDb.ne']
  <;> ring

end Coelestis.DefectsDiffusion
