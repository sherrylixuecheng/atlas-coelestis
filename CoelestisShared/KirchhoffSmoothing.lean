import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PhyslibAlpha.ClassicalFieldTheory.WaveEquation.Kirchhoff.Setting

/-!
# EL-16 · Smoothing for the three-dimensional Kirchhoff formula

Convolving continuous, compactly supported data on `Space 3` with a normalized smooth bump
gives Schwartz data. For continuous data, the convolution converges pointwise as the bump
shrinks. Fubini applies to the bump integral and the spherical integral since their joint
integrand is continuous and vanishes off a compact set.
-/

set_option autoImplicit false

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set Sphere3 WaveEquation.Kirchhoff
open scoped Convolution Topology

namespace Coelestis

/-- Smooth compactly supported data with a normalized bump, yielding Schwartz data. -/
def kirchhoffSmooth (b : ContDiffBump (0 : Space 3)) (f : Space 3 → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f) : SchwartzMap (Space 3) ℂ := by
  let μ : Measure (Space 3) := volume
  have hb : HasCompactSupport (b.normed μ) := b.hasCompactSupport_normed
  exact (hb.convolution (L := lsmul ℝ ℝ) (μ := μ) hc).toSchwartzMap
    (hb.contDiff_convolution_left (lsmul ℝ ℝ) b.contDiff_normed hf.locallyIntegrable)

@[simp]
theorem kirchhoffSmooth_apply (b : ContDiffBump (0 : Space 3)) (f : Space 3 → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : Space 3) :
    kirchhoffSmooth b f hf hc x = ∫ y, b.normed volume y • f (x - y) ∂volume := rfl

/-- Normalized bumps of shrinking outer radius approximate continuous data pointwise. -/
theorem kirchhoff_mollifier_tendsto {ι : Type*} {l : Filter ι}
    {b : ι → ContDiffBump (0 : Space 3)}
    (hb : Tendsto (fun i => (b i).rOut) l (𝓝 0)) {f : Space 3 → ℂ}
    (hf : Continuous f) (x : Space 3) :
    Tendsto (fun i => ∫ y, (b i).normed volume y • f (x - y) ∂volume) l (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hb hf x

/-- Bump convolution commutes with the spherical integral of continuous data. -/
theorem kirchhoff_mollifier_sphericalIntegral (b : ContDiffBump (0 : Space 3))
    {f : Space 3 → ℂ} (hf : Continuous f) (r : ℝ) (x : Space 3) :
    sphericalIntegral r (fun z => ∫ y, b.normed volume y • f (z - y) ∂volume) x =
      ∫ y, b.normed volume y • sphericalIntegral r f (x - y) ∂volume := by
  let g : Sph → Space 3 → ℂ := fun n y => b.normed volume y • f (x + r • n.1 - y)
  have hb : Continuous (b.normed (volume : Measure (Space 3))) := b.continuous_normed
  have hgc : Continuous (uncurry g) := by
    change Continuous (fun p : Sph × Space 3 =>
      b.normed volume p.2 • f (x + r • p.1.1 - p.2))
    fun_prop
  have hcompact : IsCompact (Set.univ ×ˢ tsupport (b.normed (volume : Measure (Space 3))) :
        Set (Sph × Space 3)) := isCompact_univ.prod b.hasCompactSupport_normed
  have hgs : HasCompactSupport (uncurry g) := by
    refine HasCompactSupport.intro hcompact (fun p hp => ?_)
    have hbp : b.normed volume p.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      hp ⟨mem_univ p.1, h⟩)
    change b.normed volume p.2 • f (x + r • p.1.1 - p.2) = 0
    rw [hbp, zero_smul]
  have hgi : Integrable (uncurry g) (sphereMeasure.prod volume) :=
    hgc.integrable_of_hasCompactSupport hgs
  unfold sphericalIntegral
  calc
    (∫ n, ∫ y, g n y ∂volume ∂sphereMeasure) =
        ∫ y, ∫ n, g n y ∂sphereMeasure ∂volume := integral_integral_swap hgi
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      have heq : x + r • n.1 - y = x - y + r • n.1 := by abel
      simp only [g, heq])

end Coelestis
