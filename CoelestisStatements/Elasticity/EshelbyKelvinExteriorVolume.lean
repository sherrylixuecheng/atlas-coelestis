import CoelestisStatements.Elasticity.EshelbyKelvinVolumeKernel
import CoelestisStatements.Elasticity.EshelbyCenteredBallDerivativeExchange
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # EA-14 · Smooth exterior Kelvin volume displacement -/

set_option autoImplicit false

open LiebThirring Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- Cartesian partial differentiation preserves smoothness on an open set. -/
theorem eshelby_kelvin_partial_contDiffOn {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (kelvinPartial f i) U := by
  sorry

/-- The actual isotropic Kelvin point-force displacement is smooth off its pole. -/
theorem eshelby_kelvin_kernel_smooth (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => kelvinDisplacement μ ν F x i) ({0}ᶜ : Set (Fin 3 → ℝ)) := by
  sorry

/-- Integrating a smooth off-pole kernel over a compact source preserves smoothness off that source. -/
theorem eshelby_compact_volume_smooth_off_source (K : Set Position) (hK : IsCompact K)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (Fin 3 → ℝ))) :
    ContDiffOn ℝ ∞ (eshelbyScalarVolumeIntegral K f) {x | (toLp 2 x : Position) ∉ K} := by
  sorry

/-- Outside a compact source, a Kelvin coordinate derivative passes through its volume integral. -/
theorem eshelby_compact_volume_partial_off_source (K : Set Position) (hK : IsCompact K)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (Fin 3 → ℝ)))
    (x : Fin 3 → ℝ) (hx : (toLp 2 x : Position) ∉ K) (i : Fin 3) :
    kelvinPartial (eshelbyScalarVolumeIntegral K f) i x =
      eshelbyScalarVolumeIntegral K (kelvinPartial f i) x := by
  sorry

/-- The true Kelvin dipole volume displacement is smooth on the ellipsoid's open exterior. -/
theorem eshelby_ellipsoid_kelvin_volume_smooth_exterior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (E : Fin 3 → Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fun x : Fin 3 → ℝ => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x))
      {x | 1 < eshelbyConfocalLevel a x 0} := by
  sorry

end Coelestis.Elasticity
