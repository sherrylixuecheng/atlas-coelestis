import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# GR-14 · Half-line parameters for timelike rays with no endpoint

A ray on an order-connected nonnegative interval containing zero, with
no future endpoint, has an increasing order isomorphism from the full
nonnegative half-line. Interpolation between cofinal times by increasing
affine maps preserves timelikeness. The order isomorphism preserves the
endpoint filter, so the reparametrized ray has no future endpoint either.
Reflection gives the past version. This allows maximal integral curves
to be used in development definitions even when their field parameter
has a finite endpoint.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. The integer-interval interpolation
uses the pattern of the vendor timelike-chain theorem. Written by GPT-6.2
Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {C : ConeStructure I M}

/-- An interval of a future-inextendible timelike ray can be reparametrized by the full
    positive half-line through an increasing order isomorphism. -/
theorem hawking_penrose_reparametrize_future_timelike_ray
    {s : Set ℝ} (hNonneg : s ⊆ Ici 0) (hZero : (0 : ℝ) ∈ s)
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ s) (hInext : IsFutureInextendibleOn γ s) :
    ∃ (e : Ici (0 : ℝ) ≃o s) (η : ℝ → M),
      η 0 = γ 0 ∧ C.IsTimelikeCurveOn η (Ici 0) ∧ IsFutureInextendibleOn η (Ici 0) ∧
        (∀ t : Ici (0 : ℝ), η t = γ (e t)) ∧ Continuous e ∧ Continuous e.symm := by
  sorry

/-- An interval of a past-inextendible timelike ray can be reparametrized by the full
    negative half-line through an increasing order isomorphism. -/
theorem hawking_penrose_reparametrize_past_timelike_ray
    {s : Set ℝ} (hNonpos : s ⊆ Iic 0) (hZero : (0 : ℝ) ∈ s)
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ s) (hInext : IsPastInextendibleOn γ s) :
    ∃ (e : Iic (0 : ℝ) ≃o s) (η : ℝ → M),
      η 0 = γ 0 ∧ C.IsTimelikeCurveOn η (Iic 0) ∧ IsPastInextendibleOn η (Iic 0) ∧
        (∀ t : Iic (0 : ℝ), η t = γ (e t)) ∧ Continuous e ∧ Continuous e.symm := by
  sorry

end Coelestis.GeneralRelativity
