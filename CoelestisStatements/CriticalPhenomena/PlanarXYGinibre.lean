import Mathlib

/-!
# CP-22 · Ginibre's duplicate-spin inequality for plane rotators

On a compact abelian spin group with surjective doubling (in particular a
finite product of circles), use continuous cosine and sine coordinates of
characters. The sum and difference formulas are the only character identities
needed. The map (u,v) ↦ (u+v,u−v) preserves product Haar probability,
even though it need not be injective. The two-spin covariance numerator
becomes an integral of a rank-one kernel against an exponential kernel.
Euler approximation and dominated convergence give its positivity.
This is a finite-volume inequality, not the power-law lower bound.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Coelestis.CriticalPhenomena.Ginibre

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

private def pos (p : G × G → ℝ) : Prop :=
  ∀ g : G → ℝ, Continuous g → 0 ≤ ∫ z, p z * (g z.1 * g z.2) ∂μ.prod μ

/-- Positive exponential kernel tested on a continuous real function. -/
theorem xy_exp_kernel {ι : Type*} [Fintype ι] (c : ι → G → ℝ)
    (hc : ∀ i, Continuous (c i)) (J : ι → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (g : G → ℝ) (hg : Continuous g) :
    0 ≤ ∫ z : G × G, Real.exp (∑ i, J i * (c i z.1 * c i z.2)) *
      (g z.1 * g z.2) ∂μ.prod μ := by
  sorry

/-- The sum/difference map preserves product Haar probability. -/
theorem xy_sum_diff [μ.IsAddHaarMeasure] (half : ∀ x : G, ∃ u, u + u = x)
    (F : G × G → ℝ) (hF : Continuous F) :
    (∫ z : G × G, F (z.1 + z.2, z.1 - z.2) ∂μ.prod μ) =
      ∫ z, F z ∂μ.prod μ := by
  sorry

/-- Nonnegative two-replica covariance numerator for any two cosine
observables. J may vanish on either of the tested bonds. -/
theorem xy_duplicate_covariance [μ.IsAddHaarMeasure]
    (half : ∀ x : G, ∃ u, u + u = x) {ι : Type*} [Fintype ι]
    (c s : ι → G → ℝ) (hc : ∀ i, Continuous (c i)) (hs : ∀ i, Continuous (s i))
    (hplus : ∀ i u v, c i (u+v) = c i u * c i v - s i u * s i v)
    (hminus : ∀ i u v, c i (u-v) = c i u * c i v + s i u * s i v)
    (J : ι → ℝ) (hJ : ∀ i, 0 ≤ J i) (a b : ι) :
    0 ≤ ∫ z : G × G, (c a z.1 - c a z.2) * (c b z.1 - c b z.2) *
      Real.exp (∑ i, J i * (c i z.1 + c i z.2)) ∂μ.prod μ := by
  sorry


/-- The Borel measurable space used for the angular coordinates. -/
@[instance_reducible]
noncomputable def angleMeasurableSpace : MeasurableSpace Real.Angle := borel Real.Angle

attribute [local instance] angleMeasurableSpace
local instance instBorelSpaceAngleGinibre : BorelSpace Real.Angle := ⟨rfl⟩

/-- Specialization to angular differences on any finite graph. -/
theorem xy_torus_covariance {n : ℕ}
    (ν : Measure (Fin n → Real.Angle)) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    (J : Fin n × Fin n → ℝ) (hJ : ∀ i, 0 ≤ J i) (a b : Fin n × Fin n) :
    let c := fun (i : Fin n × Fin n) (x : Fin n → Real.Angle) =>
      Real.Angle.cos (x i.1 - x i.2)
    0 ≤ ∫ z : (Fin n → Real.Angle) × (Fin n → Real.Angle),
      (c a z.1 - c a z.2) * (c b z.1 - c b z.2) *
      Real.exp (∑ i, J i * (c i z.1 + c i z.2)) ∂ν.prod ν := by
  sorry

end Coelestis.CriticalPhenomena.Ginibre
