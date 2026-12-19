import CoelestisStatements.CriticalPhenomena.GHSInteraction
import CoelestisStatements.CriticalPhenomena.GHSReplicaIdentity
import CoelestisStatements.CriticalPhenomena.GHSResponseCurve

/-!
# CP-20 · Griffiths–Hurst–Sherman inequality on arbitrary finite graphs

The log weight is ∑ᵢⱼ Jᵢⱼ σᵢ σⱼ + ∑ᵢ (hᵢ+t dᵢ) σᵢ. All coefficients
are nonnegative. No translation invariance, positive lower bound on the
fields, or restriction on repeated sites is required. Transform the
three signed observables into mixed moments of the interacting replica
measure. Their sign controls the curvature of the magnetization.
On a finite ferromagnetic graph the third truncated correlation of any three
spins is nonpositive. Along a nonnegative field direction each site
magnetization, and every nonnegative weighted sum of them, is concave.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonnegative linear combination of one-site coordinates. -/
theorem ghs_probe (p : GHSCell → ℝ) (hp : ghsLocalPower p)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ghsPreserves (fun q => ∑ i, a i * p (q i)) :=
  by sorry

/-- All third mixed cumulants in nonnegative spin directions have the GHS sign. -/
theorem ghs_finite_third (J : V → V → ℝ) (h d x y z : V → ℝ) (t : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) (ht : 0 ≤ t) :
    ghsThird (ghsLogWeight J h) (ghsField d) t (ghsField x) (ghsField y) (ghsField z) ≤ 0 := by
  sorry

/-- In particular, no condition on which of the three sites coincide is needed. -/
theorem ghs_three_sites (J : V → V → ℝ) (h : V → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (i j k : V) :
    ghsThird (ghsLogWeight J h) (ghsField (fun _ => 0)) 0
      (fun s => ghsSpin (s i)) (fun s => ghsSpin (s j)) (fun s => ghsSpin (s k)) ≤ 0 := by
  sorry

/-- Magnetization in any nonnegative probe is concave along every nonnegative field ray. -/
theorem ghs_magnetization_concave (J : V → V → ℝ) (h d x : V → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i)
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) :
    ConcaveOn ℝ (Set.Ici 0) (fun t => ghsMean (ghsLogWeight J h) (ghsField d) t (ghsField x)) :=
  by sorry

end Coelestis.CriticalPhenomena
