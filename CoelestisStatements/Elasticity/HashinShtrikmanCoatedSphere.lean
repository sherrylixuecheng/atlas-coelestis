import CoelestisStatements.Elasticity.HashinShtrikman
import CoelestisStatements.Elasticity.EshelbySphericalDilatation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# EA-16 · The hydrostatic response of a coated sphere

A core of radius `a` is surrounded by a concentric isotropic coat out to radius `b`.
The interface has continuous radial displacement and traction. A prescribed uniform
outer dilation gives a radial traction whose coefficient is the native Hashin–Shtrikman
bulk formula with the coat as the reference phase. The radial displacement is regular
at the centre. Uniqueness is within radial fields. This is the response of a single
coated sphere under prescribed dilation.
-/

namespace Coelestis.Elasticity

open Set Filter
open scoped Topology ContDiff

/-- Source-free three-dimensional radial stress divergence, using the native
zero-eigenstrain radial and tangential constitutive stresses. -/
noncomputable def coatedSphereRadialResidual (K G : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (eshelbyRadialStress K G 0 u) r +
    2 / r * (eshelbyRadialStress K G 0 u r - eshelbyTangentialStress K G 0 u r)

/-- The core volume fraction. -/
noncomputable def coatedSphereCoreFraction (a b : ℝ) : ℝ := a ^ 3 / b ^ 3

/-- The positive denominator in the transmission solution for positive moduli
and a core strictly inside the outer sphere. -/
noncomputable def coatedSphereDenominator (a b Kc Ks Gs : ℝ) : ℝ :=
  3 * Kc + 4 * Gs - 3 * coatedSphereCoreFraction a b * (Kc - Ks)

/-- The regular radial core displacement. -/
noncomputable def coatedSphereCore (a b Kc Ks Gs e : ℝ) (r : ℝ) : ℝ :=
  (e * (3 * Ks + 4 * Gs) / coatedSphereDenominator a b Kc Ks Gs) * r

/-- The radial displacement in the concentric coat. -/
noncomputable def coatedSphereCoat (a b Kc Ks Gs e : ℝ) (r : ℝ) : ℝ :=
  (e * (3 * Kc + 4 * Gs) / coatedSphereDenominator a b Kc Ks Gs) * r +
    (-3 * e * (Kc - Ks) * a ^ 3 / coatedSphereDenominator a b Kc Ks Gs) / r ^ 2

/-- A regular radial solution with source-free equilibrium on each open phase,
perfect bonding at the interface, and prescribed displacement at the outer radius. -/
def IsCoatedSphereRadialSolution (a b Kc Gc Ks Gs e : ℝ) (uc us : ℝ → ℝ) : Prop :=
  ContinuousAt uc 0 ∧ ContDiffOn ℝ 2 uc (Ioi 0) ∧ ContDiffOn ℝ 2 us (Ioi 0) ∧
    (∀ r ∈ Ioo 0 a, coatedSphereRadialResidual Kc Gc uc r = 0) ∧
    (∀ r ∈ Ioo a b, coatedSphereRadialResidual Ks Gs us r = 0) ∧
    uc a = us a ∧ eshelbyRadialStress Kc Gc 0 uc a = eshelbyRadialStress Ks Gs 0 us a ∧
    us b = e * b

/-- The coated sphere satisfies actual radial equilibrium and transmission and
its outer stress is the bulk formula with the shell as reference phase. -/
theorem coated_sphere_hydrostatic_response (a b Kc Gc Ks Gs e : ℝ)
    (ha : 0 < a) (hab : a < b) (hKc : 0 < Kc) (hGc : 0 < Gc) (hKs : 0 < Ks) (hGs : 0 < Gs) :
    let f := coatedSphereCoreFraction a b
    let uc := coatedSphereCore a b Kc Ks Gs e
    let us := coatedSphereCoat a b Kc Ks Gs e
    IsCoatedSphereRadialSolution a b Kc Gc Ks Gs e uc us ∧
      eshelbyRadialStress Ks Gs 0 us b = 3 * e * hsBulkLower (1 - f) f Ks Kc Gs := by
  sorry

/-- Every regular radial solution agrees with the explicit core and coat on
their physical intervals. -/
theorem coated_sphere_radial_uniqueness (a b Kc Gc Ks Gs e : ℝ)
    (ha : 0 < a) (hab : a < b) (hKc : 0 < Kc) (hGc : 0 < Gc) (hKs : 0 < Ks) (hGs : 0 < Gs)
    (uc us : ℝ → ℝ) (hSolution : IsCoatedSphereRadialSolution a b Kc Gc Ks Gs e uc us) :
    EqOn uc (coatedSphereCore a b Kc Ks Gs e) (Icc 0 a) ∧
      EqOn us (coatedSphereCoat a b Kc Ks Gs e) (Icc a b) := by
  sorry

/-- For well-ordered isotropic phases, putting phase 1 in the coat realizes
the lower bulk formula; putting phase 2 in the coat realizes the upper one. -/
theorem coated_sphere_hashin_shtrikman_branches (a b K₁ G₁ K₂ G₂ e : ℝ)
    (ha : 0 < a) (hab : a < b) (hK₁ : 0 < K₁) (hG₁ : 0 < G₁)
    (hK₂ : 0 < K₂) (hG₂ : 0 < G₂) (hK : K₁ ≤ K₂) (hG : G₁ ≤ G₂) :
    let f := coatedSphereCoreFraction a b
    eshelbyRadialStress K₁ G₁ 0 (coatedSphereCoat a b K₂ K₁ G₁ e) b =
      3 * e * hsBulkLower (1 - f) f K₁ K₂ G₁ ∧
    eshelbyRadialStress K₂ G₂ 0 (coatedSphereCoat a b K₁ K₂ G₂ e) b =
      3 * e * hsBulkUpper f (1 - f) K₁ K₂ G₂ := by
  sorry

end Coelestis.Elasticity
