import Coelestis.QuantumFieldTheory.FiniteElitzur
import AreaLaw.WilsonLoop

/-!
# QF-29 · An open-line selection rule for finite lattice gauge states

Take an oriented, joined lattice path with distinct endpoints. Apply a
single gauge rotation at its initial site. The imported path covariance
theorem leaves just left multiplication on the path holonomy. If a real
probe of holonomy acquires a factor different from one, reindexing the
finite gauge configuration sum forces its expectation to vanish. The same
argument allows multiplication by any spectator invariant under that
rotation. A nonzero partition function gives the normalized expectation.

The configuration weight and its endpoint invariance are supplied.
The result concerns finite gauge groups, before a thermodynamic or
continuum limit. Path covariance is reused from QF-41.4.
Historical source: Elitzur (1975), DOI 10.1103/PhysRevD.12.3978.
Catalogue id: QF-29. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The gauge transformation supported at the initial site of the line. -/
def elitzurEndpointRotation {G : Type*} {d N : ℕ} [Group G]
    (x : FinLatticeSites d N) (a : G) : GaugeTransform G d N :=
  fun v => if v = x then a else 1

private def connectionGaugeEquiv {G : Type*} {d N : ℕ} [Group G]
    (g : GaugeTransform G d N) : GaugeConnection G d N ≃ GaugeConnection G d N where
  toFun := gaugeTransformConnection g
  invFun := gaugeTransformConnection (fun v => (g v)⁻¹)
  left_inv := fun U => by
    funext l
    simp only [gaugeTransformConnection, inv_inv]
    group
  right_inv := fun U => by
    funext l
    simp only [gaugeTransformConnection, inv_inv]
    group

/-- An open holonomy probe with a nontrivial real multiplier at its
initial endpoint has zero expectation, including with an invariant insertion. -/
theorem finite_elitzur_open_path_selection {G : Type*} {d N : ℕ} [Group G]
    [Fintype (GaugeConnection G d N)] (x y : FinLatticeSites d N) (p : List (PathStep d N))
    (hPath : PathChain x p y) (hOpen : x ≠ y) (a : G) (c : ℝ) (hc : c ≠ 1)
    (weight spectator : GaugeConnection G d N → ℝ) (probe : G → ℝ)
    (hWeight : ∀ U, weight (gaugeTransformConnection (elitzurEndpointRotation x a) U) = weight U)
    (hSpectator : ∀ U, spectator (gaugeTransformConnection (elitzurEndpointRotation x a) U) =
      spectator U)
    (hProbe : ∀ g, probe (a * g) = c * probe g) :
    finiteGaugeExpectation weight (fun U => spectator U * probe (pathHol U p)) = 0 := by
  let rot := elitzurEndpointRotation x a
  let obs (U : GaugeConnection G d N) := spectator U * probe (pathHol U p)
  let num := ∑ U, weight U * obs U
  have hTwist (U : GaugeConnection G d N) :
      pathHol (gaugeTransformConnection rot U) p = a * pathHol U p := by
    rw [pathHol_gauge_covariant rot U p x y hPath]
    simp [rot, elitzurEndpointRotation, hOpen.symm]
  have hObs (U : GaugeConnection G d N) :
      obs (gaugeTransformConnection rot U) = c * obs U := by
    dsimp only [obs]
    rw [hSpectator U, hTwist U, hProbe]
    ring
  have hReindex : (∑ U, weight U * obs (gaugeTransformConnection rot U)) = num := by
    apply Fintype.sum_equiv (connectionGaugeEquiv rot)
    intro U
    change weight U * obs (gaugeTransformConnection rot U) =
      weight (gaugeTransformConnection rot U) * obs (gaugeTransformConnection rot U)
    rw [hWeight U]
  have hScaled : c * num = num := by
    calc
      c * num = ∑ U, weight U * obs (gaugeTransformConnection rot U) := by
        rw [show c * num = c * ∑ U, weight U * obs U by rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        rw [hObs U]
        ring
      _ = num := hReindex
  have hProduct : (c - 1) * num = 0 := by linear_combination hScaled
  have hZero : num = 0 := (mul_eq_zero.mp hProduct).resolve_left (sub_ne_zero.mpr hc)
  change num / (∑ U, weight U) = 0
  rw [hZero, zero_div]

end Coelestis.QuantumFieldTheory
