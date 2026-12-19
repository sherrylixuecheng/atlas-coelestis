import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Path
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# GR-45 · A compact separating time level in the Hawking–Penrose argument

A continuous time coordinate has a compact zero level. A continuous axis parametrized by that
coordinate provides chronologically ordered endpoint sequences. The coordinate separates
the endpoints from each other and proves that both sequences escape every compact set.
By the intermediate value theorem every connecting path meets the zero level.

This supplies the compact causal bottleneck in a special case of the argument described
in Minguzzi, *Lorentzian causality theory* (doi:10.1007/s41114-019-0019-x),
Theorems 2.68 and 6.40. The incompleteness
corollary takes the extraction of an inextendible maximizing causal geodesic, the occurrence
of conjugate points on complete geodesics, and their obstruction to maximization as explicit
geometric inputs. The general implication from a trapped set to a compact causal bottleneck,
and the derivation of the conjugate-point input from convergence and genericity, lie outside
this module.
-/

namespace Coelestis.GeneralRelativity

open Set Filter

/-- Ordered endpoints escaping every compact set, with a compact set crossed by every
connecting path. The path condition in particular forces a crossing on causal paths. -/
def CompactTimeBottleneck {M : Type*} [TopologicalSpace M] (chronological : M → M → Prop)
    (K : Set M) : Prop :=
  IsCompact K ∧
    ∃ p q : ℕ → M, (∀ n, chronological (p n) (q n)) ∧
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
      (∀ n, Nonempty (Path (p n) (q n))) ∧
      ∀ (n : ℕ) (path : Path (p n) (q n)), ∃ s, path s ∈ K

/-- A compact time level on a normalized timelike axis provides a compact bottleneck. -/
theorem hawking_penrose_compact_time_bottleneck {M : Type*} [TopologicalSpace M]
    {chronological : M → M → Prop} {time : M → ℝ} (hTime : Continuous time)
    (axis : ℝ → M) (hAxis : Continuous axis) (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0})) :
    CompactTimeBottleneck chronological (time ⁻¹' {0}) := by
  sorry

/-- A maximizing inextendible causal geodesic from the bottleneck is incomplete if
complete geodesics develop conjugate points and conjugate points obstruct maximization.
The type G indexes inextendible causal geodesics in the geometric interface. -/
theorem hawking_penrose_incomplete_of_compact_time_level {M G : Type*} [TopologicalSpace M]
    {chronological : M → M → Prop} {time : M → ℝ} (hTime : Continuous time)
    (axis : ℝ → M) (hAxis : Continuous axis) (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete conjugate maximizing : G → Prop)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hFocus : ∀ g, complete g → conjugate g)
    (hObstruction : ∀ g, conjugate g → ¬ maximizing g) :
    ∃ g, maximizing g ∧ ¬ complete g := by
  sorry

end Coelestis.GeneralRelativity
