import LeanSolid.Elastostatics.Corollaries

/-!
# Minimum total potential energy and the Clapeyron identity (EA-18 extension)

Abstract linear elastostatics on a homogeneous admissible displacement space `V` (a real
normed space; boundary conditions are built into the choice of `V`). The stored-energy form
is a continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`, the load a continuous linear functional
`f : V →L[ℝ] ℝ`, and the total potential energy is

  `Π(v) = a(v, v)/2 − f(v)`.

A displacement `u` is a weak solution (equilibrium in the principle of virtual work) when
`a(u, v) = f(v)` for every `v ∈ V`. The definitions `potentialEnergy` and `IsWeakSolution`
are reused verbatim from the vendored LeanSolid library (`LeanSolid.Elastostatics`), which
is the weak form underlying EA-18.3 (`existsUnique_clamped`), so this file adds no new type
hierarchy. LeanSolid works with continuous bilinear forms on a normed space rather than an
algebraic bilinear form on a bare module; the algebra below uses no continuity.

**Results.** If `a` is symmetric (hypothesis `hSymm`) and `u` is a weak solution:
* exact energy gap `Π(v) − Π(u) = a(v − u, v − u)/2` for every `v`
  (`potentialEnergy_sub_eq`), so with `a` positive semidefinite `u` minimizes `Π`
  (LeanSolid `potentialEnergy_min`), and `Π(v) = Π(u)` iff `a(v − u, v − u) = 0`
  (`potentialEnergy_eq_iff`);
* if `a` is positive definite (`hPosDef`), `u` is the strict and unique minimizer
  (`potentialEnergy_lt`, `eq_of_minimizer`);
* if `a` is coercive, `a(w, w) ≥ c ‖w‖²`, then `Π(v) − Π(u) ≥ (c/2) ‖v − u‖²`
  (`potentialEnergy_sub_ge_of_coercive`).
For any weak solution (no symmetry needed), the Clapeyron identity `f(u) = a(u, u)`
(`clapeyron_load_eq`; LeanSolid states it as `f u = 2 * (a u u / 2)`): the work of the loads at
equilibrium is twice the stored energy, and `Π(u) = −f(u)/2` (`potentialEnergy_weakSolution`).

Assumptions (explicit hypotheses): symmetry of `a` (major symmetry of the elasticity tensor),
positive semidefiniteness, definiteness or coercivity (positive-definite or stable material
with enough boundary constraint, cf. Korn's inequality, EA-17), dead loads (`f` independent of
`u`), small strains (quadratic energy).

Proof sketch: expand `a(v − u, v − u)` by bilinearity (LeanSolid `potentialEnergy_add` with
`w = v − u`), and use `a(u, v − u) = a(v − u, u) = f(v − u)`.

Not covered: existence of the weak solution (Lax–Milgram, EA-18.3), the identification of the
abstract form with the Lamé energy `∫ λ (div u)² + 2 μ ε : ε` on a Sobolev space, the
complementary energy (Castigliano / minimum complementary energy), non-homogeneous Dirichlet
data, follower loads, finite elasticity and non-convex energies.

Catalogue id: EA-59 (extension of EA-18; reuses LeanSolid Elastostatics/Corollaries, catalogued as EA-60). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.Elasticity

set_option autoImplicit false

open LeanSolid.Elastostatics

/-- Exact energy gap: for a symmetric form and a weak solution `u`,
`Π(v) − Π(u) = a(v − u, v − u)/2`. -/
theorem potentialEnergy_sub_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u : V}
    (hSymm : ∀ x y, a x y = a y x) (hu : IsWeakSolution a f u) (v : V) :
    potentialEnergy a f v - potentialEnergy a f u = a (v - u) (v - u) / 2 := by
  have h := potentialEnergy_add hSymm hu (v - u)
  rw [add_comm u, sub_add_cancel] at h
  linarith

/-- Equality case: `Π(v) = Π(u)` exactly when `a(v − u, v − u) = 0`. -/
theorem potentialEnergy_eq_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u : V}
    (hSymm : ∀ x y, a x y = a y x) (hu : IsWeakSolution a f u) (v : V) :
    potentialEnergy a f v = potentialEnergy a f u ↔ a (v - u) (v - u) = 0 := by
  have h := potentialEnergy_sub_eq hSymm hu v
  constructor
  · intro hEq
    linarith
  · intro hZero
    linarith

/-- Strict minimality: for a symmetric positive-definite form, every admissible `v ≠ u` has
strictly larger total potential energy than the weak solution `u`. -/
theorem potentialEnergy_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u : V}
    (hSymm : ∀ x y, a x y = a y x) (hPosDef : ∀ w, w ≠ 0 → 0 < a w w)
    (hu : IsWeakSolution a f u) {v : V} (hv : v ≠ u) :
    potentialEnergy a f u < potentialEnergy a f v := by
  have h := potentialEnergy_sub_eq hSymm hu v
  have hpos := hPosDef (v - u) (sub_ne_zero.mpr hv)
  linarith

/-- Uniqueness of the minimizer: for a symmetric positive-definite form, any global
minimizer of `Π` is the weak solution `u`. -/
theorem eq_of_minimizer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u w : V}
    (hSymm : ∀ x y, a x y = a y x) (hPosDef : ∀ x, x ≠ 0 → 0 < a x x)
    (hu : IsWeakSolution a f u) (hMin : ∀ v, potentialEnergy a f w ≤ potentialEnergy a f v) :
    w = u := by
  by_contra hne
  have hlt := potentialEnergy_lt hSymm hPosDef hu hne
  have hle := hMin u
  linarith

/-- Quantitative minimality under coercivity `a(w, w) ≥ c ‖w‖²`:
`Π(v) − Π(u) ≥ (c/2) ‖v − u‖²`. -/
theorem potentialEnergy_sub_ge_of_coercive {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u : V} {c : ℝ}
    (hSymm : ∀ x y, a x y = a y x) (hCoercive : ∀ w, c * ‖w‖ ^ 2 ≤ a w w)
    (hu : IsWeakSolution a f u) (v : V) :
    c / 2 * ‖v - u‖ ^ 2 ≤ potentialEnergy a f v - potentialEnergy a f u := by
  rw [potentialEnergy_sub_eq hSymm hu v]
  have h := hCoercive (v - u)
  linarith

/-- Clapeyron identity: at a weak solution the work of the loads equals `a(u, u)`, twice the
stored elastic energy. -/
theorem clapeyron_load_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u : V} (hu : IsWeakSolution a f u) :
    f u = a u u :=
  (hu u).symm

/-- Equilibrium value of the total potential energy: `Π(u) = −f(u)/2`. -/
theorem potentialEnergy_weakSolution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {u : V} (hu : IsWeakSolution a f u) :
    potentialEnergy a f u = -(f u / 2) := by
  unfold potentialEnergy
  rw [hu u]
  ring

end Coelestis.Elasticity
