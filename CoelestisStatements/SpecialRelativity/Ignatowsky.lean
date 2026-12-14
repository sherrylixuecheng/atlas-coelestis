import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import CoelestisStatements.SpecialRelativity.VelocityAddition

/-!
# SR-09 · Lorentz transformations from the relativity principle without the light postulate (statement)

**Theory.** Von Ignatowsky (1910) observed that the form of the Lorentz transformation follows from
the principle of relativity and the symmetry of space alone, without postulating that the speed of
light is the same in every frame: the only freedom left is one universal constant `K`. With
`K = 0` one gets the Galilean transformation, with `K = 1/c² > 0` the Lorentz boost of speed limit
`c`. The version stated here follows Lévy-Leblond's group-theoretic derivation (Am. J. Phys. 44,
271 (1976)).

**Setting.** One space dimension, coordinates `(t, x)` (time first, entries `0` and `1`). A
change of inertial frame moving with velocity `v` is a linear map, a real `2 × 2` matrix `Λ v`
sending `(t, x)` to `(t', x')`. The admissible velocities form a set `D ⊆ ℝ`, for example all of
`ℝ` or an interval `(-c, c)`. The hypotheses (`IgnatowskyFamily D Λ`) are:
* `0 ∈ D` and `D = -D`;
* *the primed origin moves with velocity `v`*: every event `x = v t` is sent to `x' = 0`;
* `Λ 0 = 1`;
* *group property (relativity principle)*: the composite of two such frame changes is again one,
  `Λ u Λ v = Λ w` for some `w ∈ D`;
* *reciprocity*: `Λ v Λ (-v) = 1`, i.e. `Λ (-v)` is the inverse of `Λ v` (for square matrices a
  one-sided inverse is two-sided);
* *isotropy*: conjugating by the parity `P = diag(1, -1)` (`x ↦ -x`) reverses the velocity,
  `P Λ v P = Λ (-v)`;
* *orthochronous*: `t'` increases with `t` at the origin, `0 < (Λ v)₀₀`. This fixes the sign of
  `γ`. It is an explicit extra hypothesis: without it (and without continuity in `v`) one can
  multiply `Λ v` by `ε(v) = ±1` for any homomorphism `ε` from the velocity group to `{±1}`, which
  keeps all the other hypotheses.

**Result.** There is a single real constant `K` such that for every `v ∈ D`, `1 - K v² > 0` and
`Λ v = γ(v) [[1, -K v], [-v, 1]]` with `γ(v) = 1/√(1 - K v²)`, i.e. `x' = γ (x - v t)` and
`t' = γ (t - K v x)` (SR-09.1). `K` is unique when `D` contains a nonzero velocity (SR-09.2).
Composition of velocities is `w = (u + v)/(1 + K u v)` with `1 + K u v > 0` (SR-09.3). For
`K = 0` the matrices are Galilean, `x' = x - v t`, `t' = t` (SR-09.4); for `K = 1/c²`, in the
coordinates `(c t, x)` they are exactly the SR-02 boost `boostMatrix (v/c)` with Physlib's Lorentz
factor (SR-09.5), and the composition law is SR-02's `velAdd` (SR-09.6). Conversely, for every
`K ≥ 0` these matrices on `D = {v | K v² < 1}` satisfy all the hypotheses (SR-09.7), so the
classification is sharp for `K ≥ 0`.

**Not covered.** This classification theorem does not give an explicit sign characterization of
`K`; the converse construction is supplied only for `K ≥ 0`, and `K` is not identifiable if
`D = {0}`. The cited Lévy-Leblond derivation adds a causality condition, which is not formalized
here. Linearity (homogeneity of space and time) is assumed, not derived; continuity in `v` is not
used, orthochronicity replaces it. Only one space dimension (no transverse coordinates, no
rotations); no identification of `K` with the speed of light (that is physics input).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/Ignatowsky.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-09
(propositions SR-09.1 … SR-09.7).
-/

namespace Coelestis.SpecialRelativity

open Matrix

/-- The candidate frame change in coordinates `(t, x)` with constant `K`, factor `γ` and velocity
`v`: `γ [[1, -K v], [-v, 1]]`, i.e. `t' = γ (t - K v x)`, `x' = γ (x - v t)`. -/
def ignatowskyMatrix (K γ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ, -(γ * K * v); -(γ * v), γ]

/-- The parity (space reflection) `x ↦ -x` in coordinates `(t, x)`. -/
def parity : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The hypotheses of Ignatowsky's theorem on a family `Λ v`, `v ∈ D`, of linear frame changes of
`(t, x)`; see the module docstring. -/
structure IgnatowskyFamily (D : Set ℝ) (Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  /-- Velocity zero is admissible. -/
  zero_mem : (0 : ℝ) ∈ D
  /-- The reversed velocity is admissible. -/
  neg_mem : ∀ v ∈ D, -v ∈ D
  /-- The primed origin moves with velocity `v`: events `x = v t` have `x' = 0`. -/
  origin : ∀ v ∈ D, ∀ t : ℝ, (Λ v *ᵥ ![t, v * t]) 1 = 0
  /-- Zero velocity is the identity. -/
  map_zero : Λ 0 = 1
  /-- Group property: composites of frame changes are frame changes. -/
  closed : ∀ u ∈ D, ∀ v ∈ D, ∃ w ∈ D, Λ u * Λ v = Λ w
  /-- Reciprocity: `Λ (-v)` is the inverse of `Λ v`. -/
  reciprocity : ∀ v ∈ D, Λ v * Λ (-v) = 1
  /-- Isotropy: the parity reverses the velocity. -/
  isotropy : ∀ v ∈ D, parity * Λ v * parity = Λ (-v)
  /-- Orthochronous: `t'` increases with `t` at the origin. -/
  orthochronous : ∀ v ∈ D, 0 < Λ v 0 0

/-- **SR-09.1 · Ignatowsky's theorem.** Under the relativity principle (group property),
reciprocity, isotropy and orthochronicity, there is one constant `K` with
`Λ v = γ(v) [[1, -K v], [-v, 1]]`, `γ(v) = 1/√(1 - K v²)` and `1 - K v² > 0`, for every `v ∈ D`. -/
theorem ignatowsky_theorem {D : Set ℝ} {Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hFam : IgnatowskyFamily D Λ) :
    ∃ K : ℝ, ∀ v ∈ D, 0 < 1 - K * v ^ 2 ∧
      Λ v = ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v := by
  sorry

/-- **SR-09.2 · The constant `K` is unique** once some nonzero velocity is seen: two matrices of
Ignatowsky form with nonzero `γ` and the same nonzero `v` agree only if their constants agree. -/
theorem ignatowsky_K_unique {K K' γ γ' v : ℝ} (hγ : γ ≠ 0) (hv : v ≠ 0)
    (hEq : ignatowskyMatrix K γ v = ignatowskyMatrix K' γ' v) : K = K' := by
  sorry

/-- **SR-09.3 · Composition law of velocities.** If three frame changes have Ignatowsky form with
the same `K` and `Λ u Λ v = Λ w`, then `1 + K u v > 0` and `w = (u + v)/(1 + K u v)`. -/
theorem ignatowsky_composition {K u v w : ℝ}
    (hu : 0 < 1 - K * u ^ 2) (hv : 0 < 1 - K * v ^ 2) (hw : 0 < 1 - K * w ^ 2)
    (hComp : ignatowskyMatrix K (1 / Real.sqrt (1 - K * u ^ 2)) u *
        ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v =
      ignatowskyMatrix K (1 / Real.sqrt (1 - K * w ^ 2)) w) :
    0 < 1 + K * u * v ∧ w = (u + v) / (1 + K * u * v) := by
  sorry

/-- **SR-09.4 · `K = 0` is the Galilean transformation** `t' = t`, `x' = x - v t`. -/
theorem ignatowsky_galilean (v : ℝ) :
    ignatowskyMatrix 0 (1 / Real.sqrt (1 - 0 * v ^ 2)) v = !![1, 0; -v, 1] := by
  sorry

/-- **SR-09.5 · `K = 1/c²` is the Lorentz boost.** For `c > 0` and `|v| < c`, in the coordinates
`(c t, x)` the Ignatowsky matrix with `K = 1/c²` is the SR-02 boost `boostMatrix (v/c)`, whose
factor is Physlib's `LorentzGroup.γ (v/c) = 1/√(1 - (v/c)²)`. -/
theorem ignatowsky_lorentz {c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    0 < 1 - (1 / c ^ 2) * v ^ 2 ∧
      diagonal ![c, 1] * ignatowskyMatrix (1 / c ^ 2) (1 / Real.sqrt (1 - (1 / c ^ 2) * v ^ 2)) v *
        diagonal ![1 / c, 1] = boostMatrix (v / c) := by
  sorry

/-- **SR-09.6 · For `K = 1/c²` the composition law is Einstein's velocity addition** (SR-02's
`velAdd` in units of `c`). -/
theorem ignatowsky_composition_lorentz {c u v : ℝ} (hc : 0 < c) :
    (u + v) / (1 + (1 / c ^ 2) * u * v) = c * velAdd (u / c) (v / c) := by
  sorry

/-- **SR-09.7 · Converse: every `K ≥ 0` occurs.** For `K ≥ 0` the Ignatowsky matrices
`v ↦ γ(v) [[1, -K v], [-v, 1]]` on the velocities `D = {v | K v² < 1}` (all of `ℝ` when `K = 0`)
satisfy every hypothesis of SR-09.1. -/
theorem ignatowskyFamily_of_nonneg {K : ℝ} (hK : 0 ≤ K) :
    IgnatowskyFamily {v : ℝ | K * v ^ 2 < 1}
      (fun v => ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v) := by
  sorry

end Coelestis.SpecialRelativity
