import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# MK-08 · von Neumann–Mullins law for a two-dimensional grain (statement)

**Theory.** In a two-dimensional polycrystal whose grain boundaries all have the same energy
(tension) `γ` and mobility `M`, every boundary moves along its normal with speed `v = M γ κ`
(curvature-driven motion, MK-09), and boundaries meet three at a time at triple junctions in
Herring balance (MK-05), hence at 120°. The area `A` of a grain with `n` sides then changes at the
rate `dA/dt = (π M γ / 3)(n − 6)`, independent of the grain's size and shape: grains with fewer
than six sides shrink, six-sided grains keep their area, grains with more than six sides grow.

**Setting.** One grain at one instant. Its boundary is a closed curve made of `n` smooth sides,
traversed counter-clockwise (interior on the left). Side `k` is parametrised by arc length on
`[0, L k]`; `κ k s` is its signed curvature (positive where the side bends towards the grain's
interior) and `v k s` its inward normal velocity. At the vertex `k` (where side `k` ends and side
`k + 1` begins) three boundaries meet, with unit tangent vectors `a k`, `b k`, `c k` in
`EuclideanSpace ℝ (Fin 2)` pointing away from the junction: `a k` and `b k` are the two sides of
this grain and `c k` is the third boundary, between the two neighbouring grains. `ext k` is the
exterior (turning) angle of the boundary at vertex `k`.

**Assumptions, all explicit hypotheses (none is proved here).**
* `hbal` — isotropic Herring balance at every junction, `γ a + γ b + γ c = 0` with `γ > 0` (MK-05).
* `hext` — the grain occupies the sector between its two sides, so the tangent turns by
  `π − ∠(a k, b k)` at the vertex (the exterior angle of a corner with unoriented interior angle
  `∠(a k, b k)`).
* `hUmlauf` — Hopf's Umlaufsatz for the closed piecewise-smooth boundary: the total turning of the
  tangent, curvature integrals of the sides plus exterior angles at the corners, is `2π`.
* `hv` — curvature-driven motion `v = M γ κ` along every side (MK-09).
* `harea` — the rate of change of the enclosed area is minus the integral of the inward normal
  velocity over the boundary, `dA/dt = −∮ v ds` (Reynolds transport for a moving domain).

**Statements.** Exterior angle `π/3` at each junction (from MK-05's 120° angles); total curvature of
the sides `∑ₖ ∫ κ ds = 2π − n π / 3`; the von Neumann–Mullins law; the sign of the rate; and, for
constant `n` on a time interval, the area is linear in time, `A(t) = A(0) + (π M γ / 3)(n − 6) t`.

**Reynolds step (MK-08.6, MK-08.7, appended 2026-12-25).** The area is taken as the Green
(shoelace) functional `A = ½ ∮ (x dy − y dx)` of the closed chain of sides
`u ↦ (X k (t, u), Y k (t, u))`, `u ∈ [0, 1]`, each `C²` in `(t, u)`, with side `k` ending where side
`k + 1` (cyclically, `finRotate`) begins at every time. Differentiating under the integral,
commuting the mixed partials and integrating by parts in `u`, the boundary terms telescope around
the closed chain, giving `dA/dt = ∑ₖ ∫₀¹ (∂ₜX ∂ᵤY − ∂ₜY ∂ᵤX) du = −∮ v ds`, `v` the inward normal
velocity. This discharges the `harea` input of MK-08.3: `von_neumann_mullins_green` proves
`dA/dt = (π M γ / 3)(n − 6)` for the Green area of a moving `C²` boundary from the Herring, Umlaufsatz
and motion-law hypotheses alone.

**Turning step (MK-08.8, MK-08.9, appended 2026-12-26).** Writing the unit tangent of side `k`
as the complex number `T = (∂ᵤX + i ∂ᵤY) / ‖∂ᵤγ‖`, the Frenet equation `∂ᵤT = i κ ‖∂ᵤγ‖ T` gives
`T(1) = exp(i ∫ κ ds) T(0)` on each side; composing with the corner rotations `exp(i ext)` around
the closed chain shows that the total turning `∑ₖ ∫ κ ds + ∑ ext` is `2π` times an integer (the
rotation index). Any bound placing it strictly within `2π` of `2π` then forces the Umlaufsatz
identity; `von_neumann_mullins_frenet` uses this in place of the identity itself.

**Not covered.** Hopf's theorem that a simple closed curve has rotation index one (here replaced by
the turning bound `|∑ₖ ∫ κ ds + ∑ ext − 2π| < 2π`) and the velocity law itself (inputs); the
identification of the
Green functional with the Lebesgue area of the enclosed region (Green's theorem for a Jordan
domain);
nonnegative side lengths, curvature integrability and the construction of a closed boundary from
the supplied data (these are not hypotheses of the algebraic theorem);
existence and regularity of the boundary motion; topological events (side-switching T1 and grain
vanishing T2), which change `n`; anisotropic boundary energy or mobility; triple-junction drag;
three dimensions (MacPherson–Srolovitz).

Catalogue id MK-08 (propositions MK-08.1 to MK-08.9).
-/

namespace Coelestis.Microstructure

open InnerProductGeometry Real

/-- **Exterior angle at an isotropic triple junction (MK-08.1).** If three boundaries of equal
tension `γ > 0` with unit tangents `a, b, c` are in Herring balance, and the grain lies in the sector
between `a` and `b`, the boundary of the grain turns by `π/3` at the junction. -/
theorem exterior_angle_eq_pi_div_three (γ ext : ℝ) (a b c : EuclideanSpace ℝ (Fin 2))
    (hγ : 0 < γ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbal : γ • a + γ • b + γ • c = 0) (hext : ext = π - angle a b) :
    ext = π / 3 := by
  sorry

/-- **Total curvature of the sides (MK-08.2).** For a grain with `n` sides meeting its neighbours
at isotropic triple junctions, the integrated curvature of all sides together is `2π − n π / 3`. -/
theorem total_side_curvature (n : ℕ) (γ : ℝ) (hγ : 0 < γ) (L : Fin n → ℝ) (κ : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ s in (0)..(L k), κ k s) + ∑ k, ext k = 2 * π) :
    ∑ k, (∫ s in (0)..(L k), κ k s) = 2 * π - n * π / 3 := by
  sorry

/-- **von Neumann–Mullins law (MK-08.3).** Under the hypotheses listed in the module docstring
(isotropic Herring balance at the `n` junctions, Umlaufsatz, `v = M γ κ`, `dA/dt = −∮ v ds`), the
area of the grain changes at the rate `dA/dt = (π M γ / 3)(n − 6)`. -/
theorem von_neumann_mullins (n : ℕ) (M γ dAdt : ℝ) (hγ : 0 < γ) (L : Fin n → ℝ)
    (κ v : Fin n → ℝ → ℝ) (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ s in (0)..(L k), κ k s) + ∑ k, ext k = 2 * π)
    (hv : ∀ k, ∀ s ∈ Set.uIcc 0 (L k), v k s = M * γ * κ k s)
    (harea : dAdt = -∑ k, ∫ s in (0)..(L k), v k s) :
    dAdt = π * M * γ / 3 * (n - 6) := by
  sorry

/-- **Sign of the rate (MK-08.4).** For positive mobility and tension, the von Neumann–Mullins rate
`(π M γ / 3)(n − 6)` is negative for `n < 6` (the grain shrinks), zero for `n = 6` and positive for
`n > 6` (the grain grows). -/
theorem von_neumann_mullins_sign (n : ℕ) (M γ : ℝ) (hM : 0 < M) (hγ : 0 < γ) :
    (π * M * γ / 3 * (n - 6) < 0 ↔ n < 6) ∧ (π * M * γ / 3 * (n - 6) = 0 ↔ n = 6) ∧
      (0 < π * M * γ / 3 * (n - 6) ↔ 6 < n) := by
  sorry

/-- **Linear area evolution (MK-08.5).** If, on a time interval `[0, T]` during which the grain
keeps `n` sides, its area `A` is continuous and has derivative `(π M γ / 3)(n − 6)` at every interior
time (as MK-08.3 gives at each instant), then `A(t) = A(0) + (π M γ / 3)(n − 6) t` on `[0, T]`. -/
theorem area_linear_in_time (n : ℕ) (M γ T : ℝ) (A : ℝ → ℝ)
    (hcont : ContinuousOn A (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt A (π * M * γ / 3 * (n - 6)) t) :
    ∀ t ∈ Set.Icc 0 T, A t = A 0 + π * M * γ / 3 * (n - 6) * t := by
  sorry

-- ==== appended: R-LEDGER-E (Claude Opus 5.5 medium, 2026-12-25) ====

section Reynolds

open Set Filter Topology MeasureTheory

/-- Time derivative of a function of `(time, curve parameter)`. -/
noncomputable def partialTime (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- Parameter derivative of a function of `(time, curve parameter)`. -/
noncomputable def partialParam (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- Green (shoelace) area `½ ∮ (x dy − y dx)` of a closed boundary made of `n` sides, side `k`
being `u ↦ (X k (t, u), Y k (t, u))` on `[0, 1]`. -/
noncomputable def greenArea {n : ℕ} (X Y : Fin n → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * ∑ k, ∫ u in (0 : ℝ)..1,
    (X k (t, u) * partialParam (Y k) (t, u) - Y k (t, u) * partialParam (X k) (t, u))

/-- Speed `‖∂ᵤγ‖` of the side `γ = (X, Y)`. -/
noncomputable def sideSpeed (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (partialParam X p ^ 2 + partialParam Y p ^ 2)

/-- Inward normal velocity of a counter-clockwise side: the velocity `∂ₜγ` against the inward
unit normal `J ∂ᵤγ / ‖∂ᵤγ‖`, `J (a, b) = (−b, a)`. -/
noncomputable def inwardNormalVelocity (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (partialTime Y p * partialParam X p - partialTime X p * partialParam Y p) / sideSpeed X Y p

/-- **Reynolds transport for the Green area (MK-08.6).** For a closed boundary made of `n` sides
`u ↦ (X k (t, u), Y k (t, u))`, `u ∈ [0, 1]`, each `C²` in `(t, u)`, whose side `k` ends where side
`k + 1` (cyclically) begins at every time, the Green area changes at the rate
`∑ₖ ∫₀¹ (∂ₜX ∂ᵤY − ∂ₜY ∂ᵤX) du`. -/
theorem greenArea_hasDerivAt {n : ℕ} (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ) :
    HasDerivAt (greenArea X Y)
      (∑ k, ∫ u in (0 : ℝ)..1,
        (partialTime (X k) (t, u) * partialParam (Y k) (t, u) -
          partialTime (Y k) (t, u) * partialParam (X k) (t, u))) t := by
  sorry

/-- **Reynolds transport in normal-velocity form (MK-08.6).** The Green area changes at
`−∑ₖ ∫₀¹ v ‖∂ᵤγ‖ du = −∮ v ds`, `v` the inward normal velocity of the counter-clockwise boundary. -/
theorem greenArea_hasDerivAt_normal {n : ℕ} (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ) :
    HasDerivAt (greenArea X Y)
      (-∑ k, ∫ u in (0 : ℝ)..1,
        inwardNormalVelocity (X k) (Y k) (t, u) * sideSpeed (X k) (Y k) (t, u)) t := by
  sorry

/-- **von Neumann–Mullins law for a moving boundary (MK-08.7).** For a grain whose boundary is a
closed counter-clockwise chain of `n` sides, each `C²` in `(t, u)`, with isotropic Herring balance and
exterior angles at the `n` junctions, the parametric Umlaufsatz `∑ₖ ∫₀¹ κ ‖∂ᵤγ‖ du + ∑ ext = 2π` and
curvature-driven motion `v = M γ κ` at time `t`, the Green area of the grain changes at
`(π M γ / 3)(n − 6)`. The area-rate input of MK-08.3 is proved here (MK-08.6). -/
theorem von_neumann_mullins_green (n : ℕ) (M γ : ℝ) (hγ : 0 < γ) (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ)
    (κ : Fin n → ℝ → ℝ) (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ u in (0 : ℝ)..1, κ k u * sideSpeed (X k) (Y k) (t, u)) + ∑ k, ext k =
      2 * π)
    (hv : ∀ k, ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      inwardNormalVelocity (X k) (Y k) (t, u) = M * γ * κ k u) :
    HasDerivAt (greenArea X Y) (π * M * γ / 3 * (n - 6)) t := by
  sorry

end Reynolds

-- ==== appended: R-MK08 (Claude Opus 5.5 medium, 2026-12-26) ====

section Umlauf

open Set

/-- Unit tangent `(∂ᵤX + i ∂ᵤY) / ‖∂ᵤγ‖` of the side `γ = (X, Y)`, as a complex number. -/
noncomputable def unitTangent (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((partialParam X p : ℂ) + (partialParam Y p : ℂ) * Complex.I) / (sideSpeed X Y p : ℂ)

/-- **Transport of the tangent along a side (MK-08.8).** If a complex tangent field `T` on `[0, 1]`
turns at the continuous rate `ω` (Frenet equation `T' = i ω T`), then
`T(1) = exp(i ∫₀¹ ω) T(0)`. -/
theorem tangent_transport (T : ℝ → ℂ) (ω : ℝ → ℝ) (hω : Continuous ω)
    (hT : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt T (Complex.I * (ω u : ℂ) * T u) u) :
    T 1 = Complex.exp (((∫ u in (0 : ℝ)..1, ω u : ℝ) : ℂ) * Complex.I) * T 0 := by
  sorry

/-- **Quantized total turning (MK-08.8).** For a closed chain of `n` sides whose tangents `T k`
obey the Frenet equation with continuous turning rates `ω k` on `[0, 1]`, never vanish at the start
of a side, and turn by the signed exterior angle `ext k` at the corner where side `k` meets side
`k + 1` (cyclically), the total turning `∑ₖ ∫₀¹ ω k + ∑ₖ ext k` is an integer multiple of `2π`
(the rotation index). -/
theorem total_turning_eq_two_pi_mul_int {n : ℕ} (T : Fin n → ℝ → ℂ) (ω : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (hω : ∀ k, Continuous (ω k))
    (hT : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (T k) (Complex.I * (ω k u : ℂ) * T k u) u)
    (hT0 : ∀ k, T k 0 ≠ 0)
    (hcorner : ∀ k, T (finRotate n k) 0 = Complex.exp ((ext k : ℂ) * Complex.I) * T k 1) :
    ∃ m : ℤ, ∑ k, (∫ u in (0 : ℝ)..1, ω k u) + ∑ k, ext k = 2 * π * m := by
  sorry

/-- **Rotation index one from a turning bound (MK-08.8).** Under the hypotheses of
`total_turning_eq_two_pi_mul_int`, if the total turning is within `2π` of `2π` then it equals `2π`:
the Umlaufsatz identity follows from quantization and a coarse bound. -/
theorem total_turning_eq_two_pi {n : ℕ} (T : Fin n → ℝ → ℂ) (ω : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (hω : ∀ k, Continuous (ω k))
    (hT : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (T k) (Complex.I * (ω k u : ℂ) * T k u) u)
    (hT0 : ∀ k, T k 0 ≠ 0)
    (hcorner : ∀ k, T (finRotate n k) 0 = Complex.exp ((ext k : ℂ) * Complex.I) * T k 1)
    (hnear : |∑ k, (∫ u in (0 : ℝ)..1, ω k u) + ∑ k, ext k - 2 * π| < 2 * π) :
    ∑ k, (∫ u in (0 : ℝ)..1, ω k u) + ∑ k, ext k = 2 * π := by
  sorry

/-- **von Neumann–Mullins law with the turning step proved (MK-08.9).** As
`von_neumann_mullins_green`, but the Umlaufsatz input is replaced by its geometric content: the unit
tangent of each side obeys the Frenet equation `∂ᵤT = i κ ‖∂ᵤγ‖ T` with continuous curvature `κ`,
the sides are regular at their start, the tangent turns by `ext k` at each junction, and the total
turning is within `2π` of `2π`. The equality `∑ₖ ∫ κ ds + ∑ ext = 2π` is then derived
(MK-08.8), and the Green area changes at `(π M γ / 3)(n − 6)`. -/
theorem von_neumann_mullins_frenet (n : ℕ) (M γ : ℝ) (hγ : 0 < γ) (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ)
    (κ : Fin n → ℝ → ℝ) (hκ : ∀ k, Continuous (κ k)) (ext : Fin n → ℝ)
    (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hFrenet : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => unitTangent (X k) (Y k) (t, s))
        (Complex.I * ((κ k u * sideSpeed (X k) (Y k) (t, u) : ℝ) : ℂ) *
          unitTangent (X k) (Y k) (t, u)) u)
    (hreg : ∀ k, sideSpeed (X k) (Y k) (t, 0) ≠ 0)
    (hcorner : ∀ k, unitTangent (X (finRotate n k)) (Y (finRotate n k)) (t, 0) =
      Complex.exp ((ext k : ℂ) * Complex.I) * unitTangent (X k) (Y k) (t, 1))
    (hnear : |∑ k, (∫ u in (0 : ℝ)..1, κ k u * sideSpeed (X k) (Y k) (t, u)) + ∑ k, ext k -
      2 * π| < 2 * π)
    (hv : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1,
      inwardNormalVelocity (X k) (Y k) (t, u) = M * γ * κ k u) :
    HasDerivAt (greenArea X Y) (π * M * γ / 3 * (n - 6)) t := by
  sorry

end Umlauf

end Coelestis.Microstructure
