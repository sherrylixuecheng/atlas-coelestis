import Coelestis.Electromagnetism.Larmor

/-!
# EL-79 · Liénard (relativistic Larmor) radiated power from the four-acceleration invariant

A point charge `q` moving with velocity `v` (`|v| < c`) and acceleration `a` in an inertial frame
has Lorentz factor `γ = 1/√(1 − |v|²/c²)` and four-acceleration (signature `(−, +, +, +)`)
`A⁰ = γ⁴ (v·a)/c`, `A = γ² a + γ⁴ (v·a) v / c²`. We prove the kinematic identity
`A·A − (A⁰)² = γ⁶ (|a|² − |v × a|²/c²)`, so that the Liénard power
`P = q² γ⁶ (|a|² − |v × a|²/c²) / (6π ε₀ c³)` equals `q² (A·A − (A⁰)²) / (6π ε₀ c³)`. At `v = 0` it is
EL-13's Larmor power through any sphere; for `v ∥ a` it is `q² γ⁶ |a|² / (6π ε₀ c³)`, and for
`v ⊥ a` it is `q² γ⁴ |a|² / (6π ε₀ c³)`.

**Setting and assumptions.** SI units, `ε₀ > 0`, `c > 0`, sphere radius `r > 0`, real charge `q`,
vectors in `EuclideanSpace ℝ (Fin 3)` with Mathlib's `crossProduct`. Subluminal motion `|v| < c`
is an explicit hypothesis. The physical step is the explicit hypothesis `hInv` of
`lienard_power_of_invariance`: the radiated power, as a function `P v a` of the instantaneous
velocity and acceleration, takes equal values whenever the Minkowski squares of the four-accelerations
agree (the radiated power is a Lorentz scalar built from the four-acceleration, valid when the
rest-frame emission carries no net momentum). Together with the rest-frame anchor `hRest`
(`P 0 a` is EL-13's Larmor power), it forces `P = lienardPower`.

**Version.** Algebraic invariance route. The four-acceleration is given by its closed-form components;
it is not obtained here by differentiating a worldline in proper time.

**Proof sketch.** Expand `‖γ² a + k v‖²` with `k = γ⁴ (v·a)/c²`, use the Lagrange identity
`|v × a|² = |v|²|a|² − (v·a)²` (Mathlib `cross_dot_cross`) and `γ² (1 − |v|²/c²) = 1`; the identity is
then a linear combination of the latter. For the invariance step, the target value
`X = γ⁶ (|a|² − |v × a|²/c²)` is nonnegative (`|v × a| ≤ |v||a| < c|a|`), so a rest-frame
acceleration `a'` with `|a'|² = X` exists; `hInv` transports `P v a` to `P 0 a'`, and EL-13's
`larmor_power` evaluates it.

**Not covered.** Derivation of the radiated power from the Liénard–Wiechert fields (EL-14 lineage);
the proof that `(A⁰, A)` transforms as a four-vector or equals `dU/dτ` along a worldline; angular
distribution and beaming; synchrotron spectrum; radiation reaction. Sources (Liénard 1898, Jackson)
are still to be checked; no citation is made here.

Catalogue id: EL-?? (proposed extension of EL-13; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Real Matrix
open scoped InnerProductSpace

/-- The Lorentz factor `γ = 1 / √(1 − |v|²/c²)` of a velocity `v`. -/
noncomputable def lienardGamma (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / √(1 - ‖v‖ ^ 2 / c ^ 2)

/-- Time component of the four-acceleration, `A⁰ = γ⁴ (v·a) / c`. -/
noncomputable def fourAccelTime (c : ℝ) (v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lienardGamma c v ^ 4 * ⟪v, a⟫_ℝ / c

/-- Spatial part of the four-acceleration, `A = γ² a + γ⁴ (v·a) v / c²`. -/
noncomputable def fourAccelSpace (c : ℝ) (v a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  lienardGamma c v ^ 2 • a + (lienardGamma c v ^ 4 * ⟪v, a⟫_ℝ / c ^ 2) • v

/-- Minkowski square of the four-acceleration in signature `(−, +, +, +)`: `A·A − (A⁰)²`. -/
noncomputable def fourAccelSq (c : ℝ) (v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖fourAccelSpace c v a‖ ^ 2 - fourAccelTime c v a ^ 2

/-- Liénard power `P = q² γ⁶ (|a|² − |v × a|²/c²) / (6π ε₀ c³)`. -/
noncomputable def lienardPower (q ε₀ c : ℝ) (v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q ^ 2 * lienardGamma c v ^ 6 *
      (‖a‖ ^ 2 - ‖(WithLp.toLp 2 (v.ofLp ⨯₃ a.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / c ^ 2) /
    (6 * π * ε₀ * c ^ 3)

private lemma lienard_inner_eq_dot (u w : EuclideanSpace ℝ (Fin 3)) : ⟪u, w⟫_ℝ = u.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

private lemma lienardOneSub_pos {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ < c) :
    0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
  have h1 : ‖v‖ ^ 2 < c ^ 2 := by
    have := norm_nonneg v
    nlinarith
  have h2 : ‖v‖ ^ 2 / c ^ 2 < 1 := (div_lt_one (by positivity)).mpr h1
  linarith

/-- Lagrange identity: `|v × a|² = |v|² |a|² − (v·a)²`. -/
theorem norm_cross_sq (v a : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (v.ofLp ⨯₃ a.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      ‖v‖ ^ 2 * ‖a‖ ^ 2 - ⟪v, a⟫_ℝ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, lienard_inner_eq_dot, WithLp.ofLp_toLp, cross_dot_cross]
  rw [dotProduct_comm a.ofLp v.ofLp]
  ring

/-- `γ² (1 − |v|²/c²) = 1` for `|v| < c`. -/
theorem lienardGamma_sq_mul {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ < c) :
    lienardGamma c v ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2) = 1 := by
  have hs := lienardOneSub_pos hc hv
  rw [lienardGamma, div_pow, one_pow, Real.sq_sqrt hs.le]
  exact one_div_mul_cancel hs.ne'

/-- At rest, `γ = 1`. -/
theorem lienardGamma_zero (c : ℝ) : lienardGamma c 0 = 1 := by
  simp [lienardGamma]

/-- At rest the four-acceleration is `(0, a)`, so its Minkowski square is `|a|²`. -/
theorem fourAccelSq_zero (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    fourAccelSq c 0 a = ‖a‖ ^ 2 := by
  simp [fourAccelSq, fourAccelTime, fourAccelSpace, lienardGamma_zero]

/-- **Four-acceleration identity.** For `|v| < c`,
`A·A − (A⁰)² = γ⁶ (|a|² − |v × a|²/c²)`. -/
theorem fourAccelSq_eq {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ < c)
    (a : EuclideanSpace ℝ (Fin 3)) :
    fourAccelSq c v a = lienardGamma c v ^ 6 *
      (‖a‖ ^ 2 - ‖(WithLp.toLp 2 (v.ofLp ⨯₃ a.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / c ^ 2) := by
  have hg := lienardGamma_sq_mul hc hv
  have hav : ⟪a, v⟫_ℝ = ⟪v, a⟫_ℝ := real_inner_comm v a
  rw [norm_cross_sq]
  unfold fourAccelSq fourAccelTime fourAccelSpace
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs, hav]
  linear_combination
    (-(lienardGamma c v ^ 4 * ‖a‖ ^ 2 + lienardGamma c v ^ 6 * ⟪v, a⟫_ℝ ^ 2 / c ^ 2)) * hg

/-- **Liénard power as a four-acceleration invariant.** For `|v| < c`,
`P = q² (A·A − (A⁰)²) / (6π ε₀ c³)`. -/
theorem lienardPower_eq_fourAccelSq (q ε₀ : ℝ) {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hv : ‖v‖ < c) (a : EuclideanSpace ℝ (Fin 3)) :
    lienardPower q ε₀ c v a = q ^ 2 * fourAccelSq c v a / (6 * π * ε₀ * c ^ 3) := by
  rw [fourAccelSq_eq hc hv, lienardPower]
  ring

/-- **Rest-frame limit.** At `v = 0` the Liénard power is EL-13's Larmor power through any sphere
of radius `r > 0`. -/
theorem lienardPower_zero_velocity {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin 3)) :
    lienardPower q ε₀ c 0 a = larmorPower q ε₀ c r a := by
  rw [larmor_power hε₀ hc hr, lienardPower, norm_cross_sq, lienardGamma_zero, norm_zero,
    inner_zero_left]
  ring

/-- **Collinear motion.** If `v × a = 0` (`v ∥ a`), then `P = q² γ⁶ |a|² / (6π ε₀ c³)`. -/
theorem lienardPower_of_cross_eq_zero (q ε₀ c : ℝ) {v a : EuclideanSpace ℝ (Fin 3)}
    (hPar : v.ofLp ⨯₃ a.ofLp = 0) :
    lienardPower q ε₀ c v a = q ^ 2 * lienardGamma c v ^ 6 * ‖a‖ ^ 2 / (6 * π * ε₀ * c ^ 3) := by
  rw [lienardPower, hPar, WithLp.toLp_zero, norm_zero]
  ring

/-- **Transverse motion.** If `v·a = 0` and `|v| < c`, then `P = q² γ⁴ |a|² / (6π ε₀ c³)`. -/
theorem lienardPower_of_inner_eq_zero (q ε₀ : ℝ) {c : ℝ} {v a : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hv : ‖v‖ < c) (hPerp : ⟪v, a⟫_ℝ = 0) :
    lienardPower q ε₀ c v a = q ^ 2 * lienardGamma c v ^ 4 * ‖a‖ ^ 2 / (6 * π * ε₀ * c ^ 3) := by
  have hg := lienardGamma_sq_mul hc hv
  rw [lienardPower, norm_cross_sq, hPerp]
  linear_combination (q ^ 2 * lienardGamma c v ^ 4 * ‖a‖ ^ 2 / (6 * π * ε₀ * c ^ 3)) * hg

/-- The Liénard bracket is nonnegative below light speed: `|v × a|²/c² ≤ |a|²`. -/
private lemma lienardBracket_nonneg {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) (a : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lienardGamma c v ^ 6 *
      (‖a‖ ^ 2 - ‖(WithLp.toLp 2 (v.ofLp ⨯₃ a.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / c ^ 2) := by
  have h1 : ‖v‖ ^ 2 < c ^ 2 := by
    have := norm_nonneg v
    nlinarith
  have hle : (‖v‖ ^ 2 * ‖a‖ ^ 2 - ⟪v, a⟫_ℝ ^ 2) / c ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right h1.le (sq_nonneg ‖a‖)
    nlinarith [sq_nonneg ⟪v, a⟫_ℝ]
  rw [norm_cross_sq]
  have hγ : 0 ≤ lienardGamma c v ^ 6 := by
    rw [show lienardGamma c v ^ 6 = (lienardGamma c v ^ 3) ^ 2 by ring]
    exact sq_nonneg _
  exact mul_nonneg hγ (by linarith)

/-- **Liénard power from Lorentz invariance.** Let `P v a` be the power radiated by the charge with
instantaneous velocity `v` and acceleration `a`. Assume (`hRest`) that at rest it is EL-13's Larmor
power through a sphere of radius `r`, and (`hInv`) that for subluminal velocities it depends on
`(v, a)` only through the Minkowski square of the four-acceleration. Then for every `|v| < c`,
`P v a = q² γ⁶ (|a|² − |v × a|²/c²) / (6π ε₀ c³)`. -/
theorem lienard_power_of_invariance {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hRest : ∀ a, P 0 a = larmorPower q ε₀ c r a)
    (hInv : ∀ v a v' a', ‖v‖ < c → ‖v'‖ < c →
      fourAccelSq c v a = fourAccelSq c v' a' → P v a = P v' a')
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < c) (a : EuclideanSpace ℝ (Fin 3)) :
    P v a = lienardPower q ε₀ c v a := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = lienardGamma c v ^ 6 *
      (‖a‖ ^ 2 - ‖(WithLp.toLp 2 (v.ofLp ⨯₃ a.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / c ^ 2) :=
    ⟨_, rfl⟩
  have hXnn : 0 ≤ X := by rw [hX]; exact lienardBracket_nonneg hc hv a
  have he : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  obtain ⟨a', hna'⟩ : ∃ a' : EuclideanSpace ℝ (Fin 3), ‖a'‖ ^ 2 = X :=
    ⟨√X • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hXnn]⟩
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < c := by rw [norm_zero]; exact hc
  have hsq : fourAccelSq c v a = fourAccelSq c 0 a' := by
    rw [fourAccelSq_eq hc hv, fourAccelSq_zero, hna', hX]
  rw [hInv v a 0 a' hv h0 hsq, hRest, larmor_power hε₀ hc hr, hna', hX, lienardPower]
  ring

end Coelestis.Electromagnetism
