import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# NP-10 · Effective-range expansion of the s-wave phase shift (statement)

**Theory.** For a short-range potential, consider the low-energy s-wave phase shift `δ(k)` when it admits the
effective-range expansion (Bethe 1949; Blatt and Jackson 1949)
`k cot δ(k) = −1/a + r₀ k²/2 + O(k⁴)` as `k → 0`,
which defines the scattering length `a` and the effective range `r₀`. For an impenetrable sphere of
radius `R` the phase shift is `δ(k) = −kR`, and `k cot δ(k) = −1/R + R k²/3 + O(k⁴)`, so
`a = R` and `r₀ = 2R/3`.

**How `a` and `r₀` are formalized.** `HasEffectiveRange δ a r₀` is the proposition
`(fun k => k * cot (δ k) − (−a⁻¹ + r₀ k²/2)) =O[𝓝[≠] 0] (fun k => k⁴)`: Mathlib's big-O
(`Asymptotics.IsBigO`) along the punctured neighbourhood `𝓝[≠] 0 = nhdsWithin 0 {0}ᶜ` of
`k = 0` in `ℝ`. Here `k` is the real wave number, `δ : ℝ → ℝ` is any function (only its germ at
`0` matters), and `cot = cos / sin` is Mathlib's `Real.cot`. The scattering length and effective
range of `δ` are then *the* `a` and `r₀` with `HasEffectiveRange δ a r₀`; the theorem
`HasEffectiveRange.unique` shows that the pair is unique when it exists, so this is a definition.
Sign convention: the nuclear one, `k cot δ → −1/a`, in which a hard sphere has `a = R > 0`.
For nonzero `a`, the parameter is the physical scattering length. Lean sets `0⁻¹ = 0`, so the
sentinel `a = 0` encodes a zero inverse scattering length, never a physical zero scattering length:
`1/a = 0` (the unitary limit `|a| = ∞`); a phase shift with `k cot δ → ±∞` has no expansion here.

**Setting and assumptions.** Units with `ħ = 1`, s wave only, energy `E = k²/2μ`. The hard sphere
enters through its phase shift `hardSpherePhaseShift R k = −kR` (the s-wave radial solution
`sin(kr + δ)` vanishing at `r = R`); the radius `R > 0` is an explicit hypothesis. The explicit
remainder bound `|…| ≤ R³ k⁴/4` for `0 < |k| ≤ 1/R` is stated separately from the big-O form.

**Not covered here.** The existence of the expansion for a general short-range potential (the
Bethe derivation from the radial Schrödinger equation and the Wronskian), the shape-parameter term
`P r₀³ k⁴`, higher partial waves, the attractive square well, Coulomb-modified expansions and
the bound-state pole relation.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/EffectiveRange.lean` under the same names.
-/

namespace Coelestis.NuclearPhysics

open Filter Topology Asymptotics

/-- **Effective-range expansion.** `HasEffectiveRange δ a r₀` says that the s-wave phase shift `δ`
satisfies `k cot δ(k) = −1/a + r₀ k²/2 + O(k⁴)` as `k → 0` with `k ≠ 0`: the remainder
`k cot δ(k) − (−a⁻¹ + r₀ k²/2)` is big-O of `k⁴` along the punctured neighbourhood `𝓝[≠] 0`. -/
def HasEffectiveRange (δ : ℝ → ℝ) (a r₀ : ℝ) : Prop :=
  (fun k : ℝ => k * Real.cot (δ k) - (-a⁻¹ + r₀ * k ^ 2 / 2)) =O[𝓝[≠] 0] fun k => k ^ 4

/-- The s-wave phase shift of an impenetrable (hard) sphere of radius `R`: `δ(k) = −kR`. -/
def hardSpherePhaseShift (R : ℝ) (k : ℝ) : ℝ := -(k * R)

/-- **The expansion determines `a` and `r₀`.** If `δ` has an effective-range expansion with
parameters `(a, r₀)` and with `(a', r₀')`, then `a = a'` and `r₀ = r₀'`. -/
theorem HasEffectiveRange.unique {δ : ℝ → ℝ} {a r₀ a' r₀' : ℝ}
    (hexp : HasEffectiveRange δ a r₀) (hexp' : HasEffectiveRange δ a' r₀') :
    a = a' ∧ r₀ = r₀' := by
  sorry

/-- **Explicit remainder bound for the hard sphere.** For `R > 0`, `k ≠ 0` and `|k| R ≤ 1`,
`|k cot δ(k) − (−1/R + (2R/3) k²/2)| ≤ R³ k⁴ / 4` with `δ(k) = −kR`. -/
theorem hardSphere_kcot_bound {R k : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hkR : |k| * R ≤ 1) :
    |k * Real.cot (hardSpherePhaseShift R k) - (-R⁻¹ + 2 * R / 3 * k ^ 2 / 2)|
      ≤ R ^ 3 / 4 * k ^ 4 := by
  sorry

/-- **Hard sphere, effective-range expansion.** For `R > 0`, the hard-sphere phase shift satisfies
`k cot δ(k) = −1/R + (2R/3) k²/2 + O(k⁴)`, i.e. `a = R` and `r₀ = 2R/3`. -/
theorem hardSphere_hasEffectiveRange {R : ℝ} (hR : 0 < R) :
    HasEffectiveRange (hardSpherePhaseShift R) R (2 * R / 3) := by
  sorry

/-- **Hard sphere, scattering length and effective range.** For `R > 0`, the only parameters of an
effective-range expansion of the hard-sphere phase shift are `a = R` and `r₀ = 2R/3`. -/
theorem hardSphere_scatteringLength_effectiveRange {R a r₀ : ℝ} (hR : 0 < R)
    (hexp : HasEffectiveRange (hardSpherePhaseShift R) a r₀) :
    a = R ∧ r₀ = 2 * R / 3 := by
  sorry

end Coelestis.NuclearPhysics
