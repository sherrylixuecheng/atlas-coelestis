import CoelestisStatements.RateTheory.InstantonJacobiExistence

/-!
# The continuum primed determinant: the `ε`-derivative of the monodromy (RT-13)

Theory. For the periodic fluctuation operator `−m d²/dτ² + W + ε` on `[0, L]`, the normalised
periodic determinant is `tr M_ε(L) − 2` (RT-13.43). When `ε = 0` is an exact zero mode
(`tr M_0(L) = 2`), the continuum primed determinant is, in the same normalisation, the
derivative `∂_ε (tr M_ε(L) − 2)|_{ε=0}`. This module proves that the derivative exists and
computes it from the unperturbed fundamental solutions `u` (`u(0) = 1`, `u̇(0) = 0`) and `v`
(`v(0) = 0`, `v̇(0) = 1`):

`∂_ε tr M_ε(L)|₀ = (1/m) [ v(L) ∫_0^L u² − u(L) ∫_0^L u v + v̇(L) ∫_0^L u v − u̇(L) ∫_0^L v² ]`.

Setting and assumptions (explicit hypotheses): `m > 0`, `L > 0`, `W` continuous; for every `ε`
the fundamental solutions `uF ε`, `vF ε` of `m ÿ = (W + ε) y` are given functions with
`HasDerivAt` hypotheses on `ℝ` (they exist by `jacobi_solution_exists`).

Proof sketch.
* `wronskian_eq_one`: `u v̇ − u̇ v ≡ 1`.
* `variation_of_constants`: `z = v ∫ u s/m − u ∫ v s/m` solves `m z̈ = W z + s`, `z(0) = ż(0) = 0`.
* `jacobi_perturbation_bound`: Gronwall bound for `m d̈ = W d + m r`, `d(0) = ḋ(0) = 0`.
* The remainder `uF ε − u − ε z_u` solves the Jacobi equation for `W + ε` with source `ε² z_u`,
  so it is `O(ε²)` at `L`, uniformly for `|ε| ≤ 1`; likewise for `v̇`.
* `hasDerivAt_of_sq_bound`: an `O(ε²)` remainder gives the derivative.

Contents: the four items above and `monodromy_trace_hasDerivAt`, with `monodromyTraceDeriv`
the explicit derivative.

Not covered: the exchange with the bead limit (in `InstantonPrimedLimit`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix Asymptotics

namespace Coelestis.RateTheory

/-- **Wronskian.** For two solutions of `m ÿ = W y` with data `(1, 0)` and `(0, 1)`,
`u v̇ − u̇ v ≡ 1`. -/
theorem wronskian_eq_one (m : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) (t : ℝ) :
    u t * v' t - u' t * v t = 1 := by
  sorry

/-- The variation-of-constants solution with source `s`. -/
noncomputable def variationSol (m : ℝ) (u v s : ℝ → ℝ) (t : ℝ) : ℝ :=
  v t * (∫ x in (0 : ℝ)..t, u x * s x / m) - u t * ∫ x in (0 : ℝ)..t, v x * s x / m

/-- Its derivative. -/
noncomputable def variationSol' (m : ℝ) (u u' v v' s : ℝ → ℝ) (t : ℝ) : ℝ :=
  v' t * (∫ x in (0 : ℝ)..t, u x * s x / m) - u' t * ∫ x in (0 : ℝ)..t, v x * s x / m

/-- **Variation of constants.** `z = variationSol` solves `m z̈ = W z + s`, `z(0) = ż(0) = 0`. -/
theorem variation_of_constants (m : ℝ) (W u u' v v' s : ℝ → ℝ) (hm : 0 < m)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) (hs : Continuous s) :
    (∀ t, HasDerivAt (variationSol m u v s) (variationSol' m u u' v v' s t) t) ∧
      (∀ t, HasDerivAt (variationSol' m u u' v v' s)
        (W t * variationSol m u v s t / m + s t / m) t) ∧
      variationSol m u v s 0 = 0 ∧ variationSol' m u u' v v' s 0 = 0 := by
  sorry

/-- **Gronwall bound** for `ḋ = d'`, `ḋ' = W d/m + r`, `d(0) = d'(0) = 0`, with
`|W|/m ≤ K`, `K ≥ 1`, `|r| ≤ R` on `[0, L]`. -/
theorem jacobi_perturbation_bound (m L K R : ℝ) (W d d' r : ℝ → ℝ) (hm : 0 < m) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hW : ∀ t ∈ Icc 0 L, |W t| / m ≤ K) (hr : ∀ t ∈ Icc 0 L, |r t| ≤ R)
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd' : ∀ t, HasDerivAt d' (W t * d t / m + r t) t)
    (h0 : d 0 = 0) (h0' : d' 0 = 0) :
    |d L| ≤ gronwallBound 0 K R L ∧ |d' L| ≤ gronwallBound 0 K R L := by
  sorry

/-- An `O(ε²)` remainder gives a derivative. -/
theorem hasDerivAt_of_sq_bound (f : ℝ → ℝ) (D C : ℝ)
    (hBound : ∀ ε, |ε| ≤ 1 → |f ε - f 0 - ε * D| ≤ C * ε ^ 2) : HasDerivAt f D 0 := by
  sorry

/-- The derivative of the monodromy trace, from the unperturbed fundamental solutions. -/
noncomputable def monodromyTraceDeriv (m L : ℝ) (u u' v v' : ℝ → ℝ) : ℝ :=
  variationSol m u v u L + variationSol' m u u' v v' v L

/-- **The `ε`-derivative of the monodromy trace (continuum primed determinant).** For families
`uF ε`, `vF ε` of fundamental solutions of `m ÿ = (W + ε) y`, the trace `tr M_ε(L)` has
derivative `monodromyTraceDeriv` at `ε = 0`. -/
theorem monodromy_trace_hasDerivAt (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) :
    HasDerivAt (fun ε => (monodromy (uF ε) (u'F ε) (vF ε) (v'F ε) L).trace)
      (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0)) 0 := by
  sorry

end Coelestis.RateTheory
