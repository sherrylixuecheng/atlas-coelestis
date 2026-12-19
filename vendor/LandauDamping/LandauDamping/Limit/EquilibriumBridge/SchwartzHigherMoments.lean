import LandauDamping.Limit.EquilibriumBridge.SchwartzMoments

/-!
# The equilibrium's **higher** velocity moments at a Schwartz-class `f⁰`

`Limit.EquilibriumClass` controls `f̂⁰` and its first derivative only, so the per-moment equation at
the `ε` limit (`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`,
`Limit/EpsilonLimit/HkmClass/MomentEquation.lean`) carries two hypotheses on the equilibrium's
higher velocity moments — a sup bound `hf0bd` and a one-step naming identity in line form
`hf0line`. That is register entry `MATH-R9-equilibrium-higher-moments`, whose own reconsideration
records that both are already covered by locked semantic decision 10 (`f⁰` is Schwartz-class,
*because* the equilibrium is deliberately assumed regular at every moment order).

This module supplies them, at the equilibrium R3 already constructs
(`Limit.analyticMomentFamilyOfSchwartz`, `EquilibriumBridge/SchwartzDatum.lean`). Nothing here is
new mathematics: it is the wiring the register entry asks for.

## What lands here

* `Limit.hasDerivAt_momentFamilyOfProfile_line` — `hf0line`'s shape at **any** smooth velocity
  profile. The naming identity in line form is the chain rule through the re-norming
  `EuclideanSpace ℝ (Fin d) ≃ X d` composed with `FieldTrace.iteratedCoordDerivX_add_single`; the
  `(−i)^{|γ|}` of the naming convention is what turns the coordinate derivative into the factor
  `i·f0 (γ + e_i)`.
* `Limit.hasDerivAt_analyticMomentFamilyOfSchwartz_line` — the same at the Schwartz equilibrium.
* `Limit.schwartzMomentSupConst` — `hf0bd`'s constant: the sum over the retained multi-indices of
  the `(0,0)` Schwartz seminorm of `𝓕(momentSchwartz β f⁰)`. A **sum** rather than a max, so that
  nonemptiness of the retained range is never needed and nonnegativity is `positivity`.
* `Limit.norm_analyticMomentFamilyOfSchwartz_le` — `hf0bd` at that constant, uniformly over every
  `γ` with `|γ| ≤ N` and every velocity frequency.

## Why a Schwartz seminorm is the right bound, and where the order enters

`EquilibriumBridge/SchwartzMoments.lean`'s `Limit.iteratedCoordDerivE_fourier` identifies
`∂_η^γ(𝓕 f⁰)` with the transform of the Schwartz map `Limit.momentSchwartz γ f⁰`, so **every**
velocity moment of a Schwartz equilibrium is itself (a unit constant times) the value of a Schwartz
function, hence bounded by its own `(0,0)` seminorm — Mathlib's `SchwartzMap.norm_le_seminorm`. The
retained order `N` enters only in the *constant*: the bound is uniform in `γ` because the retained
range `MultiIndex.multiIndexLeDeg d N` is finite, and finitely many bounds are summed.

## Interval and regime

No time variable, no `ε`, no radius, no smallness. Every dimension `d`, every retained order `N`,
every multi-index with `|γ| ≤ N`, every lattice mode, every velocity frequency. Global on `ℝ^d`.

## Source

Register entry `_formalization/deferrals.yaml#MATH-R9-equilibrium-higher-moments`, read with locked
semantic decision 10 of `_formalization/main_theorem_repairs_handoff.md`. No labelled source
statement: these are the two hypotheses `cleanLD.tex` `thm:MV` leaves implicit in "the equilibrium
is Schwartz-class".
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff FourierTransform

variable {d : ℕ}

/-! ## `hf0line`: the one-step naming identity along a velocity coordinate line -/

/-- **The one-step naming identity in line form, at any smooth velocity profile.**

    d/dr [ f0 γ m (ξ + r·e_i) ]|_{r=τ} = i · f0 (γ + e_i) m (ξ + τ·e_i) ,

for `f0 = Limit.momentFamilyOfProfile G` with `G` smooth. This is `hf0line`'s exact shape on
`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`.

Interval and regime: no time variable; every `γ`, every coordinate `i`, every mode `m`, every
velocity frequency `ξ` and every `τ ∈ ℝ`. -/
theorem hasDerivAt_momentFamilyOfProfile_line {G : X d → ℂ} (hG : ContDiff ℝ ∞ G)
    (gam : Fin d → ℕ) (i : Fin d) (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ) :
    HasDerivAt
      (fun r : ℝ => momentFamilyOfProfile G gam mm (xi + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * momentFamilyOfProfile G (gam + Pi.single i 1) mm
        (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau := by
  classical
  by_cases hmm : mm = 0
  · subst hmm
    -- The velocity line, read on the sup-normed chart: the two carriers are the same vector
    -- space with two norms, so the transport is definitional.
    have hline : ∀ r : ℝ, euclideanToX (xi + r • EuclideanSpace.single i (1 : ℝ))
        = euclideanToX xi + r • (Pi.single i (1 : ℝ) : X d) := fun _ => rfl
    have hLderiv : HasDerivAt (fun r : ℝ => euclideanToX xi + r • (Pi.single i (1 : ℝ) : X d))
        (Pi.single i (1 : ℝ) : X d) tau := by
      have h1 : HasDerivAt (fun r : ℝ => r • (Pi.single i (1 : ℝ) : X d))
          (Pi.single i (1 : ℝ) : X d) tau := by
        simpa using (hasDerivAt_id tau).smul_const (Pi.single i (1 : ℝ) : X d)
      exact h1.const_add (euclideanToX xi)
    have hHcd : ContDiff ℝ ∞ (iteratedCoordDerivX gam G) := contDiff_iteratedCoordDerivX gam hG
    have hfd : HasFDerivAt (iteratedCoordDerivX gam G)
        (fderiv ℝ (iteratedCoordDerivX gam G)
          (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)))
        (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)) :=
      (hHcd.differentiable (by simp) _).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt tau hLderiv
    -- One coordinate derivative raises the multi-index by `e_i`.
    have hval : fderiv ℝ (iteratedCoordDerivX gam G)
          (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)) (Pi.single i (1 : ℝ))
        = iteratedCoordDerivX (gam + Pi.single i 1) G
            (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)) := by
      rw [iteratedCoordDerivX_add_single gam i hG, coordDerivX_def]
    rw [hval] at hcomp
    have hmul := hcomp.const_mul ((-Complex.I) ^ (∑ j, gam j))
    -- Both sides of the goal, with the mode cutoff evaluated.
    have hfun : (fun r : ℝ =>
          momentFamilyOfProfile G gam 0 (xi + r • EuclideanSpace.single i (1 : ℝ)))
        = fun r : ℝ => (-Complex.I) ^ (∑ j, gam j)
            * iteratedCoordDerivX gam G (euclideanToX xi + r • (Pi.single i (1 : ℝ) : X d)) := by
      funext r
      have h := congrFun (momentFamilyOfProfile_zero_comp G gam)
        (euclideanToX (xi + r • EuclideanSpace.single i (1 : ℝ)))
      rw [xToEuclidean_euclideanToX] at h
      rw [h, hline r]
    have hunit : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hrhs : Complex.I * momentFamilyOfProfile G (gam + Pi.single i 1) 0
          (xi + tau • EuclideanSpace.single i (1 : ℝ))
        = (-Complex.I) ^ (∑ j, gam j)
            * iteratedCoordDerivX (gam + Pi.single i 1) G
              (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)) := by
      have h := congrFun (momentFamilyOfProfile_zero_comp G (gam + Pi.single i 1))
        (euclideanToX (xi + tau • EuclideanSpace.single i (1 : ℝ)))
      rw [xToEuclidean_euclideanToX] at h
      rw [h, hline tau, sum_add_single gam i, pow_succ]
      set w : ℂ := iteratedCoordDerivX (gam + Pi.single i 1) G
        (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)) with hw
      calc Complex.I * ((-Complex.I) ^ (∑ j, gam j) * -Complex.I * w)
          = (Complex.I * -Complex.I) * ((-Complex.I) ^ (∑ j, gam j) * w) := by ring
        _ = (-Complex.I) ^ (∑ j, gam j) * w := by rw [hunit, one_mul]
    rw [hfun, hrhs]
    exact hmul
  · have hzero : ∀ eta : EuclideanSpace ℝ (Fin d),
        momentFamilyOfProfile G gam mm eta = 0 :=
      fun eta => momentFamilyOfProfile_of_ne G gam hmm eta
    rw [momentFamilyOfProfile_of_ne G (gam + Pi.single i 1) hmm
      (xi + tau • EuclideanSpace.single i (1 : ℝ)), mul_zero]
    simp only [hzero]
    exact hasDerivAt_const tau (0 : ℂ)

/-- **`hf0line` at the Schwartz-class equilibrium** — `hasDerivAt_momentFamilyOfProfile_line` at
`Limit.analyticMomentFamilyOfSchwartz`, whose profile is smooth because the Fourier transform of a
Schwartz function is Schwartz (`Limit.contDiff_schwartzProfile`). -/
theorem hasDerivAt_analyticMomentFamilyOfSchwartz_line
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (gam : Fin d → ℕ) (i : Fin d)
    (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ) :
    HasDerivAt
      (fun r : ℝ =>
        analyticMomentFamilyOfSchwartz f0 gam mm (xi + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * analyticMomentFamilyOfSchwartz f0 (gam + Pi.single i 1) mm
        (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau :=
  hasDerivAt_momentFamilyOfProfile_line (contDiff_schwartzProfile f0) gam i mm xi tau

/-! ## `hf0bd`: every velocity moment of a Schwartz equilibrium is a Schwartz function -/

/-- **The zero-mode fibre of the Schwartz family is a Schwartz function**, up to the unit constant
`(−i)^{|γ|}`: `EquilibriumBridge/SchwartzMoments.lean`'s `Limit.iteratedCoordDerivE_fourier` read on
the chart. This is the sentence that makes `hf0bd` free. -/
theorem analyticMomentFamilyOfSchwartz_zero_eq_fourier_momentSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (gam : Fin d → ℕ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    analyticMomentFamilyOfSchwartz f0 gam 0 eta
      = (-Complex.I) ^ (∑ i, gam i)
          * (𝓕 (momentSchwartz gam f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) eta := by
  have hcd : ContDiff ℝ ∞ (schwartzProfile f0) := contDiff_schwartzProfile f0
  have hprof : (fun xii : EuclideanSpace ℝ (Fin d) => schwartzProfile f0 (euclideanToX xii))
      = 𝓕 (f0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
    funext xii
    rw [schwartzProfile_apply, xToEuclidean_euclideanToX]
  have hzc := congrFun (momentFamilyOfProfile_zero_comp (schwartzProfile f0) gam)
    (euclideanToX eta)
  rw [xToEuclidean_euclideanToX] at hzc
  rw [analyticMomentFamilyOfSchwartz, hzc,
    congrFun (iteratedCoordDerivX_eq_E gam
      (CoordSobolev.contDiff_nat_of_infty hcd (∑ i, gam i)) le_rfl) (euclideanToX eta),
    xToEuclidean_euclideanToX, hprof, iteratedCoordDerivE_fourier gam f0]

/-- **The sup bound at one multi-index**, by Mathlib's `SchwartzMap.norm_le_seminorm`. -/
theorem norm_analyticMomentFamilyOfSchwartz_le_seminorm
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (gam : Fin d → ℕ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖analyticMomentFamilyOfSchwartz f0 gam 0 eta‖
      ≤ SchwartzMap.seminorm ℝ 0 0
          (𝓕 (momentSchwartz gam f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) := by
  rw [analyticMomentFamilyOfSchwartz_zero_eq_fourier_momentSchwartz, norm_mul, norm_pow, norm_neg,
    Complex.norm_I, one_pow, one_mul]
  exact SchwartzMap.norm_le_seminorm ℝ _ eta

/-- **`hf0bd`'s constant at retained order `N`**: the sum, over the retained multi-indices, of the
`(0,0)` Schwartz seminorm of the transformed moment. A sum rather than a supremum so that no
nonemptiness side condition is ever needed. -/
noncomputable def schwartzMomentSupConst (N : ℕ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : ℝ :=
  ∑ beta ∈ multiIndexLeDeg d N,
    SchwartzMap.seminorm ℝ 0 0
      (𝓕 (momentSchwartz beta f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)

/-- The constant is nonnegative: every summand is a seminorm value. -/
theorem schwartzMomentSupConst_nonneg (N : ℕ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    0 ≤ schwartzMomentSupConst N f0 :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

/-- **`hf0bd` at the Schwartz-class equilibrium** — a single constant bounding every retained
velocity moment at every velocity frequency, in exactly the shape
`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` consumes.

Interval and regime: no time variable; every `γ` with `|γ| ≤ N`, every velocity frequency, the zero
mode (which is the only mode the hypothesis reads). -/
theorem norm_analyticMomentFamilyOfSchwartz_le (N : ℕ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (gam : Fin d → ℕ)
    (hgam : (∑ x, gam x) ≤ N) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖analyticMomentFamilyOfSchwartz f0 gam 0 eta‖ ≤ schwartzMomentSupConst N f0 := by
  refine (norm_analyticMomentFamilyOfSchwartz_le_seminorm f0 gam eta).trans ?_
  refine Finset.single_le_sum
    (f := fun beta : Fin d → ℕ => SchwartzMap.seminorm ℝ 0 0
      (𝓕 (momentSchwartz beta f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ))
    (fun _ _ => apply_nonneg _ _) (mem_multiIndexLeDeg.mpr hgam)

end Limit

end LandauDamping
