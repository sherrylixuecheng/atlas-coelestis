import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsClass
import LandauDamping.Limit.EpsilonLimit.HkmClass.Shift

/-!
# R9 — differentiating `eq:unreg-profile`'s right-hand side in the velocity frequency

`MATH-R9-limit-class-membership` item (c) asks for `UnregProfileSolution.heqn` at the `ε` limit at
**every** retained moment, not only at `α = 0`.  With the naming identity of `HkmClass/Naming.lean`
in hand the per-moment equations are no longer independent data — they are the `α = 0` equation
differentiated `α` times in `η` — and this module supplies the half of that differentiation that is
about the *right-hand side*: one velocity-frequency derivative of `unregProfileRhs … β` is
`i · unregProfileRhs … (β + e_i)`.

## Why this is not free, and what discharges it

The quadratic term is a shear product, i.e. an **infinite lattice sum**, and
`MATH-P10-shear-momentderiv` records that `∂_η^α` past that sum is a genuine analytic license
(`hcomm`), not a rewriting step: Mathlib's series-differentiation theorems need a summable majorant
for the *derivative* series, and on the divergent branch a `tsum` is the junk value `0` while the
derivative identity fails.

Here the majorant exists, and this module is the first place in the tree where it is exhibited
rather than assumed.  The two inputs are:

* `hEsum` — the field coefficient is `ℓ¹` on the lattice.  At the `ε` limit this is the Gevrey
  bound on the zeroth moment read at the on-line point `(ℓ, tℓ)`
  (`norm_bareFieldCoeff_le_of_gevrey`, then `summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`).
* `hAbd` — a single sup bound on the retained moments, uniform in the lattice mode and the velocity
  frequency.  The landed Gevrey bound `norm_limitMomentRep_gevrey_le` gives it with the exponential
  discarded.

Those two together dominate the whole derivative series, because the streaming symbol
`i(η − t·k)_j` that the `ℓ`-th summand carries is **`ℓ`-independent** (`Nonlinear.dtSymbol_shift`)
and so contributes a constant on any bounded set of `η`.  That is the whole mechanism, and it is
why the differentiation is legitimate at every order the moment budget reaches.

## One direction at a time

Everything below is stated as a **one-dimensional** derivative along the line
`r ↦ η + r·e_i`, not as a Fréchet derivative on the velocity fibre.  That is deliberate: the
consumer (`HkmClass/EquationDeriv.lean`) differentiates the equation one coordinate at a time and
never needs the assembled operator, and the one-dimensional form keeps the `tsum` bookkeeping
scalar — `tsum_mul_left` rather than `ContinuousLinearMap.smulRightL.map_tsum`.

Interval and regime: every real time `t`, every lattice mode, every velocity frequency, every
retained index `β` with `|β| < N`.  No horizon and no positivity of `t` is used; the hypotheses are
about the family, not about a solution.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

noncomputable section

variable {d : ℕ}

/-! ## Multi-index bookkeeping for the one-step shift -/

/-- Adding and then removing the same coordinate is the identity on multi-indices — **no**
truncation hazard, because the coordinate was just incremented. -/
theorem multiIndex_add_single_sub_single (β : Fin d → ℕ) (i : Fin d) :
    β + Pi.single i 1 - Pi.single i 1 = β := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split <;> omega

/-- Removing a coordinate and adding another commutes **provided the removed coordinate is
present**.  At `β j = 0` the two sides genuinely differ (`0 - 1 + 1 = 1 ≠ 0`), which is why every
use below pairs this with the vanishing coefficient `β j`. -/
theorem multiIndex_sub_single_add_single {β : Fin d → ℕ} {j : Fin d} (h : β j ≠ 0) (i : Fin d) :
    β - Pi.single j 1 + Pi.single i 1 = β + Pi.single i 1 - Pi.single j 1 := by
  classical
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  by_cases h1 : x = j
  · subst h1
    split_ifs <;> omega
  · rw [if_neg h1]
    split_ifs <;> omega

/-- Removing a **present** coordinate and putting it back is the identity. -/
theorem multiIndex_sub_single_add_single_self {β : Fin d → ℕ} {i : Fin d} (hi : β i ≠ 0) :
    β - Pi.single i 1 + Pi.single i 1 = β := by
  classical
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  by_cases h1 : x = i
  · subst h1
    split_ifs <;> omega
  · rw [if_neg h1]
    omega

/-- The value of a multi-index at any coordinate is at most its order. -/
theorem multiIndex_apply_le_sum (β : Fin d → ℕ) (j : Fin d) : β j ≤ ∑ i, β i :=
  Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-! ## The line through a velocity frequency -/

/-- The `i`-th coordinate line through `ξ`, as it appears in every statement below. -/
theorem euclidean_single_apply (i j : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then (1 : ℝ) else 0 := by
  simp [PiLp.single_apply]

/-- The streaming symbol is **affine** along a coordinate line: its slope is `i` in the matching
coordinate and `0` otherwise. -/
theorem hasDerivAt_dtSymbol_line (t : ℝ) (m : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (τ : ℝ) :
    HasDerivAt
      (fun r : ℝ => Nonlinear.dtSymbol t m (ξ + r • EuclideanSpace.single i (1 : ℝ)) j)
      (Complex.I * (if j = i then (1 : ℂ) else 0)) τ := by
  have hcast : ((if j = i then (1 : ℝ) else 0 : ℝ) : ℂ) = if j = i then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [← hcast]
  have hfun : (fun r : ℝ => Nonlinear.dtSymbol t m (ξ + r • EuclideanSpace.single i (1 : ℝ)) j)
      = fun r : ℝ => Complex.I *
          ((((ξ - t • latticeToEuclidean m) j : ℝ)
            + r * (if j = i then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    funext r
    rw [Nonlinear.dtSymbol_apply]
    congr 2
    have hcoord : (ξ + r • EuclideanSpace.single i (1 : ℝ) - t • latticeToEuclidean m) j
        = (ξ - t • latticeToEuclidean m) j + r * (if j = i then (1 : ℝ) else 0) := by
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        euclidean_single_apply]
      ring
    rw [hcoord]
  rw [hfun]
  have hbase : HasDerivAt
      (fun r : ℝ => (((ξ - t • latticeToEuclidean m) j : ℝ)
        + r * (if j = i then (1 : ℝ) else 0) : ℝ))
      (if j = i then (1 : ℝ) else 0) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (if j = i then (1 : ℝ) else 0)).const_add
      ((ξ - t • latticeToEuclidean m) j)
  exact (hbase.ofReal_comp).const_mul Complex.I

/-! ## The streaming bracket, one coordinate at a time -/

/-- **The algebraic core of one `η`-derivative of `dtMoment`.**

Leibniz at the affine factor produces three terms; `M4`'s own two-term shape at the shifted index
`β + e_i` absorbs all three, with the coefficient `(β + e_i)_j = β_j + δ_{ij}` splitting exactly
along the split.  The `β_j = 0` failure of `multiIndex_sub_single_add_single` is discharged by the
vanishing coefficient, never by the index identity. -/
theorem dtMoment_step_identity {t : ℝ} {A : (Fin d → ℕ) → MixedCoeffField d d}
    (β : Fin d → ℕ) (i j : Fin d) (m : LatticeVec d) (ζ : EuclideanSpace ℝ (Fin d)) :
    Complex.I * (if j = i then (1 : ℂ) else 0) * A β m ζ
        + Nonlinear.dtSymbol t m ζ j * (Complex.I * A (β + Pi.single i 1) m ζ)
        + (β j : ℂ) * (Complex.I * A (β - Pi.single j 1 + Pi.single i 1) m ζ)
      = Complex.I * dtMoment t A (β + Pi.single i 1) j m ζ := by
  classical
  have hcoef : (((β + Pi.single i 1 : Fin d → ℕ) j : ℕ) : ℂ)
      = (β j : ℂ) + (if j = i then (1 : ℂ) else 0) := by
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have hrem : (β j : ℂ) * A (β - Pi.single j 1 + Pi.single i 1) m ζ
      = (β j : ℂ) * A (β + Pi.single i 1 - Pi.single j 1) m ζ := by
    by_cases h : β j = 0
    · rw [h]; simp
    · rw [multiIndex_sub_single_add_single h i]
  have hdelta : (if j = i then (1 : ℂ) else 0) * A β m ζ
      = (if j = i then (1 : ℂ) else 0) * A (β + Pi.single i 1 - Pi.single j 1) m ζ := by
    by_cases h : j = i
    · subst h; rw [multiIndex_add_single_sub_single]
    · rw [if_neg h]; ring
  rw [dtMoment_apply, hcoef]
  rw [show Complex.I * (if j = i then (1 : ℂ) else 0) * A β m ζ
      = Complex.I * ((if j = i then (1 : ℂ) else 0) * A β m ζ) from by ring, hdelta]
  rw [show (β j : ℂ) * (Complex.I * A (β - Pi.single j 1 + Pi.single i 1) m ζ)
      = Complex.I * ((β j : ℂ) * A (β - Pi.single j 1 + Pi.single i 1) m ζ) from by ring, hrem]
  ring

/-- **One velocity-frequency derivative of the streaming bracket names the next one.**

    ∂_{η_i} [ dtMoment t A β j (m, ·) ]  =  i · dtMoment t A (β + e_i) j (m, ·) .

`hAline` is the family's own one-step naming, in the line form; it is the only hypothesis, and no
summability enters — this is a finite Leibniz rule. -/
theorem hasDerivAt_dtMoment_line {N : ℕ} {t : ℝ} {A : (Fin d → ℕ) → MixedCoeffField d d}
    (hAline : ∀ γ : Fin d → ℕ, (∑ i, γ i) < N → ∀ (i' : Fin d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      HasDerivAt (fun r : ℝ => A γ m (ξ + r • EuclideanSpace.single i' (1 : ℝ)))
        (Complex.I * A (γ + Pi.single i' 1) m (ξ + τ • EuclideanSpace.single i' (1 : ℝ))) τ)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) < N) (i j : Fin d) (m : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => dtMoment t A β j m (ξ + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * dtMoment t A (β + Pi.single i 1) j m
        (ξ + τ • EuclideanSpace.single i (1 : ℝ))) τ := by
  classical
  have hsubβ : (∑ x, (β - Pi.single j 1 : Fin d → ℕ) x) < N := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun x _ => ?_) hβ
    exact Nat.sub_le _ _
  have hsym := hasDerivAt_dtSymbol_line t m ξ i j τ
  have hA := hAline β hβ i m ξ τ
  have hAsub := hAline (β - Pi.single j 1) hsubβ i m ξ τ
  have hprod := hsym.mul hA
  have hrem := hAsub.const_mul (β j : ℂ)
  have hsum := hprod.add hrem
  have hfun : (fun r : ℝ => dtMoment t A β j m (ξ + r • EuclideanSpace.single i (1 : ℝ)))
      = fun r : ℝ =>
          Nonlinear.dtSymbol t m (ξ + r • EuclideanSpace.single i (1 : ℝ)) j
              * A β m (ξ + r • EuclideanSpace.single i (1 : ℝ))
            + (β j : ℂ) * A (β - Pi.single j 1) m
                (ξ + r • EuclideanSpace.single i (1 : ℝ)) := by
    funext r; rw [dtMoment_apply]
  rw [hfun, ← dtMoment_step_identity (t := t) (A := A) β i j m
    (ξ + τ • EuclideanSpace.single i (1 : ℝ))]
  exact hsum

/-! ## The background multiplier is the streaming bracket at time zero -/

/-- **`gradVCoeff f⁰ β` *is* `dtMoment 0 f⁰ β`.**

`gradVCoeff` is `i·η_j·f̂⁰_β + β_j·f̂⁰_{β−e_j}` and `dtMoment` is `i(η − t·k)_j·c_β + β_j·c_{β−e_j}`;
at `t = 0` the streaming symbol collapses to `i·η_j` and the two are the same function.  Two
spellings of one bracket is `run_acceleration.md` §1.3's failure — recorded here rather than
repaired, because both names are landed and load-bearing, but every `η`-derivative statement about
the background term below is obtained from the streaming one through this identity rather than
re-proved. -/
theorem gradVCoeff_eq_dtMoment_zero (f0 : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ) :
    gradVCoeff f0 β = dtMoment 0 f0 β := by
  funext j k η
  rw [gradVCoeff_apply, dtMoment_apply, Nonlinear.dtSymbol_apply]
  simp

/-! ## The sheared streaming bracket: the majorant -/

/-- **One summand of the sheared streaming bracket, bounded by the field's `ℓ¹` profile.**

The streaming symbol carried by the `ℓ`-th summand is `ℓ`-**independent**
(`Nonlinear.dtSymbol_shift`: the shift `η − tℓ` at the shifted mode `k − ℓ` sees the outer
frequency `η − tk`), so the whole `ℓ`-dependence of the majorant is `∑_j ‖Ê(ℓ)_j‖`.  That is the
structural reason the derivative series has a summable majorant at all, and hence the reason
`MATH-P10-shear-momentderiv`'s license is dischargeable here. -/
theorem norm_shearTerm_dtMoment_le {N : ℕ} {t CA : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {A : (Fin d → ℕ) → MixedCoeffField d d}
    (hAbd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N → ∀ (m : LatticeVec d)
      (ζ : EuclideanSpace ℝ (Fin d)), ‖A γ m ζ‖ ≤ CA)
    (hCA : 0 ≤ CA) {β : Fin d → ℕ} (hβ : (∑ x, β x) ≤ N) (k l : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖shearTerm t E (dtMoment t A β) k η l‖
      ≤ (∑ j : Fin d, ‖E l j‖)
          * ((‖η - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              + ((∑ x, β x : ℕ) : ℝ)) * CA) := by
  classical
  set Bsym : ℝ := ‖η - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ with hBsym
  set B : ℝ := (Bsym + ((∑ x, β x : ℕ) : ℝ)) * CA with hB
  have hBsym0 : (0 : ℝ) ≤ Bsym := norm_nonneg _
  have hB0 : (0 : ℝ) ≤ B := by
    have h1 : (0 : ℝ) ≤ Bsym + ((∑ x, β x : ℕ) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (∑ x, β x)
      linarith
    exact mul_nonneg h1 hCA
  have hterm : ∀ j : Fin d,
      ‖E l j * dtMoment t A β j (k - l)
          (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖ ≤ ‖E l j‖ * B := by
    intro j
    have hsub : (∑ x, (β - Pi.single j 1 : Fin d → ℕ) x) ≤ N :=
      le_trans (Finset.sum_le_sum fun x _ => Nat.sub_le _ _) hβ
    have hshift : Nonlinear.dtSymbol t (k - l)
        (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) j
          = Nonlinear.dtSymbol t k η j := Nonlinear.dtSymbol_shift t k l η j
    have hsymnorm : ‖Nonlinear.dtSymbol t k η j‖ ≤ Bsym := by
      rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hBsym]
      exact abs_coord_le_norm _ j
    have hcoef : ((β j : ℕ) : ℝ) ≤ (∑ x, β x) :=
      Nat.cast_le.mpr (multiIndex_apply_le_sum β j)
    have hbody : ‖dtMoment t A β j (k - l)
        (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖ ≤ B := by
      rw [dtMoment_apply, hshift]
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖Nonlinear.dtSymbol t k η j
          * A β (k - l) (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖
            ≤ Bsym * CA := by
        rw [norm_mul]
        exact mul_le_mul hsymnorm (hAbd β hβ _ _) (norm_nonneg _) hBsym0
      have h2 : ‖((β j : ℕ) : ℂ)
          * A (β - Pi.single j 1) (k - l)
              (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖
            ≤ ((∑ x, β x : ℕ) : ℝ) * CA := by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul hcoef (hAbd _ hsub _ _) (norm_nonneg _)
          (Nat.cast_nonneg _)
      have hexpand : (Bsym + ((∑ x, β x : ℕ) : ℝ)) * CA
          = Bsym * CA + ((∑ x, β x : ℕ) : ℝ) * CA := by ring
      rw [hB, hexpand]
      linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hbody (norm_nonneg _)
  calc ‖shearTerm t E (dtMoment t A β) k η l‖
      ≤ ∑ j : Fin d, ‖E l j * dtMoment t A β j (k - l)
          (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ‖E l j‖ * B := Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin d, ‖E l j‖) * B := by rw [Finset.sum_mul]

/-! ## Differentiating under the shear sum -/

/-- The coordinate direction has unit length in the Euclidean fibre. -/
theorem norm_euclidean_single_one (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
  simp

/-- **`MATH-P10-shear-momentderiv`'s license, discharged for one coordinate derivative of the
sheared streaming bracket.**

    ∂_{η_i} [ 𝓕[a₀]·𝒟ₜ a |_β ](k, η)  =  i · [ 𝓕[a₀]·𝒟ₜ a |_{β+e_i} ](k, η) ,

with the interchange **proved**, not assumed: `hasDerivAt_tsum_of_isPreconnected` on the bounded
interval `(τ−1, τ+1)` against the majorant `(∑_j ‖Ê(ℓ)_j‖)·B` of `norm_shearTerm_dtMoment_le`.

The register entry's own diagnosis is that nothing weaker than a summable majorant on the
derivative series suffices; the majorant here is the field's `ℓ¹` profile times a constant, and the
constant is finite precisely because the streaming symbol does not depend on the summation
index. -/
theorem hasDerivAt_shearDot_dtMoment_line {N : ℕ} {t CA : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {A : (Fin d → ℕ) → MixedCoeffField d d}
    (hEsum : Summable fun l : LatticeVec d => ∑ j : Fin d, ‖E l j‖) (hCA : 0 ≤ CA)
    (hAbd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N → ∀ (m : LatticeVec d)
      (ζ : EuclideanSpace ℝ (Fin d)), ‖A γ m ζ‖ ≤ CA)
    (hAline : ∀ γ : Fin d → ℕ, (∑ x, γ x) < N → ∀ (i' : Fin d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)) (τ' : ℝ),
      HasDerivAt (fun r : ℝ => A γ m (ξ + r • EuclideanSpace.single i' (1 : ℝ)))
        (Complex.I * A (γ + Pi.single i' 1) m (ξ + τ' • EuclideanSpace.single i' (1 : ℝ))) τ')
    {β : Fin d → ℕ} (hβ : (∑ x, β x) < N) (i : Fin d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => shearDot t E (dtMoment t A β) k
        (η + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * shearDot t E (dtMoment t A (β + Pi.single i 1)) k
        (η + τ • EuclideanSpace.single i (1 : ℝ))) τ := by
  classical
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) with hv
  have hvnorm : ‖v‖ = 1 := by rw [hv]; exact norm_euclidean_single_one i
  set Lk : EuclideanSpace ℝ (Fin d) := latticeToEuclidean k with hLk
  set Bsym : ℝ := ‖η‖ + (|τ| + 1) + |t| * ‖Lk‖ with hBsym
  have hBsym0 : (0 : ℝ) ≤ Bsym := by
    rw [hBsym]
    have h1 : (0 : ℝ) ≤ ‖η‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ |τ| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ |t| * ‖Lk‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    linarith
  set B : ℝ := (Bsym + (((∑ x, β x : ℕ) : ℝ) + 1)) * CA with hB
  set u : LatticeVec d → ℝ := fun l => (∑ j : Fin d, ‖E l j‖) * B with hu'
  have hu : Summable u := hEsum.mul_right B
  set S : Set ℝ := Set.Ioo (τ - 1) (τ + 1) with hS
  have hSopen : IsOpen S := isOpen_Ioo
  have hSconn : IsPreconnected S := (convex_Ioo (τ - 1) (τ + 1)).isPreconnected
  have hτS : τ ∈ S := by rw [hS, Set.mem_Ioo]; constructor <;> linarith
  have hβi : (∑ x, (β + Pi.single i 1 : Fin d → ℕ) x) = (∑ x, β x) + 1 :=
    sum_multiIndex_add_single β i
  have hβiN : (∑ x, (β + Pi.single i 1 : Fin d → ℕ) x) ≤ N := by rw [hβi]; omega
  -- the arguments of the two shear families, along the line
  have harg : ∀ (r : ℝ) (l : LatticeVec d),
      η + r • v - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))
        = (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r • v := by
    intro r l; abel
  -- termwise derivative
  have hderiv : ∀ (l : LatticeVec d) (r : ℝ), r ∈ S →
      HasDerivAt (fun r' : ℝ => shearTerm t E (dtMoment t A β) k (η + r' • v) l)
        (Complex.I * shearTerm t E (dtMoment t A (β + Pi.single i 1)) k (η + r • v) l) r := by
    intro l r _
    have hfun : (fun r' : ℝ => shearTerm t E (dtMoment t A β) k (η + r' • v) l)
        = fun r' : ℝ => ∑ j : Fin d, E l j * dtMoment t A β j (k - l)
            ((η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r' • v) := by
      funext r'
      simp only [shearTerm]
      rw [harg r' l]
    rw [hfun]
    have hterm : ∀ j : Fin d, HasDerivAt
        (fun r' : ℝ => E l j * dtMoment t A β j (k - l)
          ((η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r' • v))
        (E l j * (Complex.I * dtMoment t A (β + Pi.single i 1) j (k - l)
          ((η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r • v))) r :=
      fun j => (hasDerivAt_dtMoment_line hAline hβ i j (k - l)
        (η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) r).const_mul (E l j)
    have hsum : HasDerivAt
        (fun r' : ℝ => ∑ j : Fin d, E l j * dtMoment t A β j (k - l)
          ((η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r' • v))
        (∑ j : Fin d, E l j * (Complex.I * dtMoment t A (β + Pi.single i 1) j (k - l)
          ((η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r • v))) r :=
      HasDerivAt.fun_sum fun j _ => hterm j
    have hval : Complex.I * shearTerm t E (dtMoment t A (β + Pi.single i 1)) k (η + r • v) l
        = ∑ j : Fin d, E l j * (Complex.I * dtMoment t A (β + Pi.single i 1) j (k - l)
            ((η - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) + r • v)) := by
      simp only [shearTerm]
      rw [harg r l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hval]
    exact hsum
  -- the majorant on `S`
  have hbd : ∀ (l : LatticeVec d) (r : ℝ), r ∈ S →
      ‖Complex.I * shearTerm t E (dtMoment t A (β + Pi.single i 1)) k (η + r • v) l‖ ≤ u l := by
    intro l r hr
    rw [norm_mul, Complex.norm_I, one_mul]
    refine le_trans (norm_shearTerm_dtMoment_le hAbd hCA hβiN k l (η + r • v)) ?_
    simp only [hu', hB, hβi]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun j _ => norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ hCA
    have hrabs : |r| ≤ |τ| + 1 := by
      simp only [hS, Set.mem_Ioo] at hr
      rcases abs_cases r with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases τ with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith [hr.1, hr.2]
    have hnorm : ‖η + r • v - t • Lk‖ ≤ Bsym := by
      have h1 : ‖η + r • v - t • Lk‖ ≤ ‖η‖ + ‖r • v‖ + ‖t • Lk‖ := by
        have hs1 := norm_sub_le (η + r • v) (t • Lk)
        have hs2 := norm_add_le η (r • v)
        linarith
      have h2 : ‖r • v‖ = |r| := by rw [norm_smul, hvnorm, Real.norm_eq_abs, mul_one]
      have h3 : ‖t • Lk‖ = |t| * ‖Lk‖ := by rw [norm_smul, Real.norm_eq_abs]
      simp only [hBsym]
      rw [h2, h3] at h1
      linarith
    have hcast : (((∑ x, β x) + 1 : ℕ) : ℝ) = ((∑ x, β x : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hn2 : ‖η + r • v - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ ≤ Bsym := by
      simpa only [hLk] using hnorm
    linarith
  -- summability at the base point
  have hsum0 : Summable fun l : LatticeVec d => shearTerm t E (dtMoment t A β) k (η + τ • v) l := by
    refine Summable.of_norm_bounded (g := fun l : LatticeVec d => (∑ j : Fin d, ‖E l j‖)
      * ((‖η + τ • v - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
          + ((∑ x, β x : ℕ) : ℝ)) * CA)) (hEsum.mul_right _) ?_
    intro l
    exact norm_shearTerm_dtMoment_le hAbd hCA (le_of_lt hβ) k l (η + τ • v)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu hSopen hSconn hderiv hbd hτS hsum0 hτS
  have hR : (∑' l : LatticeVec d,
        Complex.I * shearTerm t E (dtMoment t A (β + Pi.single i 1)) k (η + τ • v) l)
      = Complex.I * shearDot t E (dtMoment t A (β + Pi.single i 1)) k (η + τ • v) := by
    rw [tsum_mul_left]
    rfl
  rw [hR] at hmain
  exact hmain

/-! ## The background term -/

/-- **One coordinate derivative of the background term names the next one.**

The equilibrium is spatially homogeneous, so `shearDot_gradVCoeff_of_homogeneous` collapses the
lattice sum to a **finite** `j`-sum before any differentiation happens: no interchange license is
needed here, only the equilibrium's own one-step naming `hf0line`.  The Leibniz rule is the same
one as for the streaming bracket, reached through `gradVCoeff_eq_dtMoment_zero`. -/
theorem hasDerivAt_shearDot_gradVCoeff_line {N : ℕ} {t : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ ζ : EuclideanSpace ℝ (Fin d), f0 γ m ζ = 0)
    (hf0line : ∀ γ : Fin d → ℕ, (∑ x, γ x) < N → ∀ (i' : Fin d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)) (τ' : ℝ),
      HasDerivAt (fun r : ℝ => f0 γ m (ξ + r • EuclideanSpace.single i' (1 : ℝ)))
        (Complex.I * f0 (γ + Pi.single i' 1) m (ξ + τ' • EuclideanSpace.single i' (1 : ℝ))) τ')
    {β : Fin d → ℕ} (hβ : (∑ x, β x) < N) (i : Fin d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => shearDot t E (gradVCoeff f0 β) k
        (η + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * shearDot t E (gradVCoeff f0 (β + Pi.single i 1)) k
        (η + τ • EuclideanSpace.single i (1 : ℝ))) τ := by
  classical
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) with hv
  set base : EuclideanSpace ℝ (Fin d) :=
    η - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)) with hbase
  have hcollapse : ∀ (γ : Fin d → ℕ) (r : ℝ),
      shearDot t E (gradVCoeff f0 γ) k (η + r • v)
        = ∑ j : Fin d, E k j * dtMoment 0 f0 γ j 0 (base + r • v) := by
    intro γ r
    rw [shearDot_gradVCoeff_of_homogeneous hf0hom t E γ k (η + r • v),
      gradVCoeff_eq_dtMoment_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : η + r • v - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))
        = base + r • v := by rw [hbase]; abel
    rw [harg]
  have hfun : (fun r : ℝ => shearDot t E (gradVCoeff f0 β) k (η + r • v))
      = fun r : ℝ => ∑ j : Fin d, E k j * dtMoment 0 f0 β j 0 (base + r • v) := by
    funext r; exact hcollapse β r
  rw [hfun]
  have hterm : ∀ j : Fin d, HasDerivAt
      (fun r : ℝ => E k j * dtMoment 0 f0 β j 0 (base + r • v))
      (E k j * (Complex.I * dtMoment 0 f0 (β + Pi.single i 1) j 0 (base + τ • v))) τ :=
    fun j => (hasDerivAt_dtMoment_line hf0line hβ i j 0 base τ).const_mul (E k j)
  have hsum : HasDerivAt
      (fun r : ℝ => ∑ j : Fin d, E k j * dtMoment 0 f0 β j 0 (base + r • v))
      (∑ j : Fin d, E k j
        * (Complex.I * dtMoment 0 f0 (β + Pi.single i 1) j 0 (base + τ • v))) τ :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hval : Complex.I * shearDot t E (gradVCoeff f0 (β + Pi.single i 1)) k (η + τ • v)
      = ∑ j : Fin d, E k j
          * (Complex.I * dtMoment 0 f0 (β + Pi.single i 1) j 0 (base + τ • v)) := by
    rw [hcollapse (β + Pi.single i 1) τ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hval]
  exact hsum

/-! ## The whole right-hand side -/

/-- **`eq:unreg-profile`'s right-hand side differentiates to itself at the next moment.**

    ∂_{η_i} [ R[f⁰, a]_β (k, η) ]  =  i · R[f⁰, a]_{β+e_i} (k, η) .

This is the statement that makes the per-moment equations at the `ε` limit *derived* rather than
assumed: with the naming identity in hand, `heqn` at `β + e_i` is `heqn` at `β` differentiated once
in the velocity frequency, and this lemma is the right-hand side half of that differentiation.

Interval and regime: every real time `t`, every lattice mode `k`, every velocity frequency and
every retained `β` with `|β| < N`.  The hypotheses are exactly the two majorants of the module
docstring plus the two families' own one-step naming. -/
theorem hasDerivAt_unregProfileRhs_line {N : ℕ} {t CA : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {A : (Fin d → ℕ) → MixedCoeffField d d}
    (hEsum : Summable fun l : LatticeVec d =>
      ∑ j : Fin d, ‖bareFieldCoeff W (A 0) t l j‖) (hCA : 0 ≤ CA)
    (hAbd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N → ∀ (m : LatticeVec d)
      (ζ : EuclideanSpace ℝ (Fin d)), ‖A γ m ζ‖ ≤ CA)
    (hAline : ∀ γ : Fin d → ℕ, (∑ x, γ x) < N → ∀ (i' : Fin d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)) (τ' : ℝ),
      HasDerivAt (fun r : ℝ => A γ m (ξ + r • EuclideanSpace.single i' (1 : ℝ)))
        (Complex.I * A (γ + Pi.single i' 1) m (ξ + τ' • EuclideanSpace.single i' (1 : ℝ))) τ')
    (hf0hom : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ ζ : EuclideanSpace ℝ (Fin d), f0 γ m ζ = 0)
    (hf0line : ∀ γ : Fin d → ℕ, (∑ x, γ x) < N → ∀ (i' : Fin d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)) (τ' : ℝ),
      HasDerivAt (fun r : ℝ => f0 γ m (ξ + r • EuclideanSpace.single i' (1 : ℝ)))
        (Complex.I * f0 (γ + Pi.single i' 1) m (ξ + τ' • EuclideanSpace.single i' (1 : ℝ))) τ')
    {β : Fin d → ℕ} (hβ : (∑ x, β x) < N) (i : Fin d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => unregProfileRhs W f0 t A β k
        (η + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * unregProfileRhs W f0 t A (β + Pi.single i 1) k
        (η + τ • EuclideanSpace.single i (1 : ℝ))) τ := by
  classical
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) with hv
  have hbg := hasDerivAt_shearDot_gradVCoeff_line (t := t)
    (E := bareFieldCoeff W (A 0) t) hf0hom hf0line hβ i k η τ
  have hquad := hasDerivAt_shearDot_dtMoment_line (t := t)
    (E := bareFieldCoeff W (A 0) t) hEsum hCA hAbd hAline hβ i k η τ
  have hcomb := hbg.neg.sub hquad
  have hfun : (fun r : ℝ => unregProfileRhs W f0 t A β k (η + r • v))
      = fun r : ℝ => -(shearDot t (bareFieldCoeff W (A 0) t) (gradVCoeff f0 β) k (η + r • v))
          - shearDot t (bareFieldCoeff W (A 0) t) (dtMoment t A β) k (η + r • v) := by
    funext r
    rw [unregProfileRhs_apply, unregQuad]
  rw [hfun]
  have hval : Complex.I * unregProfileRhs W f0 t A (β + Pi.single i 1) k (η + τ • v)
      = -(Complex.I * shearDot t (bareFieldCoeff W (A 0) t)
            (gradVCoeff f0 (β + Pi.single i 1)) k (η + τ • v))
        - Complex.I * shearDot t (bareFieldCoeff W (A 0) t)
            (dtMoment t A (β + Pi.single i 1)) k (η + τ • v) := by
    rw [unregProfileRhs_apply, unregQuad]
    ring
  rw [hval]
  exact hcomb

end

end Limit

end LandauDamping
