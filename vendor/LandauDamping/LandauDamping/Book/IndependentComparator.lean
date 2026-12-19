import LandauDamping.Book.Independent.Statement
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density

/-!
# R10 Stage 2 — the comparator, and the convention audit it rests on

**R12 update (2026-09-14):** the full clause-level theorem is now
`LandauDamping.Limit.thm_MV_public_implies_independent` in
`Book/PublicAssembly/IndependentTheorem.lean`. It proves the corrected independent statement
from its public assumptions, including physical class membership and exact-size scattering.
The R10 discussion below records the historical convention audit and its then-open obligations;
this module remains the convention layer and does not import the downstream theorem.

`Book/Independent/Statement.lean` restates `cleanLD.tex`'s `thm:MV` in Mathlib primitives with no
project import at all. This module is the only place where that vocabulary and this project's own
vocabulary meet. Its first and most important job — blueprint Stage 2 item 5 — is to **verify,
rather than assume, that the two spell the same Fourier multiplier**.

It imports the two `PhysicalPDE` modules that carry this project's Fourier conventions and
deliberately **not** `Book/PublicAssembly.lean`: the convention audit below is about the two
*vocabularies*, not about the assembly theorem, and keeping the dependency off means an audit
failure here cannot be mistaken for an assembly failure (or hidden by one). The clause-level
comparator, when it becomes provable, is what will need that import — see the disclosure below.

## The audit, and its one real finding

`thm:MV`'s three weighted displays are norms of `e^{λ⟨∇⟩^s}`. That operator is
convention-independent as an operator — it is `exp(λ(1−Δ)^{s/2})` — but its *symbol* is not: it
depends on which frequency variable the transform produces. Four conventions are in play, and
three of them agree.

1. **Position.** `PeriodicSynthesis.fourierMode k x = (2π)^{-d/2}e^{ik·x}` on the `2π`-periodic
   box, so `∇_x ↦ ik` and the symbol of `⟨∇_x⟩` is `⟨k⟩` with **no `2π`**. The independent
   `IndepMV.posChar` is the same character up to that normalisation
   (`IndepMV.posChar_eq_fourierMode`), and the normalisation is a constant, absorbed by `δ₀/ε_*/C`
   (`Weights.lean` docstring).
2. **Velocity, this project.** `Limit.velocityMode η v = e^{i⟪η,v⟫}`, so `∇_v ↦ iη` and the symbol
   of `⟨∇_v⟩` is `⟨η⟩`, again with **no `2π`**. `IndepMV.velChar` is literally the same function
   (`IndepMV.velChar_eq_velocityMode`, `rfl`).
3. **The bracket and the weight.** Consequently `IndepMV.bracket = CylinderFourier.mixedBracket`
   (`IndepMV.bracket_eq_mixedBracket`) and
   `IndepMV.gevWeight λ s = CylinderFourier.sobolevGevreyWeight 0 λ s`
   (`IndepMV.gevWeight_eq_sobolevGevreyWeight`). The two developments write the *same* multiplier.
   These two identities are the licence to compare any weighted display of this project with the
   independent one.
4. **Mathlib's own `𝓕`, and this is where the `2π` is.** `Real.FourierTransform.fourier` is
   `𝓕g(w) = ∫ g(v)e^{-2πi⟪v,w⟫}dv`. Its frequency variable is **not** the `η` of (2):

       𝓕 (velocitySynthesis g) w = g (2π · w)          (`IndepMV.fourier_velocitySynthesis`)

   proved here from the landed inversion theorem
   `Limit.integral_velocitySynthesis_mul_conjMode`, not asserted. So an independent statement
   phrased on `𝓕`'s frequency must read the Gevrey weight at `2π·w`, i.e. at the symbol
   `(1 + |k|² + 4π²‖w‖²)^{s/2}`.

**That factor is not absorbable and the slip is not harmless.**
`IndepMV.gevWeight_two_pi_ne` exhibits it: in dimension `1`, at the zero spatial mode and the unit
velocity frequency, `exp(⟨2π·w⟩)` and `exp(⟨w⟩)` are different real numbers — `e^{√(1+4π²)}`
against `e^{√2}`. The discrepancy grows without bound in the frequency, and it is **anisotropic**:
present in the velocity slot by (4), absent in the position slot by (1), so no rescaling of the
frequency variable repairs both at once. Had the independent statement been written on `𝓕`'s
frequency with a `2π`-free bracket, the comparator would have been comparing two different
theorems while typechecking perfectly. This is the surprise the blueprint budgets for, and it is
real.

## A second convention difference, recorded rather than repaired

`cleanLD.tex` defines the field as `E_f = ∇W ∗ (ρ − n₀)`, i.e. coefficientwise
`Ê_j(k) = i k_j Ŵ(k) ρ̂(k)`, which is what `IndepMV.IsClassicalVlasovSolution` writes and what
`Limit.texFieldCoeff` names. This project's `Limit.bareFieldCoeff` carries the **opposite sign**:
`Limit.texFieldCoeff_neg` is the landed statement that `bareFieldCoeff W = texFieldCoeff (−W)`.
Nothing needs repairing — `thm:MV`'s only hypothesis on `W` is the *modulus* bound
`|Ŵ(k)| ≤ C_w|k|^{-2}`, which `−W` satisfies exactly when `W` does, and average-zero is likewise
sign-blind — but a comparator must instantiate the independent statement at `−W`, not at `W`, and
that is recorded here so no later reader has to rediscover it.

## What the comparator proves, and what it cannot yet

Proved here: the convention audit above, in full, and
`IndepMV.indep_field_display_eq` — that the independent statement's field display
`IndepMV.fieldGevNormVec` and this project's own characteristic-line field quantity are the *same
number* on the same coefficients, which is the bridge every field-clause comparator needs.

**Not proved, and disclosed rather than sketched:** the clause-level comparator
`thm_MV_public ⟹ IndepMV.MVStatement`. The obstruction is not the conventions — they are settled
above — but that `IndepMV.MVConclusion` quantifies over a **single** `F` satisfying all four
clauses, and this project's four clauses live at three different carriers that are not yet known
to be the same object: existence and the initial trace at the `ε`-limit
(`Limit.EpsilonLimitEquationSetup.classicalSolution`, `Book/PublicAssembly/Existence.lean`), the
field bound at the `ε`-**regularized** solution
(`Limit.ptwise_density_and_field_bound_of_classes`), and the scattering rate at an unconstructed
`Limit.ScatteringData` (`MATH-R6-scatteringdata-unconstructed`). Uniqueness is open outright
(`MATH-R9-limit-class-membership`). Writing a comparator that pretended otherwise would be
theorem drift; the honest statement of where R10 stands is
`Book/PublicAssembly.lean`'s disclosure block plus this paragraph.

## Import check (blueprint Stage 2 item 4)

`Book/Independent/Weights.lean` imports `Mathlib` and nothing else;
`Book/Independent/Statement.lean` imports only `Book/Independent/Weights.lean`. Neither
transitively reaches `LandauDamping.Limit`, `LandauDamping.Gevrey`, `LandauDamping.Base` or
`AnalysisBase`. **This** file is the first to import both sides, which is what makes it the
comparator.

## Main declarations

* `IndepMV.freqNorm_eq_latticeNorm`, `IndepMV.bracket_eq_mixedBracket`,
  `IndepMV.gevWeight_eq_sobolevGevreyWeight` — the multiplier is the same object.
* `IndepMV.velChar_eq_velocityMode`, `IndepMV.posChar_eq_fourierMode` — the characters agree.
* `IndepMV.fourier_velocitySynthesis` — **the `2π`**: Mathlib's `𝓕`-frequency is `1/(2π)` times
  this project's velocity frequency.
* `IndepMV.gevWeight_two_pi_ne` — the worked example showing the factor is not harmless.
* `IndepMV.indep_field_display_eq` — the independent field display equals the project's.
-/

namespace LandauDamping

namespace IndepMV

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

open scoped FourierTransform RealInnerProductSpace

variable {d : ℕ}

/-! ## The multiplier is the same object -/

/-- `|k|` means the same thing on both sides. -/
theorem freqNorm_eq_latticeNorm (k : Fin d → ℤ) : freqNorm k = latticeNorm k := by
  simp only [freqNorm, freqSq, latticeNorm_eq_sqrt_sum]

/-- **The mixed Japanese bracket is the same function.** Both are
`(1 + |k|² + ‖η‖²)^{1/2}` with `|k|` the `ℓ²` length of the integer frequency and `‖η‖` the
Euclidean length of the velocity frequency — no `2π` on either side. -/
theorem bracket_eq_mixedBracket (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) :
    bracket k eta = mixedBracket k eta := by
  simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]

/-- **The Gevrey multiplier is the same function**: the independent `e^{λ⟨k,η⟩^s}` is this
project's `sobolevGevreyWeight` at Sobolev order `0`. This is the identity that licenses comparing
any of `thm:MV`'s weighted displays across the two developments. -/
theorem gevWeight_eq_sobolevGevreyWeight (lam s : ℝ) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    gevWeight lam s k eta = sobolevGevreyWeight (0 : ℝ) lam s k eta := by
  simp only [gevWeight, sobolevGevreyWeight, Real.rpow_zero, one_mul, bracket_eq_mixedBracket]

/-! ## The characters agree -/

/-- The velocity characters are literally the same function: exponent `i⟪η,v⟫`, no `2π`. -/
theorem velChar_eq_velocityMode (eta v : EuclideanSpace ℝ (Fin d)) :
    velChar eta v = Limit.velocityMode eta v := rfl

/-- The position characters agree up to the box normalisation `(2π)^{-d/2}`, which is a constant
and therefore absorbed by `δ₀`, `ε_*` and `C`. **The exponent is `i k·x` on both sides** — the box
has period `2π`, so `⟨∇_x⟩` has the symbol `⟨k⟩` with no `2π`. -/
theorem posChar_eq_fourierMode (k : Fin d → ℤ) (x : X d) :
    fourierMode k x = (fourierModeNormalization d : ℂ) * posChar k x := by
  simp only [fourierMode_def, posChar, mixedIntRealDot_def]

/-! ## The `2π`: Mathlib's Fourier frequency is not this project's

This is blueprint Stage 2 item 5, and it is the one place the two conventions genuinely differ. -/

/-- **The convention pin, proved.** For the velocity synthesis
`(𝒮g)(v) = (2π)^{-d}∫ g(η)e^{i⟪η,v⟫}dη` of this repository, Mathlib's Fourier transform recovers
`g` **at the dilated frequency**:

    𝓕 (𝒮 g) w = g (2π · w) .

Equivalently: this project's velocity frequency variable `η` and Mathlib's `𝓕`-frequency `w` are
related by `η = 2π·w`. The hypotheses are those of the landed inversion theorem
`Limit.integral_velocitySynthesis_mul_conjMode`.

Consequence for any Mathlib-only restatement of `thm:MV`: a Gevrey weight written on `𝓕`'s
frequency must read `exp(λ(1+|k|²+4π²‖w‖²)^{s/2})`, not `exp(λ(1+|k|²+‖w‖²)^{s/2})`. See
`gevWeight_two_pi_ne` for why that is not a harmless constant. -/
theorem fourier_velocitySynthesis {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : Continuous g) (hint : Integrable g volume)
    (hsyn : Integrable (Limit.velocitySynthesis g) volume)
    (w : EuclideanSpace ℝ (Fin d)) :
    𝓕 (Limit.velocitySynthesis g) w = g ((2 * Real.pi) • w) := by
  rw [← Limit.integral_velocitySynthesis_mul_conjMode hcont hint hsyn ((2 * Real.pi) • w),
    Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hinner : (⟪(2 * Real.pi) • w, v⟫ : ℝ) = 2 * Real.pi * (⟪v, w⟫ : ℝ) := by
    rw [real_inner_smul_left, real_inner_comm]
  have hexp : Complex.exp (((-2 * Real.pi * (⟪v, w⟫ : ℝ) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (-(Complex.I * ((⟪(2 * Real.pi) • w, v⟫ : ℝ) : ℂ))) := by
    rw [hinner]
    congr 1
    push_cast
    ring
  simp only [smul_eq_mul, hexp]
  exact mul_comm _ _

/-- **The `2π` is not absorbable — a worked example.**

In dimension `1`, at the zero spatial mode `k = 0`, the unit velocity frequency
`w = e₀` and parameters `λ = s = 1`, the Gevrey multiplier read at this project's frequency
`η = 2π·w` and at Mathlib's frequency `w` are *different real numbers*:

    e^{√(1+4π²)}  ≠  e^{√2} .

Stated as an inequality rather than a numeric comparison so that nothing depends on a decimal
expansion: the brackets are `√(1+4π²)` and `√2`, and `2 < 1 + 4π²`. Both slots of the mixed
bracket are affected in the same way, and the position slot is *not* (`posChar_eq_fourierMode`),
so no global rescaling of the frequency variable can repair a statement that gets this wrong. -/
theorem gevWeight_two_pi_ne :
    gevWeight 1 1 (0 : Fin 1 → ℤ) ((2 * Real.pi) • (EuclideanSpace.single 0 (1 : ℝ)))
      ≠ gevWeight 1 1 (0 : Fin 1 → ℤ) (EuclideanSpace.single 0 (1 : ℝ)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hw : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    simp
  have hw2 : ‖((2 * Real.pi) • (EuclideanSpace.single 0 (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 1))‖ = 2 * Real.pi := by
    rw [norm_smul, hw, Real.norm_eq_abs, mul_one, abs_of_pos (by linarith)]
  have hfreq : freqSq (0 : Fin 1 → ℤ) = 0 := by
    simp [freqSq]
  have hlt : bracket (0 : Fin 1 → ℤ) (EuclideanSpace.single 0 (1 : ℝ))
      < bracket (0 : Fin 1 → ℤ) ((2 * Real.pi) • (EuclideanSpace.single 0 (1 : ℝ))) := by
    rw [bracket, bracket, hfreq, hw, hw2]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    nlinarith
  intro hEq
  simp only [gevWeight, Real.exp_eq_exp, one_mul, Real.rpow_one] at hEq
  exact absurd hEq (ne_of_gt hlt)

/-! ## The field display is the same number

The independent statement's field norm and this project's characteristic-line field quantity are
built from the same weight at the same shifted frequency, so they agree term by term. -/

/-- The shifted frequency of the characteristic-line weight is the same on both sides:
`⟨k, t·k⟩` with `k` read as a Euclidean vector. -/
theorem freqVec_eq_latticeToEuclidean (k : Fin d → ℤ) :
    freqVec k = latticeToEuclidean k := rfl

/-- **The independent field display equals the project's.** Both are

    ( ∑_{k ∈ ℤ^d} ∑_j (e^{λ⟨k,tk⟩^s}·|Ê_j(k)|)² )^{1/2} ,

with `⟨k,tk⟩` the project's `mixedBracket k (t • latticeToEuclidean k)` — the operator
`⟨∇_x, t∇_x⟩` of `thm:MV`'s field display. Stated on the summand so that it holds whether or not
the family is summable. -/
theorem indep_field_display_eq (lam s t : ℝ) (E : (Fin d → ℤ) → Fin d → ℂ) (k : Fin d → ℤ) :
    ∑ j : Fin d, (gevWeight lam s k (t • freqVec k) * ‖E k j‖) ^ 2
      = ∑ j : Fin d,
          (Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖E k j‖) ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gevWeight, bracket_eq_mixedBracket, freqVec_eq_latticeToEuclidean]

end IndepMV

end LandauDamping
