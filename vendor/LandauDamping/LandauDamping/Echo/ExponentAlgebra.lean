import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities
import LandauDamping.Echo.Defs

/-!
# Exponent algebra and Gevrey adapters (M002-M004)

The `section ExponentAlgebra` threshold algebra, the Gevrey scalar *integral*
adapters (import-form gap A), the general-degree half-line integrability, the
Gevrey exponential *lattice-tail* adapters (gap B), and the non-resonant weighted
lattice-tail helpers.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the lattice magnitude

The source's Euclidean lattice magnitude was `latMag m = √(latticeFreqSq m)` with
`PeriodicBoxIntegrationByParts.latticeFreqSq m = ∑ⱼ (mⱼ : ℝ)²`.  `AnalysisBase` carries
the identical real number as `CylinderFourier.latticeNorm m = ‖latticeToEuclidean m‖`
(`latticeNorm_eq_sqrt_sum`).  Following `Echo/Defs.lean`'s treatment of `rmag`, `latMag`
is kept as a *named abbreviation* of `CylinderFourier.latticeNorm`, so every downstream
statement reads exactly as in the source while the whole norm API is inherited.

Lemma-name map used below:

| source | here |
|---|---|
| `PeriodicBoxIntegrationByParts.latticeFreqSq m` | `CylinderFourier.latticeNorm m ^ 2` |
| `TrilinearShiftConvolution.latticeBracket` | `CylinderFourier.latticeBracket` |
| `TrilinearShiftConvolution.summable_bracket_neg_rpow_lattice`
  | `CylinderFourier.summable_latticeBracket_rpow_neg` |
| `GevreyScalarInequalities.self_le_const_mul_exp_rpow`
  | same name, in `AnalysisBase.FunctionSpaces.GevreyScalarInequalities` |

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/ExponentAlgebra.lean` at TestProject
tag `phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the lattice-magnitude re-typing above;
proofs verbatim except where the `latticeNorm` norm API discharges a coordinate computation.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

section ExponentAlgebra

variable {s a : ℝ}

/-- **(i)** Positivity of the base gap: `0 < s − a`.  Chain `a < (3s−1)/2 ≤ s`,
the second inequality holding because `s ≤ 1`. -/
theorem echo_sub_pos (hs1 : s ≤ 1) (ha' : a < (3 * s - 1) / 2) : 0 < s - a := by
  linarith

/-- **(i)** Upper bound `s − a < 1` (from `0 < a` and `s ≤ 1`, since
`s − a < s ≤ 1`). -/
theorem echo_sub_lt_one (ha : 0 < a) (hs1 : s ≤ 1) : s - a < 1 := by
  linarith

/-- Bookkeeping cancellation `α · (s − a) = 1` (needs `s − a ≠ 0`). -/
theorem echoAlpha_mul_sub (hs1 : s ≤ 1) (ha' : a < (3 * s - 1) / 2) :
    echoAlpha s a * (s - a) = 1 := by
  have hne : s - a ≠ 0 := (echo_sub_pos hs1 ha').ne'
  simp only [echoAlpha]
  field_simp

/-- **(i)** The poly-conversion exponent exceeds `1`: `1 < α`. -/
theorem one_lt_echoAlpha (ha : 0 < a) (hs1 : s ≤ 1) (ha' : a < (3 * s - 1) / 2) :
    1 < echoAlpha s a := by
  have hpos := echo_sub_pos hs1 ha'
  have hlt := echo_sub_lt_one ha hs1
  have hinv := echoAlpha_mul_sub hs1 ha'
  nlinarith [hinv, hpos, hlt]

/-- **(ii)** The regularity threshold `(1−s)·α − 2 ≤ 0`, equivalently
`(1−s)/(s−a) ≤ 2`, i.e. `s ≥ (1+2a)/3` (strict under `a < (3s−1)/2`). -/
theorem echo_threshold_nonpos (hs1 : s ≤ 1) (ha' : a < (3 * s - 1) / 2) :
    (1 - s) * echoAlpha s a - 2 ≤ 0 := by
  have hpos := echo_sub_pos hs1 ha'
  have hne : s - a ≠ 0 := hpos.ne'
  have heq : (1 - s) * echoAlpha s a - 2 = (1 + 2 * a - 3 * s) / (s - a) := by
    simp only [echoAlpha]
    field_simp
    ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le

/-- **(ii)** The `κ`-power carrying the threshold is `≤ 1` for `κ ≥ 1`, since its
exponent is nonpositive. -/
theorem echo_kappa_rpow_le_one {κ : ℝ} (hs1 : s ≤ 1) (ha' : a < (3 * s - 1) / 2)
    (hκ : 1 ≤ κ) : κ ^ ((1 - s) * echoAlpha s a - 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hκ (echo_threshold_nonpos hs1 ha')

/-- **(iii)** `rpow` identity `(1 + a − s)·α = α − 1` (needs `s − a ≠ 0`). -/
theorem echo_rpow_id_exponent (hs1 : s ≤ 1) (ha' : a < (3 * s - 1) / 2) :
    (1 + a - s) * echoAlpha s a = echoAlpha s a - 1 := by
  have hne : s - a ≠ 0 := (echo_sub_pos hs1 ha').ne'
  simp only [echoAlpha]
  field_simp
  ring

end ExponentAlgebra

/-- **(iii)** `rpow` cancellation `t^{β−1}·(n t)^{1−β} = n^{1−β}` for `t, n > 0`
(holds for every real exponent `β`; instantiated with `β = echoAlpha s a`). -/
theorem rpow_shift_cancel {t n β : ℝ} (ht : 0 < t) (hn : 0 < n) :
    t ^ (β - 1) * (n * t) ^ (1 - β) = n ^ (1 - β) := by
  have hexp : (β - 1) + (1 - β) = 0 := by ring
  rw [Real.mul_rpow hn.le ht.le, ← mul_assoc,
    mul_comm (t ^ (β - 1)) (n ^ (1 - β)), mul_assoc, ← Real.rpow_add ht, hexp,
    Real.rpow_zero, mul_one]

/-! ### Gevrey scalar INTEGRAL adapters (M003, import-form gap A)

`GevreyScalarInequalities` supplies the exp-beats-poly bounds only in *pointwise
sup* form (`self_le_const_mul_exp_rpow`, `gevrey_pow_mul_exp_bound`).  The echo
estimates additionally need the *finite integrals* of the Gevrey profiles:

* **(i)** `∫_{[0,∞)} u · exp(-β uˢ) du` (Region D / echo `E0,N`, constant `C_D`);
* **(ii)** `∫_ℝ exp(-β |w|ˢ) dw` (Region M, constant `C_M`).

The load-bearing fact is a base helper: for `β > 0`, `0 < s` and `σ > -1`, the
profile `u ↦ uˢ' · exp(-β uˢ)` (with `σ' = σ` the polynomial weight, `s` the
Gevrey exponent) is integrable on `(0,∞)`.  Because the Gevrey exponent `s` can
be `< 1`, the Mathlib workhorse `integrableOn_rpow_mul_exp_neg_mul_rpow`
(which requires the exponential rpow power `≥ 1`) does **not** apply directly;
we reduce to it by the change of variables `v = uˢ`
(`integrableOn_Ioi_comp_rpow_iff'`), which turns the exponent into `v¹` (power
`= 1`) at the cost of shifting the polynomial weight to
`τ = (σ+1)/s - 1 > -1`.  Everything is kept local to this module (no rebuild of
the broadly-imported `GevreyScalarInequalities`). -/

/-- **Base Gevrey integral adapter (M003).**  For `β > 0`, `0 < s` and `σ > -1`
the profile `u ↦ u^σ · exp(-β·u^s)` is integrable on `(0, ∞)`.  Both powers are
`Real.rpow`.  Proof: change of variables `v = u^s` reduces to the Mathlib
Gamma-type integral `integrableOn_rpow_mul_exp_neg_mul_rpow` at exponential power
`1` and shifted polynomial weight `τ = (σ+1)/s - 1 > -1`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_rpow {β s σ : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hσ : -1 < σ) :
    IntegrableOn (fun u : ℝ => u ^ σ * Real.exp (-β * u ^ s)) (Set.Ioi 0) := by
  have hsne : s ≠ 0 := hs.ne'
  set τ : ℝ := (σ + 1) / s - 1 with hτ_def
  have hτ : -1 < τ := by
    have h1 : 0 < (σ + 1) / s := div_pos (by linarith) hs
    rw [hτ_def]; linarith
  -- Base Gamma-type integral (exponential rpow power `= 1`, weight `τ`).
  have hbase : IntegrableOn (fun v : ℝ => v ^ τ * Real.exp (-β * v ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hτ one_pos hβ
  -- Change of variables `v = u^s`.
  have hstep := (integrableOn_Ioi_comp_rpow_iff'
    (fun v : ℝ => v ^ τ * Real.exp (-β * v ^ (1 : ℝ))) hsne).mpr hbase
  refine hstep.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  simp only [smul_eq_mul]
  rw [Real.rpow_one, ← Real.rpow_mul hu'.le, ← mul_assoc, ← Real.rpow_add hu']
  have hexp : (s - 1) + s * τ = σ := by
    rw [hτ_def]; field_simp; ring
  rw [hexp]

/-- **(i) Region-D integrand is integrable on `[0,∞)`.**  For `β > 0`, `0 < s`
the map `u ↦ u · exp(-β·u^s)` is integrable on `Set.Ici 0`.  Specialization of
`integrableOn_Ioi_rpow_mul_exp_neg_rpow` at `σ = 1` (the `Ici`/`Ioi` endpoint is
null). -/
theorem integrableOn_Ici_id_mul_exp_neg_rpow {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-β * u ^ s)) (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine (integrableOn_Ioi_rpow_mul_exp_neg_rpow hβ hs (σ := 1) (by norm_num)).congr_fun
    (fun _ _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]

/-- **(ii, `Ioi` half) Region-M integrand is integrable on `(0,∞)`.**  For
`β > 0`, `0 < s` the map `w ↦ exp(-β·|w|^s)` is integrable on `Set.Ioi 0`
(there `|w| = w`).  Specialization of the base helper at `σ = 0`. -/
theorem integrableOn_Ioi_exp_neg_rpow_abs {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    IntegrableOn (fun w : ℝ => Real.exp (-β * |w| ^ s)) (Set.Ioi 0) := by
  refine (integrableOn_Ioi_rpow_mul_exp_neg_rpow hβ hs (σ := 0) (by norm_num)).congr_fun
    (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  simp only [Real.rpow_zero, one_mul, abs_of_pos hu']

open Set in
/-- **(ii) Region-M integrand is integrable on `ℝ`.**  For `β > 0`, `0 < s` the
even map `w ↦ exp(-β·|w|^s)` is integrable over the whole line.  The `(-∞,0)`
half is reduced to the `(0,∞)` half by the measure-preserving reflection
`w ↦ -w` (using `|-w| = |w|`), mirroring the Mathlib Gaussian whole-line
argument. -/
theorem integrable_exp_neg_rpow_abs {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    Integrable (fun w : ℝ => Real.exp (-β * |w| ^ s)) := by
  rw [← integrableOn_univ, ← @Iio_union_Ici ℝ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, integrableOn_Ioi_exp_neg_rpow_abs hβ hs⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero, abs_neg]
  exact integrableOn_Ioi_exp_neg_rpow_abs hβ hs

/-- **Region-D constant `C_D`** — the finite value `∫_{[0,∞)} u · exp(-β·u^s) du`. -/
noncomputable def echoConstD (β s : ℝ) : ℝ := ∫ u in Set.Ici (0 : ℝ), u * Real.exp (-β * u ^ s)

/-- **Region-M constant `C_M`** — the finite value `∫_ℝ exp(-β·|w|^s) dw`. -/
noncomputable def echoConstM (β s : ℝ) : ℝ := ∫ w : ℝ, Real.exp (-β * |w| ^ s)

/-- The Region-D constant is nonnegative (nonnegative integrand on `[0,∞)`). -/
theorem echoConstD_nonneg (β s : ℝ) : 0 ≤ echoConstD β s :=
  setIntegral_nonneg measurableSet_Ici
    (fun _ hu => mul_nonneg (Set.mem_Ici.mp hu) (Real.exp_pos _).le)

/-- The Region-M constant is nonnegative (positive integrand). -/
theorem echoConstM_nonneg (β s : ℝ) : 0 ≤ echoConstM β s :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

/-! ### General-degree Gevrey half-line integrability (M011.i)

The landed degree-1 adapter `integrableOn_Ici_id_mul_exp_neg_rpow` supplies only
the weight `u¹`.  The column far-tail estimate (M011.j) needs the
*arbitrary-polynomial-degree* analog `∫_{[0,∞)} uⁿ·exp(-β·uˢ) du < ∞` (degree
`n = b+1`) together with an affine change-of-variables building block.  Both are
kept LOCAL to this module (no rebuild of `GevreyScalarInequalities`), reusing the
base integral adapter `integrableOn_Ioi_rpow_mul_exp_neg_rpow` (the Gevrey
exponent `s` may be `< 1`, so the exp-beats-poly step is already discharged by
that adapter — there is no genuine Mathlib gap, contrary to the M003 escalation
guard, because a *polynomial* weight `σ = n > -1` is exactly its hypothesis). -/

/-- **(M011.i.a) General-degree Region-D integrand is integrable on `[0,∞)`.**
For `β > 0`, `0 < s` and any `n : ℕ` the map `u ↦ uⁿ·exp(-β·uˢ)` is integrable on
`Set.Ici 0`.  Arbitrary-degree analog of `integrableOn_Ici_id_mul_exp_neg_rpow`
(`n = 1`); specialization of `integrableOn_Ioi_rpow_mul_exp_neg_rpow` at the
polynomial weight `σ = n > -1` (the `rpow`/`npow` powers agree on `u > 0` by
`Real.rpow_natCast`, and the `Ici`/`Ioi` endpoint `{0}` is null). -/
theorem integrableOn_Ici_pow_mul_exp_neg_rpow {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-β * u ^ s)) (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hσ : (-1 : ℝ) < (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  refine (integrableOn_Ioi_rpow_mul_exp_neg_rpow hβ hs hσ).congr_fun
    (fun u _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast]

/-- **(M011.i.b) General-degree Region-D constant `C_D(n)`** — the finite value
`∫_{[0,∞)} uⁿ·exp(-β·uˢ) du`.  Definite and finite (the integrand is integrable
by `integrableOn_Ici_pow_mul_exp_neg_rpow`); mirrors `echoConstD` at general
polynomial degree. -/
noncomputable def colPolyExpConst (n : ℕ) (β s : ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : ℝ), u ^ n * Real.exp (-β * u ^ s)

/-- The general-degree Region-D constant is nonnegative (nonnegative integrand on
`[0,∞)`). -/
theorem colPolyExpConst_nonneg (n : ℕ) (β s : ℝ) : 0 ≤ colPolyExpConst n β s :=
  setIntegral_nonneg measurableSet_Ici
    (fun _ hu => mul_nonneg (pow_nonneg (Set.mem_Ici.mp hu) n) (Real.exp_pos _).le)

/-- **(M011.i.b) Finite explicit bound.**  The half-line Gevrey monomial integral
is bounded by the definite finite constant `colPolyExpConst n β s` (definitionally
its value).  Exposed as an inequality so downstream far-tail assembly (M011.j) can
carry a single closed constant. -/
theorem integral_Ici_pow_mul_exp_neg_rpow_le (n : ℕ) (β s : ℝ) :
    (∫ u in Set.Ici (0 : ℝ), u ^ n * Real.exp (-β * u ^ s)) ≤ colPolyExpConst n β s :=
  le_of_eq rfl

/-- **(M011.i scaled/shifted variant)**  For `a > 0`, center `t₀ : ℝ`, degree
`n : ℕ`, `β > 0`, `0 < s`, the map `t ↦ (t − t₀)ⁿ·exp(-β·(a·|t − t₀|)ˢ)` is
integrable over all of `ℝ`.  This is the change-of-variables `u = a·(t − t₀)`
building block for the far-tail column integral (M011.j): after translation
`v = t − t₀` (`Integrable.comp_sub_right`), the identity `(a·|v|)ˢ = aˢ·|v|ˢ`
folds the slope into a rescaled rate `β' = β·aˢ > 0`, and each half-line reduces
to the base `Set.Ici 0` monomial integrability (a) (the `(-∞,0)` half by the
measure-preserving reflection `v ↦ −v`, as in `integrable_exp_neg_rpow_abs`). -/
theorem integrable_sub_pow_mul_exp_neg_scaled_rpow {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (a t0 : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun t : ℝ => (t - t0) ^ n * Real.exp (-β * (a * |t - t0|) ^ s)) := by
  set β' : ℝ := β * a ^ s with hβ'def
  have hβ' : 0 < β' := by rw [hβ'def]; positivity
  -- Reduce to the centered problem `t₀ = 0` by translation.
  suffices h : Integrable (fun v : ℝ => v ^ n * Real.exp (-β * (a * |v|) ^ s)) by
    simpa using h.comp_sub_right t0
  -- Fold the slope `a` into the rate: `(a·|v|)ˢ = aˢ·|v|ˢ`, so the exponent is `-β'·|v|ˢ`.
  have hcongr : (fun v : ℝ => v ^ n * Real.exp (-β * (a * |v|) ^ s))
      = (fun v : ℝ => v ^ n * Real.exp (-β' * |v| ^ s)) := by
    funext v
    rw [Real.mul_rpow ha.le (abs_nonneg v)]
    congr 2
    rw [hβ'def]; ring
  rw [hcongr]
  -- Base half-line integrability at the rescaled rate `β'`.
  have hbase : IntegrableOn (fun v : ℝ => v ^ n * Real.exp (-β' * v ^ s)) (Set.Ioi 0) := by
    have := integrableOn_Ici_pow_mul_exp_neg_rpow hβ' hs n
    rwa [integrableOn_Ici_iff_integrableOn_Ioi] at this
  -- Split `ℝ = (-∞,0) ∪ [0,∞)`.
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici ℝ _ (0 : ℝ), integrableOn_union]
  refine ⟨?_, ?_⟩
  · -- `(-∞,0)` half: reflect `v ↦ -v`.
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, Set.neg_preimage, Set.neg_Iio, neg_zero, abs_neg]
    have hc : IntegrableOn
        (fun v : ℝ => (-1 : ℝ) ^ n * (v ^ n * Real.exp (-β' * v ^ s))) (Set.Ioi 0) :=
      hbase.const_mul _
    refine hc.congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv0 : (0 : ℝ) < v := hv
    rw [abs_of_pos hv0, neg_pow]
    ring
  · -- `[0,∞)` half: `|v| = v`.
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hbase.congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv0 : (0 : ℝ) < v := hv
    rw [abs_of_pos hv0]

/-- **(M005.q) Drift scaling / integrability helper.**  For `β > 0`, `0 < s` the
half-line drift integral `∫_{[0,∞)} u·exp(-β·(K·u)ˢ) du` scales like `K⁻²`.  Set
`M₀ := ∫_{[0,∞)} w·exp(-β·wˢ) dw = echoConstD β s` (finite, `≥ 0`); then for every
`K ≥ 1` the integrand is integrable on `[0,∞)` and the integral is `≤ M₀ / K²`.
The two powers of `1/K` come from the change of variables `w = K·u` on `[0,∞)`:
one from `du = dw/K`, one from `u = w/K` (the integral is in fact `= M₀/K²`, but
only the `≤` form is exported).  Feeds the coupled crux M005.r/M005.s (which
instantiate `β = c·λ∞/2`); the `1/K²` prefactor absorbs the `(t−τ)~τ` polynomial
prefactor for large `|k|`. -/
theorem resCol_drift_scaling {β s : ℝ} (hβ : 0 < β) (hs0 : 0 < s) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ K : ℝ, 1 ≤ K →
      IntegrableOn (fun u : ℝ => u * Real.exp (-β * (K * u) ^ s)) (Set.Ici 0) volume ∧
      (∫ u in Set.Ici (0 : ℝ), u * Real.exp (-β * (K * u) ^ s)) ≤ echoConstD β s / K ^ 2 := by
  refine ⟨echoConstD β s, echoConstD_nonneg β s, fun K hK => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  -- Rescaled rate `β·Kˢ > 0` for the integrability reduction.
  have hβK : 0 < β * K ^ s := by positivity
  refine ⟨?_, ?_⟩
  · -- Integrability: on `[0,∞)`, `(K·u)ˢ = Kˢ·uˢ`, reducing to the degree-1 base engine.
    refine (integrableOn_Ici_id_mul_exp_neg_rpow hβK hs0).congr_fun
      (fun u hu => ?_) measurableSet_Ici
    have hu0 : (0 : ℝ) ≤ u := hu
    have harg : -(β * K ^ s) * u ^ s = -β * (K * u) ^ s := by
      rw [Real.mul_rpow hK0.le hu0]
      ring
    simp only [harg]
  · -- Scaling identity via `w = K·u` on `[0,∞)`; the value is exactly `M₀/K²`.
    set g : ℝ → ℝ := fun w => w * Real.exp (-β * w ^ s) with hg
    -- Factor one `1/K` out pointwise: `u·exp(-β·(K·u)ˢ) = K⁻¹ · g (K·u)`.
    have hrw : (fun u : ℝ => u * Real.exp (-β * (K * u) ^ s))
        = (fun u : ℝ => K⁻¹ * g (K * u)) := by
      funext u
      simp only [hg]
      rw [← mul_assoc, inv_mul_cancel_left₀ hK0.ne']
    have hval : (∫ u in Set.Ici (0 : ℝ), u * Real.exp (-β * (K * u) ^ s))
        = echoConstD β s / K ^ 2 := by
      rw [hrw, integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_comp_mul_left_Ioi g 0 hK0]
      simp only [mul_zero, smul_eq_mul, ← integral_Ici_eq_integral_Ioi]
      have hgint : (∫ x in Set.Ici (0 : ℝ), g x) = echoConstD β s := by
        simp only [hg, echoConstD]
      rw [hgint]
      field_simp
    rw [hval]

/-- **(M005.r2) Gain scaling / integrability helper.**  Unweighted companion to
`resCol_drift_scaling` (M005.q): for `β > 0`, `0 < s` the half-line window
integral `∫_{[0,∞)} exp(-β·(K·u)ˢ) du` scales like `K⁻¹` (one power, no
polynomial prefactor).  Set `M₀ := echoConstM β s = ∫_ℝ exp(-β·|w|ˢ) dw`
(finite, `≥ 0`); then for every `K ≥ 1` the integrand is integrable on
`[0,∞)` and the integral is `≤ M₀ / (2·K)`.  The `1/K` comes from the change of
variables `w = K·u` on `[0,∞)`; the extra `1/2` comes from `[0,∞)` carrying
exactly half of the whole-line mass `M₀`, since `w ↦ exp(-β·|w|ˢ)` is even (the
two half-lines are equal — the same reflection argument as
`integrable_exp_neg_rpow_abs`, promoted from integrability to the integral
value via `integral_comp_neg_Ioi`/`integral_Iic_eq_integral_Iio`). Feeds the
coupled crux M005.r/M005.s alongside `resCol_drift_scaling`. -/
theorem resCol_gain_scaling {β s : ℝ} (hβ : 0 < β) (hs0 : 0 < s) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ K : ℝ, 1 ≤ K →
      IntegrableOn (fun u : ℝ => Real.exp (-β * (K * u) ^ s)) (Set.Ici 0) volume ∧
      (∫ u in Set.Ici (0 : ℝ), Real.exp (-β * (K * u) ^ s)) ≤ echoConstM β s / (2 * K) := by
  refine ⟨echoConstM β s, echoConstM_nonneg β s, fun K hK => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  -- Rescaled rate `β·Kˢ > 0` for the integrability reduction.
  have hβK : 0 < β * K ^ s := by positivity
  refine ⟨?_, ?_⟩
  · -- Integrability: on `[0,∞)`, `(K·u)ˢ = Kˢ·uˢ`, reducing to the `n = 0` base engine.
    refine (integrableOn_Ici_pow_mul_exp_neg_rpow hβK hs0 0).congr_fun
      (fun u hu => ?_) measurableSet_Ici
    have hu0 : (0 : ℝ) ≤ u := hu
    have harg : -(β * K ^ s) * u ^ s = -β * (K * u) ^ s := by
      rw [Real.mul_rpow hK0.le hu0]
      ring
    simp only [pow_zero, one_mul, harg]
  · -- Scaling identity via `w = K·u` on `[0,∞)`; the half-line carries `M₀/2`.
    set g : ℝ → ℝ := fun w => Real.exp (-β * w ^ s) with hg
    have hrw : (fun u : ℝ => Real.exp (-β * (K * u) ^ s)) = (fun u : ℝ => g (K * u)) := by
      funext u; simp only [hg]
    -- The half-line value of `g` on `[0,∞)` is exactly half of `echoConstM β s`.
    have hgIci : (∫ x in Set.Ici (0 : ℝ), g x) = echoConstM β s / 2 := by
      have hgeq : (∫ x in Set.Ici (0 : ℝ), g x)
          = ∫ x in Set.Ici (0 : ℝ), Real.exp (-β * |x| ^ s) := by
        refine setIntegral_congr_fun measurableSet_Ici (fun x hx => ?_)
        have hx0 : (0 : ℝ) ≤ x := hx
        simp only [hg]
        rw [abs_of_nonneg hx0]
      -- The two half-lines are equal: reflect `Ioi 0` to `Iic 0` (even integrand),
      -- then bridge the `{0}`-null endpoints `Ici`/`Ioi` and `Iic`/`Iio`.
      have hIcigeq : (∫ x in Set.Ici (0 : ℝ), Real.exp (-β * |x| ^ s))
          = ∫ x in Set.Iio (0 : ℝ), Real.exp (-β * |x| ^ s) := by
        rw [integral_Ici_eq_integral_Ioi]
        have hcongr : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * |x| ^ s))
            = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * |(-x)| ^ s) :=
          setIntegral_congr_fun measurableSet_Ioi (fun x _ => by rw [abs_neg])
        rw [hcongr, integral_comp_neg_Ioi (0 : ℝ) (fun w : ℝ => Real.exp (-β * |w| ^ s)),
          neg_zero, integral_Iic_eq_integral_Iio]
      have hIio : IntegrableOn (fun w : ℝ => Real.exp (-β * |w| ^ s)) (Set.Iio 0) :=
        (integrable_exp_neg_rpow_abs hβ hs0).integrableOn
      have hIci : IntegrableOn (fun w : ℝ => Real.exp (-β * |w| ^ s)) (Set.Ici 0) :=
        (integrable_exp_neg_rpow_abs hβ hs0).integrableOn
      have hsum := intervalIntegral.integral_Iio_add_Ici hIio hIci
      rw [← hIcigeq] at hsum
      have hME : echoConstM β s = ∫ x : ℝ, Real.exp (-β * |x| ^ s) := rfl
      rw [hgeq, hME]
      linarith
    have hval : (∫ u in Set.Ici (0 : ℝ), Real.exp (-β * (K * u) ^ s))
        = echoConstM β s / (2 * K) := by
      rw [hrw, integral_Ici_eq_integral_Ioi, integral_comp_mul_left_Ioi g 0 hK0]
      simp only [mul_zero, smul_eq_mul, ← integral_Ici_eq_integral_Ioi]
      rw [hgIci]
      field_simp
    rw [hval]

/-! ### Gevrey exponential LATTICE-TAIL adapters (M004, import-form gap B)

`CylinderFourier`'s lattice-sum layer supplies only the *polynomial* lattice tail
`∑' ℓ, ⟨ℓ⟩^(-(2q)) < ∞` (`summable_latticeBracket_rpow_neg`, `q > d/2`).  The
resonant-core factorization (`lemma_010`, M008) and the off-resonant region
(`lemma_009`, M009) instead need the *Gevrey exponential* lattice tails

* **1-D** `S1_s(β) := ∑'_{p:ℤ} exp(-β·|p|ˢ) < ∞` (load-bearing for the
  coordinate factorization `∑_{ℤ^d} = (∑_ℤ)^d` performed downstream in M008),
* **d-D** `S_s(β) := ∑'_{m:ℤ^d} exp(-β·|m|ˢ) < ∞` (Euclidean `|m| = √(∑ⱼ mⱼ²)`,
  summed directly by Region O in M009),

together with monotonicity `β' ≤ β ⟹ S(β) ≤ S(β')` (larger rate ⇒ smaller sum,
used for the `c'' ≤ c'` step in M008).

The load-bearing input is a *comparison*: from the Gevrey exp-beats-poly sup
bound (`GevreyScalarInequalities.self_le_const_mul_exp_rpow`) one gets
`exp(-β·|m|ˢ) ≤ C · ⟨m⟩^(-(2q))` for any `q`, and summability follows by
comparison to the polynomial tail with `q = d/2 + 1 > d/2`.  Everything is kept
local to this module (no rebuild of the broadly-imported lattice-sum layer).

**Scope note (Q-L3 reconciliation).**  The plan shorthand "`S_s = (S1_s)^d`" is
the *separable* coordinate factorization `∑'_{m} ∏ⱼ exp(-β|mⱼ|ˢ) = (S1_s)^d`,
which is genuinely `≠ S_s` for the Euclidean `|m|` (the Euclidean exponent does
not separate).  Both correct forms are supplied here: the 1-D constant `S1_s`
(with which M008 builds the separable product via `Summable.tsum_mul`) and the
Euclidean d-D constant `S_s` (consumed as-is by M009).  The separable product
identity itself is assembled in M008, per the packet plan. -/

/-- Euclidean magnitude `|m| = √(∑ⱼ mⱼ²)` of a lattice mode.

The source spelled this as `Real.sqrt (PeriodicBoxIntegrationByParts.latticeFreqSq m)`;
`AnalysisBase` carries the same real number as `CylinderFourier.latticeNorm m`
(`latticeNorm_eq_sqrt_sum`), from which the whole norm API is inherited.  Kept as a named
abbreviation so downstream statements read exactly as in the source. -/
noncomputable def latMag (m : LatticeVec d) : ℝ :=
  CylinderFourier.latticeNorm m

theorem latMag_nonneg (m : LatticeVec d) : 0 ≤ latMag m := CylinderFourier.latticeNorm_nonneg m

-- The source's `latticeFreqSq_nonneg'` (`0 ≤ latticeFreqSq m`) is deliberately NOT ported.
-- Its only role was to discharge the side condition of `Real.sq_sqrt` in `sq_latMag`; against
-- `CylinderFourier.latticeNorm` that proof is `latticeNorm_sq` directly, so the helper became
-- `0 ≤ latticeNorm m ^ 2 := sq_nonneg _` -- dead, and trivial enough that reproving it at a use
-- site is cheaper than finding it. Declaration parity is not a goal; an honest reuse index is.

/-- `|m|² = ∑ⱼ mⱼ²`, the source's `latMag m ^ 2 = latticeFreqSq m` with `latticeFreqSq` inlined
to the sum it is defined as (the literal renaming would read `latticeNorm m ^ 2 = latticeNorm m ^ 2`,
which is vacuous). -/
theorem sq_latMag (m : LatticeVec d) :
    latMag m ^ 2 = ∑ i, ((m i : ℝ)) ^ 2 :=
  CylinderFourier.latticeNorm_sq m

/-- The lattice bracket in the `√(1 + |m|²)` form. -/
theorem latticeBracket_eq (m : LatticeVec d) :
    CylinderFourier.latticeBracket m = Real.sqrt (1 + latMag m ^ 2) :=
  CylinderFourier.latticeBracket_eq_sqrt m

/-- **Comparison bound (M004 GAP-B core).**  For `β > 0`, `0 < s ≤ 1` and any
`q > 0`, the Gevrey exponential lattice profile is dominated by a constant
multiple of the polynomial bracket tail `⟨m⟩^(-(2q))`.  Proof: raise the Gevrey
exp-beats-poly self-bound (`self_le_const_mul_exp_rpow` at rate `β/(2q)` and
exponent `s/2`) to the power `q`, then use the subadditivity
`(1+w²)^{s/2} ≤ 1 + wˢ` (`Real.rpow_add_le_add_rpow`, `s/2 ≤ 1`) to bound the
residual exponent by `β/2`. -/
theorem exp_neg_latMag_rpow_le {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1)
    {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : LatticeVec d,
      Real.exp (-β * latMag m ^ s)
        ≤ C * CylinderFourier.latticeBracket m ^ (-(2 * q)) := by
  obtain ⟨C₁, hC₁, hb⟩ := GevreyScalarInequalities.self_le_const_mul_exp_rpow
    (β := β / (2 * q)) (s := s / 2) (by positivity) (by positivity)
  refine ⟨C₁ ^ q * Real.exp (β / 2),
    mul_pos (Real.rpow_pos_of_pos hC₁ q) (Real.exp_pos _), fun m => ?_⟩
  set w : ℝ := latMag m with hw
  have hw0 : 0 ≤ w := latMag_nonneg m
  have hL : CylinderFourier.latticeBracket m = Real.sqrt (1 + w ^ 2) := latticeBracket_eq m
  have hr1 : (1 : ℝ) ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg w]
  have hr0 : (0 : ℝ) ≤ 1 + w ^ 2 := by positivity
  -- (w²)^(s/2) = w^s
  have hw2s : (w ^ 2) ^ (s / 2) = w ^ s := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw0]
    congr 1
    ring
  -- raise the self-bound to power q
  have hbw := hb (1 + w ^ 2) hr1
  have hraise : (1 + w ^ 2) ^ q
      ≤ (C₁ * Real.exp ((β / (2 * q)) * (1 + w ^ 2) ^ (s / 2))) ^ q :=
    Real.rpow_le_rpow hr0 hbw hq.le
  rw [Real.mul_rpow hC₁.le (Real.exp_pos _).le,
    show (Real.exp ((β / (2 * q)) * (1 + w ^ 2) ^ (s / 2))) ^ q
        = Real.exp ((β / (2 * q)) * (1 + w ^ 2) ^ (s / 2) * q) from by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]] at hraise
  have hcoef : (β / (2 * q)) * (1 + w ^ 2) ^ (s / 2) * q
      = (β / 2) * (1 + w ^ 2) ^ (s / 2) := by
    field_simp
  rw [hcoef] at hraise
  -- subadditivity: (1+w²)^(s/2) ≤ 1 + w^s
  have hsub : (1 + w ^ 2) ^ (s / 2) ≤ 1 + w ^ s := by
    have h : (1 + w ^ 2) ^ (s / 2) ≤ (1 : ℝ) ^ (s / 2) + (w ^ 2) ^ (s / 2) :=
      Real.rpow_add_le_add_rpow (by norm_num) (sq_nonneg w) (by linarith) (by linarith)
    rwa [Real.one_rpow, hw2s] at h
  have hexp_arg : (β / 2) * (1 + w ^ 2) ^ (s / 2) + (-β * w ^ s) ≤ β / 2 := by
    have h1 : (β / 2) * (1 + w ^ 2) ^ (s / 2) ≤ (β / 2) * (1 + w ^ s) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    nlinarith [Real.rpow_nonneg hw0 s]
  -- main profile bound
  have hmain : (1 + w ^ 2) ^ q * Real.exp (-β * w ^ s) ≤ C₁ ^ q * Real.exp (β / 2) := by
    calc (1 + w ^ 2) ^ q * Real.exp (-β * w ^ s)
        ≤ C₁ ^ q * Real.exp ((β / 2) * (1 + w ^ 2) ^ (s / 2)) * Real.exp (-β * w ^ s) :=
          mul_le_mul_of_nonneg_right hraise (Real.exp_pos _).le
      _ = C₁ ^ q * Real.exp ((β / 2) * (1 + w ^ 2) ^ (s / 2) + (-β * w ^ s)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ C₁ ^ q * Real.exp (β / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg)
            (Real.rpow_nonneg hC₁.le q)
  -- convert to the bracket form
  have hLpos : (0 : ℝ) < (1 + w ^ 2) ^ q := Real.rpow_pos_of_pos (by positivity) q
  have hLneg : CylinderFourier.latticeBracket m ^ (-(2 * q)) = ((1 + w ^ 2) ^ q)⁻¹ := by
    rw [hL, Real.sqrt_eq_rpow, ← Real.rpow_mul hr0,
      show (1 : ℝ) / 2 * (-(2 * q)) = -q by ring, Real.rpow_neg hr0]
  rw [hLneg, ← div_eq_mul_inv, le_div_iff₀ hLpos]
  calc Real.exp (-β * w ^ s) * (1 + w ^ 2) ^ q
      = (1 + w ^ 2) ^ q * Real.exp (-β * w ^ s) := by ring
    _ ≤ C₁ ^ q * Real.exp (β / 2) := hmain

/-- **d-D exponential lattice tail is summable (`S_s(β) < ∞`).**  Comparison to
the polynomial bracket tail at `q = d/2 + 1 > d/2`. -/
theorem summable_exp_neg_latMag_rpow {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) :
    Summable (fun m : LatticeVec d => Real.exp (-β * latMag m ^ s)) := by
  obtain ⟨C, hC, hle⟩ := exp_neg_latMag_rpow_le (d := d) hβ hs hs1
    (q := (d : ℝ) / 2 + 1) (by positivity)
  have hsummable : Summable (fun m : LatticeVec d =>
      C * CylinderFourier.latticeBracket m ^ (-(2 * ((d : ℝ) / 2 + 1)))) :=
    (CylinderFourier.summable_latticeBracket_rpow_neg
      (q := (d : ℝ) / 2 + 1) (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])).mul_left C
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hsummable

/-- **1-D exponential lattice tail is summable (`S1_s(β) < ∞`).**  Transfer of
the `d = 1` case along `(Fin 1 → ℤ) ≃ ℤ`, using `|m| = |m₀|` there. -/
theorem summable_exp_neg_int_rpow {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) :
    Summable (fun p : ℤ => Real.exp (-β * |(p : ℝ)| ^ s)) := by
  have hd1 := summable_exp_neg_latMag_rpow (d := 1) hβ hs hs1
  have hcomp : (fun m : Fin 1 → ℤ => Real.exp (-β * latMag m ^ s))
        ∘ (Equiv.funUnique (Fin 1) ℤ).symm
      = fun p : ℤ => Real.exp (-β * |(p : ℝ)| ^ s) := by
    funext p
    simp only [Function.comp_apply]
    have hlm : latMag ((Equiv.funUnique (Fin 1) ℤ).symm p) = |(p : ℝ)| := by
      simp only [latMag, CylinderFourier.latticeNorm_eq_sqrt_sum, Fin.sum_univ_one]
      have hep : ((Equiv.funUnique (Fin 1) ℤ).symm p) 0 = p := rfl
      rw [hep, Real.sqrt_sq_eq_abs]
    rw [hlm]
  rw [← hcomp]
  exact (Equiv.summable_iff (Equiv.funUnique (Fin 1) ℤ).symm).mpr hd1

/-- **`S1_s(β)`** — the 1-D exponential lattice tail constant. -/
noncomputable def echoLatConst1 (β s : ℝ) : ℝ := ∑' p : ℤ, Real.exp (-β * |(p : ℝ)| ^ s)

/-- **`S_s(β)`** — the d-D (Euclidean) exponential lattice tail constant. -/
noncomputable def echoLatConstD (β s : ℝ) : ℝ := ∑' m : LatticeVec d, Real.exp (-β * latMag m ^ s)

theorem echoLatConst1_nonneg (β s : ℝ) : 0 ≤ echoLatConst1 β s :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

theorem echoLatConstD_nonneg (β s : ℝ) : 0 ≤ echoLatConstD (d := d) β s :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

/-- **Monotonicity in the rate (1-D):** a larger rate gives a smaller sum. -/
theorem echoLatConst1_le_of_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {β β' : ℝ} (hβ' : 0 < β') (hββ' : β' ≤ β) :
    echoLatConst1 β s ≤ echoLatConst1 β' s := by
  have hβ : 0 < β := lt_of_lt_of_le hβ' hββ'
  simp only [echoLatConst1]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_exp_neg_int_rpow hβ hs hs1)
    (summable_exp_neg_int_rpow hβ' hs hs1)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hββ') (Real.rpow_nonneg (abs_nonneg (p : ℝ)) s)]

/-- **Monotonicity in the rate (d-D):** a larger rate gives a smaller sum. -/
theorem echoLatConstD_le_of_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {β β' : ℝ} (hβ' : 0 < β') (hββ' : β' ≤ β) :
    echoLatConstD (d := d) β s ≤ echoLatConstD (d := d) β' s := by
  have hβ : 0 < β := lt_of_lt_of_le hβ' hββ'
  simp only [echoLatConstD]
  refine Summable.tsum_le_tsum (fun m => ?_) (summable_exp_neg_latMag_rpow hβ hs hs1)
    (summable_exp_neg_latMag_rpow hβ' hs hs1)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hββ') (Real.rpow_nonneg (latMag_nonneg m) s)]

/-! ### Non-resonant helper lemmas: weighted lattice tail + scalar Gevrey sups (M003)

Shared helpers consumed by the non-resonant row bound (`lemma_001`, M004) and the
resonant column half (`lemma_003`, M005).  Two independent ingredients.

**Scalar Gevrey sups** — pointwise (not integral) sup bounds for the two profiles
Step 4 of `lemma_001` tames after the `τ`-integration:

* `id_mul_exp_neg_rpow_le` : `sup_{x ≥ 0} x·e^{-β xˢ} < ∞`;
* `pow_mul_exp_neg_rpow_bounded` : `sup_{y ≥ 1} y^P·e^{-γ y^q} < ∞` for `P ≥ 0`,
  `q > 0`, `γ > 0` (instantiated at `P = b+1+a/s`, `q = s − a` — positive by
  `echo_sub_pos` — `γ = c₂/2`, `y = ⟨t⟩ ≥ 1`).

Both wrap `GevreyScalarInequalities.self_le_const_mul_exp_rpow` (exp-beats-poly
self-bound for the argument `≥ 1`) plus a trivial `[0,1]` / residual-decay branch.

**Weighted lattice Gevrey tail** — the `|k|`-weighted analog of
`summable_exp_neg_latMag_rpow`:

* `summable_latMag_mul_exp_neg_latMag_rpow` : `∑'_{m:ℤ^d} |m|·e^{-β|m|ˢ} < ∞`
  (constant `latMagWeightedTail`), by splitting off half the decay
  (`id_mul_exp_neg_rpow_le` caps `|m|·e^{-(β/2)|m|ˢ}`, leaving the summable
  residual `e^{-(β/2)|m|ˢ}`);
* `summable_weighted_latMag_shift` : `∑'_{k:Lat d} |k|·e^{-β|k−ℓ|ˢ} < ∞` for each
  fixed `ℓ`, via `|k| ≤ |k−ℓ| + |ℓ|` (`latMag_add_le`) and the injective reindex
  `k ↦ k.val − ℓ.val`;
* `weighted_latMag_shift_tsum_le` : the finite majorant
  `∑'_k |k|·e^{-β|k−ℓ|ˢ} ≤ Sw_s(β) + |ℓ|·S_s(β)`.

**Scope note (ℓ-uniformity).**  The bare `|k|`-weighted shifted tail is genuinely
`ℓ`-dependent (its majorant grows like `|ℓ|·S_s`); `ℓ`-uniformity is *not* a
property of this helper.  The column half (M005) achieves the uniform bound by
carrying the transposed amplitude's `1/|ℓ|` prefactor — `(|k|/|ℓ|)·e^{-β|k−ℓ|ˢ}`
sums to `Sw_s/|ℓ| + S_s ≤ Sw_s + S_s` using `one_le_rmag_kvec : 1 ≤ |ℓ|` — so the
`1/|ℓ|` division that makes it uniform is part of the M005 estimate, not of M003. -/

/-- **(M003, scalar sup 2a).**  For `β > 0`, `0 < s` there is a finite `C ≥ 0` with
`x·e^{-β xˢ} ≤ C` for every `x ≥ 0`.  Wraps
`GevreyScalarInequalities.self_le_const_mul_exp_rpow` on `x ≥ 1` (giving `≤ C₁`)
and the trivial `x·e^{-β xˢ} ≤ x ≤ 1` on `[0,1]`. -/
theorem id_mul_exp_neg_rpow_le {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x * Real.exp (-β * x ^ s) ≤ C := by
  obtain ⟨C₁, hC₁, hb⟩ := GevreyScalarInequalities.self_le_const_mul_exp_rpow hβ hs
  refine ⟨max C₁ 1, le_trans zero_le_one (le_max_right _ _), fun x hx => ?_⟩
  rcases le_total 1 x with h1 | h1
  · -- `x ≥ 1`: from the self-bound, `x·e^{-β xˢ} ≤ C₁ ≤ max C₁ 1`.
    have hself := hb x h1
    have hkey : x * Real.exp (-β * x ^ s) ≤ C₁ := by
      have hmul := mul_le_mul_of_nonneg_right hself (Real.exp_pos (-β * x ^ s)).le
      rwa [mul_assoc, ← Real.exp_add, show β * x ^ s + -β * x ^ s = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    exact le_trans hkey (le_max_left _ _)
  · -- `0 ≤ x < 1`: `x·e^{-β xˢ} ≤ x·1 = x ≤ 1 ≤ max C₁ 1`.
    have hnp : -β * x ^ s ≤ 0 := by nlinarith [Real.rpow_nonneg hx s, hβ.le]
    have hexp_le : Real.exp (-β * x ^ s) ≤ 1 := Real.exp_le_one_iff.mpr hnp
    calc x * Real.exp (-β * x ^ s) ≤ x * 1 := mul_le_mul_of_nonneg_left hexp_le hx
      _ = x := mul_one x
      _ ≤ 1 := h1
      _ ≤ max C₁ 1 := le_max_right _ _

/-- **(M003, scalar sup 2b).**  For `P ≥ 0`, `q > 0`, `γ > 0` there is a finite
`C ≥ 0` with `y^P·e^{-γ y^q} ≤ C` for every `y ≥ 1`.  For `P = 0` this is
`e^{-γ y^q} ≤ 1`; for `P > 0`, raise `self_le_const_mul_exp_rpow` (rate `γ/(2P)`,
exponent `q`) to the power `P`, leaving the residual `e^{(γ/2)y^q − γ y^q}
= e^{-(γ/2)y^q} ≤ 1`.  Instantiated at `P = b+1+a/s`, `q = s − a` (`echo_sub_pos`),
`γ = c₂/2`, `y = ⟨t⟩`. -/
theorem pow_mul_exp_neg_rpow_bounded {P q γ : ℝ} (hP : 0 ≤ P) (hq : 0 < q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → y ^ P * Real.exp (-γ * y ^ q) ≤ C := by
  rcases eq_or_lt_of_le hP with hP0 | hP0
  · -- `P = 0`.
    refine ⟨1, zero_le_one, fun y hy => ?_⟩
    have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy
    rw [← hP0, Real.rpow_zero, one_mul, Real.exp_le_one_iff]
    nlinarith [Real.rpow_nonneg hy0.le q]
  · -- `P > 0`.
    have hPne : P ≠ 0 := hP0.ne'
    obtain ⟨C₁, hC₁, hb⟩ := GevreyScalarInequalities.self_le_const_mul_exp_rpow
      (β := γ / (2 * P)) (s := q) (by positivity) hq
    refine ⟨C₁ ^ P, Real.rpow_nonneg hC₁.le P, fun y hy => ?_⟩
    have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy
    have hraise : y ^ P ≤ (C₁ * Real.exp (γ / (2 * P) * y ^ q)) ^ P :=
      Real.rpow_le_rpow hy0.le (hb y hy) hP0.le
    rw [Real.mul_rpow hC₁.le (Real.exp_pos _).le,
      show (Real.exp (γ / (2 * P) * y ^ q)) ^ P
          = Real.exp (γ / (2 * P) * y ^ q * P) from by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]] at hraise
    have hcoef : γ / (2 * P) * y ^ q * P = γ / 2 * y ^ q := by field_simp
    rw [hcoef] at hraise
    calc y ^ P * Real.exp (-γ * y ^ q)
        ≤ (C₁ ^ P * Real.exp (γ / 2 * y ^ q)) * Real.exp (-γ * y ^ q) :=
          mul_le_mul_of_nonneg_right hraise (Real.exp_pos _).le
      _ = C₁ ^ P * Real.exp (γ / 2 * y ^ q + -γ * y ^ q) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ C₁ ^ P * Real.exp 0 := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hC₁.le P)
          nlinarith [Real.rpow_nonneg hy0.le q]
      _ = C₁ ^ P := by rw [Real.exp_zero, mul_one]

/-- **(M003, lattice bridge).**  The real magnitude of a mode's coordinate vector
equals its lattice magnitude: `rmag (kvec k) = latMag k.val`. -/
theorem rmag_kvec_eq_latMag (k : Lat d) : rmag (kvec k) = latMag k.val := rfl

/-- **(M003, lattice bridge).**  Coordinate form of the lattice magnitude:
`latMag m = rmag (latticeToEuclidean m)`.  (The source's right-hand side was the
sup-normed `fun i => (m i : ℝ)`; here it is the same real vector in the
ℓ²-structured `EuclideanSpace ℝ (Fin d)`.) -/
theorem latMag_eq_rmag (m : LatticeVec d) :
    latMag m = rmag (CylinderFourier.latticeToEuclidean m) := rfl

/-- **(M003, lattice triangle).**  `latMag (a + b) ≤ latMag a + latMag b`,
inherited from the Euclidean triangle inequality through
`CylinderFourier.latticeNorm_add_le`. -/
theorem latMag_add_le (a b : LatticeVec d) :
    latMag (a + b) ≤ latMag a + latMag b :=
  CylinderFourier.latticeNorm_add_le a b

/-- **Weighted lattice Gevrey tail (M003).**  For `β > 0`, `0 < s ≤ 1` the
`|m|`-weighted profile `m ↦ |m|·e^{-β|m|ˢ}` is summable over `ℤ^d`.  Split off half
the decay: `|m|·e^{-(β/2)|m|ˢ} ≤ C` (`id_mul_exp_neg_rpow_le`) leaves the summable
residual `e^{-(β/2)|m|ˢ}` (`summable_exp_neg_latMag_rpow`). -/
theorem summable_latMag_mul_exp_neg_latMag_rpow {β s : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) :
    Summable (fun m : LatticeVec d => latMag m * Real.exp (-β * latMag m ^ s)) := by
  obtain ⟨C, hC, hCbd⟩ := id_mul_exp_neg_rpow_le (β := β / 2) (by positivity) hs
  have hsummable : Summable (fun m : LatticeVec d => C * Real.exp (-(β / 2) * latMag m ^ s)) :=
    (summable_exp_neg_latMag_rpow (β := β / 2) (by positivity) hs hs1).mul_left C
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hsummable
  · exact mul_nonneg (latMag_nonneg m) (Real.exp_pos _).le
  · have hw0 : 0 ≤ latMag m := latMag_nonneg m
    have hsplit : Real.exp (-β * latMag m ^ s)
        = Real.exp (-(β / 2) * latMag m ^ s) * Real.exp (-(β / 2) * latMag m ^ s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc latMag m * Real.exp (-β * latMag m ^ s)
        = (latMag m * Real.exp (-(β / 2) * latMag m ^ s))
            * Real.exp (-(β / 2) * latMag m ^ s) := by rw [hsplit]; ring
      _ ≤ C * Real.exp (-(β / 2) * latMag m ^ s) :=
          mul_le_mul_of_nonneg_right (hCbd _ hw0) (Real.exp_pos _).le

/-- **`Sw_s(β)`** — the `|m|`-weighted d-D lattice tail constant
`∑'_{m:ℤ^d} |m|·e^{-β|m|ˢ}`. -/
noncomputable def latMagWeightedTail (β s : ℝ) : ℝ :=
  ∑' m : LatticeVec d, latMag m * Real.exp (-β * latMag m ^ s)

theorem latMagWeightedTail_nonneg (β s : ℝ) : 0 ≤ latMagWeightedTail (d := d) β s :=
  tsum_nonneg (fun m => mul_nonneg (latMag_nonneg m) (Real.exp_pos _).le)

/-- **`ℓ`-shifted weighted lattice tail (M003).**  For each fixed `ℓ` the
`|k|`-weighted Gevrey profile decaying in `|k − ℓ|`, `k ↦ |k|·e^{-β|k−ℓ|ˢ}`, is
summable over the nonzero modes `k : Lat d`.  Via `|k| ≤ |k−ℓ| + |ℓ|`
(`latMag_add_le`) it is dominated by `g ∘ φ` with `φ k = k.val − ℓ.val` injective
and `g j = (|j| + |ℓ|)·e^{-β|j|ˢ}` summable (weighted tail + `|ℓ|`·`S_s`). -/
theorem summable_weighted_latMag_shift {β s : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) (ℓ : Lat d) :
    Summable (fun k : Lat d =>
      rmag (kvec k) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s)) := by
  have hinj : Function.Injective (fun k : Lat d => k.val - ℓ.val) := by
    intro k k' h
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply] at hi
    omega
  have hg_summable : Summable (fun j : LatticeVec d =>
      (latMag j + latMag ℓ.val) * Real.exp (-β * latMag j ^ s)) := by
    have h1 := summable_latMag_mul_exp_neg_latMag_rpow (d := d) hβ hs hs1
    have h2 := (summable_exp_neg_latMag_rpow (d := d) hβ hs hs1).mul_left (latMag ℓ.val)
    have heq : (fun j : LatticeVec d => (latMag j + latMag ℓ.val) * Real.exp (-β * latMag j ^ s))
        = (fun j => latMag j * Real.exp (-β * latMag j ^ s)
          + latMag ℓ.val * Real.exp (-β * latMag j ^ s)) := by funext j; ring
    rw [heq]; exact h1.add h2
  have hgφ := hg_summable.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgφ
  · exact mul_nonneg (rmag_nonneg _) (Real.exp_pos _).le
  · simp only [Function.comp_apply]
    rw [rmag_kvec_eq_latMag]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc latMag k.val = latMag ((k.val - ℓ.val) + ℓ.val) := by
          rw [sub_add_cancel]
      _ ≤ latMag (k.val - ℓ.val) + latMag ℓ.val := latMag_add_le _ _

/-- **`ℓ`-shifted weighted tail: finite (ℓ-dependent) majorant (M003).**
`∑'_{k:Lat d} |k|·e^{-β|k−ℓ|ˢ} ≤ Sw_s(β) + |ℓ|·S_s(β)`.  The bound grows with
`|ℓ|`; the column half (M005) recovers `ℓ`-uniformity via the `1/|ℓ|` prefactor of
the transposed amplitude (with `|ℓ| ≥ 1`, `one_le_rmag_kvec`). -/
theorem weighted_latMag_shift_tsum_le {β s : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) (ℓ : Lat d) :
    (∑' k : Lat d, rmag (kvec k) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s))
      ≤ latMagWeightedTail (d := d) β s + latMag ℓ.val * echoLatConstD (d := d) β s := by
  have hinj : Function.Injective (fun k : Lat d => k.val - ℓ.val) := by
    intro k k' h
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply] at hi
    omega
  have hf : Summable (fun k : Lat d =>
      rmag (kvec k) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s)) :=
    summable_weighted_latMag_shift hβ hs hs1 ℓ
  have h1 := summable_latMag_mul_exp_neg_latMag_rpow (d := d) hβ hs hs1
  have h2 := (summable_exp_neg_latMag_rpow (d := d) hβ hs hs1).mul_left (latMag ℓ.val)
  have hg : Summable (fun j : LatticeVec d =>
      (latMag j + latMag ℓ.val) * Real.exp (-β * latMag j ^ s)) := by
    have heq : (fun j : LatticeVec d => (latMag j + latMag ℓ.val) * Real.exp (-β * latMag j ^ s))
        = (fun j => latMag j * Real.exp (-β * latMag j ^ s)
          + latMag ℓ.val * Real.exp (-β * latMag j ^ s)) := by funext j; ring
    rw [heq]; exact h1.add h2
  -- reindex-comparison: `∑' f ≤ ∑' g`
  have hcmp := Summable.tsum_le_tsum_of_inj (fun k : Lat d => k.val - ℓ.val) hinj
    (fun c _ => mul_nonneg (add_nonneg (latMag_nonneg _) (latMag_nonneg _)) (Real.exp_pos _).le)
    (fun k => by
      change rmag (kvec k) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s)
          ≤ (latMag (k.val - ℓ.val) + latMag ℓ.val) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s)
      rw [rmag_kvec_eq_latMag]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc latMag k.val = latMag ((k.val - ℓ.val) + ℓ.val) := by rw [sub_add_cancel]
        _ ≤ latMag (k.val - ℓ.val) + latMag ℓ.val := latMag_add_le _ _)
    hf hg
  -- evaluate `∑' g = Sw_s + |ℓ|·S_s`
  have hgval : (∑' j : LatticeVec d, (latMag j + latMag ℓ.val) * Real.exp (-β * latMag j ^ s))
      = latMagWeightedTail (d := d) β s + latMag ℓ.val * echoLatConstD (d := d) β s := by
    have hexpand : (fun j : LatticeVec d =>
          (latMag j + latMag ℓ.val) * Real.exp (-β * latMag j ^ s))
        = (fun j => latMag j * Real.exp (-β * latMag j ^ s)
          + latMag ℓ.val * Real.exp (-β * latMag j ^ s)) := by funext j; ring
    rw [hexpand, h1.tsum_add h2, tsum_mul_left]
    rfl
  rw [hgval] at hcmp
  exact hcmp

end LandauDamping.Echo
