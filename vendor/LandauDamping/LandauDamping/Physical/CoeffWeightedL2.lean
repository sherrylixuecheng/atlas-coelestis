import LandauDamping.Physical.PlancherelBridge
import LandauDamping.Physical.CoeffVelocityMultiplier
import LandauDamping.Physical.Envelope

/-!
# The weighted coefficient square of the physical analysis map

This is Layer C's engine: the single estimate from which `Limit.UnregClassOn`'s three size fields
`hL2`, `hfin`, `hbound` all follow.

    ∑ₖ ∫_ξ ⟨k,ξ⟩^{2σ} ‖physCoeff u k ξ‖² dξ
      ≤ (1 + 2d)^n (2π)^d ( ‖u‖²_{L²} + ∑ᵢ‖∂_{xᵢ}^n u‖²_{L²} + ∑ᵢ‖∂_{vᵢ}^n u‖²_{L²} ) ,

for any real weight order `σ ≤ n`.

## Why this route, and what it costs

The obvious alternative — a pointwise envelope `⟨k,ξ⟩^{2N}‖physCoeff u‖ ≤ C·(L¹ norms)`, which
`Physical/Envelope.lean` lands — is **not affordable at the order the class fields need**.  Its
`L²` consequence requires `∑ₖ∫⟨k,ξ⟩^{2σ-4N} < ∞`, i.e. `2N > σ + d`, so at `σ = 5d + 6` it asks
for `6d + 7` derivatives where `Limit.physClassFloorK d = 5d + 6` is what the class supplies.

The Plancherel route costs **exactly `σ` derivatives and not one more**, because the weight
enters squared: `(⟨k,ξ⟩^σ)² = ⟨k,ξ⟩^{2σ}`, and `Limit.mixedBracket_pow_le_sum_coord_pow` splits
`⟨k,ξ⟩^{2n}` into the `2d + 1` pure coordinate powers `kᵢ^{2n}`, `ξᵢ^{2n}` — each of which
*factors* as the square of `kᵢ^{n}`, `ξᵢ^{n}`, i.e. as the square of one multiplier at order `n`.
So `n = σ` and the derivatives are of order `σ`.  That is the whole reason the mixed Plancherel
bridge was worth building.

Only **pure one-directional** derivatives appear, as in the envelope route; no mixed multi-index
and no multinomial expansion.

## Main declarations

* `Limit.PhysL2Data` — the four-field bundle `Limit.mixedCoeffSquare_physCoeff` consumes
  (continuity, fibrewise periodicity, `L¹`, `L²`).
* `Limit.weightedCoeffSq_le_of_pointwise` — the `ℝ≥0∞` bookkeeping: a pointwise bound by
  `2d + 1` coefficient squares integrates and sums.
* `Limit.sobolevWeight_sq_mul_le` — the pointwise bound itself, where the two multipliers are
  spent.
* `Limit.weightedCoeffSq_physCoeff_le` — **the deliverable.**

## Regime

Every `d`, every `n : ℕ` and every real `σ ≤ n`; `u` and its `2d` pure derivatives
of order `n` continuous, fibrewise `2π`-periodic, integrable and `L²` on `Q_d × ℝ^d`, and the two
multiplier identities available at order `n`.

## Fidelity

Helpers; no source label, hence no `alignment:` row.  Feeds blueprint items 19.21–19.23 of
`_formalization/r10_physical_uniqueness.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## The Plancherel-ready bundle -/

/-- The four hypotheses `Limit.mixedCoeffSquare_physCoeff` asks of a function on `Q_d × ℝ^d`,
in one object: continuity, fibrewise `2π`-periodicity in position, integrability, and `L²`. -/
structure PhysL2Data (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop where
  /-- `u` is jointly continuous. -/
  continuous : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2
  /-- Every velocity fibre is `2π`-periodic in position. -/
  periodic : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v
  /-- `u` is integrable on `Q_d × ℝ^d`. -/
  integrable : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
    (physProdMeasure d)
  /-- `u` is square-integrable on `Q_d × ℝ^d`. -/
  memLp : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) 2 (physProdMeasure d)

/-- The mixed Plancherel identity, read off the bundle. -/
theorem PhysL2Data.mixedCoeffSquare {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : PhysL2Data u) :
    FieldTrace.mixedCoeffSquare (physCoeff u)
      = ENNReal.ofReal ((2 * Real.pi) ^ d)
        * ∫⁻ p : X d × EuclideanSpace ℝ (Fin d), ‖u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d) :=
  mixedCoeffSquare_physCoeff h.continuous h.periodic h.integrable h.memLp

/-- Each coefficient fibre is continuous, hence measurable — what the `∫⁻` bookkeeping needs. -/
theorem PhysL2Data.aemeasurable_enorm_sq {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : PhysL2Data u) (k : LatticeVec d) :
    AEMeasurable (fun xi : EuclideanSpace ℝ (Fin d) => ‖physCoeff u k xi‖ₑ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (((continuous_physCoeff_of_integrable h.integrable k).enorm).aemeasurable).pow_const 2

/-! ## The `ℝ≥0∞` bookkeeping -/

/-- **A pointwise bound by `2d + 1` coefficient squares integrates and sums.**  Pure
`ℝ≥0∞` bookkeeping: `lintegral_mono`, `ENNReal.tsum_le_tsum`, and the additivity that
a.e.-measurability licenses.

Regime: every `d`, every weight, every constant `C ≥ 0`, every three families with measurable
fibres. -/
theorem weightedCoeffSq_le_of_pointwise {a : MixedCoeffField d d}
    {b c : Fin d → MixedCoeffField d d} {W : MixedWeight d d} {C : ℝ}
    (hma : ∀ k : LatticeVec d, AEMeasurable
      (fun xi : EuclideanSpace ℝ (Fin d) => ‖a k xi‖ₑ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmb : ∀ (i : Fin d) (k : LatticeVec d), AEMeasurable
      (fun xi : EuclideanSpace ℝ (Fin d) => ‖b i k xi‖ₑ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmc : ∀ (i : Fin d) (k : LatticeVec d), AEMeasurable
      (fun xi : EuclideanSpace ℝ (Fin d) => ‖c i k xi‖ₑ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hpt : ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (W k xi) ^ 2 * ‖a k xi‖ₑ ^ 2
        ≤ ENNReal.ofReal C * (‖a k xi‖ₑ ^ 2
            + (∑ i : Fin d, ‖b i k xi‖ₑ ^ 2) + ∑ i : Fin d, ‖c i k xi‖ₑ ^ 2)) :
    weightedCoeffSq W (mixedCoeffUncurry a)
      ≤ ENNReal.ofReal C * (FieldTrace.mixedCoeffSquare a
          + (∑ i : Fin d, FieldTrace.mixedCoeffSquare (b i))
          + ∑ i : Fin d, FieldTrace.mixedCoeffSquare (c i)) := by
  classical
  -- the fibre integral of the right-hand side, split
  have hsplit : ∀ k : LatticeVec d,
      (∫⁻ xi : EuclideanSpace ℝ (Fin d), (‖a k xi‖ₑ ^ 2
          + (∑ i : Fin d, ‖b i k xi‖ₑ ^ 2) + ∑ i : Fin d, ‖c i k xi‖ₑ ^ 2))
        = (∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖a k xi‖ₑ ^ 2)
          + (∑ i : Fin d, ∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖b i k xi‖ₑ ^ 2)
          + ∑ i : Fin d, ∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖c i k xi‖ₑ ^ 2 := by
    intro k
    have hb : (∫⁻ xi : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, ‖b i k xi‖ₑ ^ 2)
        = ∑ i : Fin d, ∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖b i k xi‖ₑ ^ 2 :=
      lintegral_finsetSum' _ fun i _ => hmb i k
    have hc : (∫⁻ xi : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, ‖c i k xi‖ₑ ^ 2)
        = ∑ i : Fin d, ∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖c i k xi‖ₑ ^ 2 :=
      lintegral_finsetSum' _ fun i _ => hmc i k
    have hab : AEMeasurable (fun xi : EuclideanSpace ℝ (Fin d) =>
        ‖a k xi‖ₑ ^ 2 + ∑ i : Fin d, ‖b i k xi‖ₑ ^ 2) volume :=
      (hma k).add (Finset.aemeasurable_fun_sum _ fun i _ => hmb i k)
    rw [lintegral_add_left' hab _, lintegral_add_left' (hma k) _, hb, hc]
  -- the `k`-sum of the right-hand side
  have hsum : (∑' k : LatticeVec d,
        ((∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖a k xi‖ₑ ^ 2)
          + (∑ i : Fin d, ∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖b i k xi‖ₑ ^ 2)
          + ∑ i : Fin d, ∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖c i k xi‖ₑ ^ 2))
      = FieldTrace.mixedCoeffSquare a
        + (∑ i : Fin d, FieldTrace.mixedCoeffSquare (b i))
        + ∑ i : Fin d, FieldTrace.mixedCoeffSquare (c i) := by
    rw [ENNReal.tsum_add, ENNReal.tsum_add]
    congr 1
    · congr 1
      · rw [FieldTrace.mixedCoeffSquare_eq_tsum_lintegral]
        rfl
      · rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [FieldTrace.mixedCoeffSquare_eq_tsum_lintegral (b i)]
        rfl
    · rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [FieldTrace.mixedCoeffSquare_eq_tsum_lintegral (c i)]
      rfl
  calc weightedCoeffSq W (mixedCoeffUncurry a)
      = ∑' k : LatticeVec d, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (W k xi) ^ 2 * ‖a k xi‖ₑ ^ 2 := rfl
    _ ≤ ∑' k : LatticeVec d, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal C * (‖a k xi‖ₑ ^ 2
            + (∑ i : Fin d, ‖b i k xi‖ₑ ^ 2) + ∑ i : Fin d, ‖c i k xi‖ₑ ^ 2) :=
        ENNReal.tsum_le_tsum fun k => lintegral_mono fun xi => hpt k xi
    _ = ENNReal.ofReal C * ∑' k : LatticeVec d, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          (‖a k xi‖ₑ ^ 2
            + (∑ i : Fin d, ‖b i k xi‖ₑ ^ 2) + ∑ i : Fin d, ‖c i k xi‖ₑ ^ 2) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun k => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C * (FieldTrace.mixedCoeffSquare a
          + (∑ i : Fin d, FieldTrace.mixedCoeffSquare (b i))
          + ∑ i : Fin d, FieldTrace.mixedCoeffSquare (c i)) := by
        rw [← hsum]
        exact congrArg _ (tsum_congr hsplit)

/-! ## The pointwise bound -/

/-- **The pointwise bound, where the two multipliers are spent.**

    ⟨k,ξ⟩^{2σ}‖physCoeff u k ξ‖²
      ≤ (1+2d)^n (‖physCoeff u k ξ‖² + ∑ᵢ‖physCoeff (∂_{xᵢ}^n u) k ξ‖²
                                      + ∑ᵢ‖physCoeff (∂_{vᵢ}^n u) k ξ‖²) .

The weight enters *squared*, so `Limit.mixedBracket_pow_le_sum_coord_pow` at exponent `2n` is
what applies, and each of its pure coordinate powers `kᵢ^{2n}`, `ξᵢ^{2n}` factors as the square of
one multiplier at order `n`.  That is why the derivative order is `n = σ` and not `2σ`.

Regime: every `d`, `n`, `k`, `ξ`, and every real `σ ≤ n` (no lower bound on `σ` is used:
the bracket is at least `1`, so a smaller exponent is a smaller weight). -/
theorem sobolevWeight_sq_mul_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (n : ℕ) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ))
    (hmx : ∀ (i : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      physCoeff (iteratedPositionDeriv i n u) k xi
        = (Complex.I * ((k i : ℝ) : ℂ)) ^ n * physCoeff u k xi)
    (hmv : ∀ (i : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      physCoeff (iteratedVelocityDeriv i n u) k xi
        = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n * physCoeff u k xi)
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (sobolevWeight σ k xi) ^ 2 * ‖physCoeff u k xi‖ₑ ^ 2
      ≤ ENNReal.ofReal (((1 + 2 * d : ℕ) : ℝ) ^ n)
        * (‖physCoeff u k xi‖ₑ ^ 2
            + (∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ₑ ^ 2)
            + ∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ₑ ^ 2) := by
  classical
  have hA0 : (0 : ℝ) ≤ ‖physCoeff u k xi‖ := norm_nonneg _
  have hbr : (1 : ℝ) ≤ mixedBracket k xi := one_le_mixedBracket k xi
  have hbrpos : (0 : ℝ) < mixedBracket k xi := lt_of_lt_of_le zero_lt_one hbr
  -- the weight, squared, is a bracket power at the *even* exponent
  have hwsq : (sobolevWeight σ k xi) ^ 2 = mixedBracket k xi ^ (2 * σ) := by
    rw [sobolevWeight_apply, ← Real.rpow_natCast (mixedBracket k xi ^ σ) 2,
      ← Real.rpow_mul hbrpos.le]
    congr 1
    push_cast
    ring
  have hle1 : mixedBracket k xi ^ (2 * σ) ≤ mixedBracket k xi ^ ((2 * n : ℕ) : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hbr ?_
    push_cast
    linarith
  have hnat : mixedBracket k xi ^ ((2 * n : ℕ) : ℝ) = mixedBracket k xi ^ (2 * n : ℕ) :=
    Real.rpow_natCast _ _
  have harith := mixedBracket_pow_le_sum_coord_pow (d := d) n k xi
  -- the two multipliers, squared
  have habs : ∀ r : ℝ, |r| ^ (n * 2) = r ^ (2 * n) := by
    intro r
    rw [mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
  have hxnorm : ∀ i : Fin d,
      ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ ^ 2
        = ((k i : ℝ)) ^ (2 * n) * ‖physCoeff u k xi‖ ^ 2 := by
    intro i
    have h1 : ‖physCoeff (iteratedPositionDeriv i n u) k xi‖
        = |((k i : ℤ) : ℝ)| ^ n * ‖physCoeff u k xi‖ := by
      rw [hmx i k xi, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [h1, mul_pow, ← pow_mul, habs]
  have hvnorm : ∀ i : Fin d,
      ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ ^ 2
        = (xi i) ^ (2 * n) * ‖physCoeff u k xi‖ ^ 2 := by
    intro i
    have h1 : ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖
        = |xi i| ^ n * ‖physCoeff u k xi‖ := by
      rw [hmv i k xi, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [h1, mul_pow, ← pow_mul, habs]
  -- the real inequality
  have hreal : (sobolevWeight σ k xi) ^ 2 * ‖physCoeff u k xi‖ ^ 2
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ n
        * (‖physCoeff u k xi‖ ^ 2
            + (∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ ^ 2)
            + ∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ ^ 2) := by
    have hA2 : (0 : ℝ) ≤ ‖physCoeff u k xi‖ ^ 2 := sq_nonneg _
    have hstep : (sobolevWeight σ k xi) ^ 2
        ≤ ((1 + 2 * d : ℕ) : ℝ) ^ n
          * (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * n)) + ∑ i : Fin d, (xi i) ^ (2 * n)) := by
      rw [hwsq]
      exact hle1.trans ((le_of_eq hnat).trans harith)
    have hmul := mul_le_mul_of_nonneg_right hstep hA2
    refine hmul.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun i _ => hxnorm i), Finset.sum_congr rfl (fun i _ => hvnorm i),
      ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  -- transport to `ℝ≥0∞`
  have hwnn : (0 : ℝ) ≤ sobolevWeight σ k xi := (sobolevWeight_pos σ k xi).le
  have hsq : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    intro z
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg z)]
  have hY : (∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ₑ ^ 2)
      = ENNReal.ofReal (∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => hsq _
  have hZ : (∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ₑ ^ 2)
      = ENNReal.ofReal (∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => hsq _
  have hY0 : (0 : ℝ) ≤ ∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ0 : (0 : ℝ) ≤ ∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hLHS : ENNReal.ofReal (sobolevWeight σ k xi) ^ 2 * ‖physCoeff u k xi‖ₑ ^ 2
      = ENNReal.ofReal ((sobolevWeight σ k xi) ^ 2 * ‖physCoeff u k xi‖ ^ 2) := by
    rw [← ENNReal.ofReal_pow hwnn, hsq (physCoeff u k xi),
      ← ENNReal.ofReal_mul (pow_nonneg hwnn 2)]
  have hRHS : ENNReal.ofReal (((1 + 2 * d : ℕ) : ℝ) ^ n)
        * (‖physCoeff u k xi‖ₑ ^ 2
            + (∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ₑ ^ 2)
            + ∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ₑ ^ 2)
      = ENNReal.ofReal (((1 + 2 * d : ℕ) : ℝ) ^ n
          * (‖physCoeff u k xi‖ ^ 2
              + (∑ i : Fin d, ‖physCoeff (iteratedPositionDeriv i n u) k xi‖ ^ 2)
              + ∑ i : Fin d, ‖physCoeff (iteratedVelocityDeriv i n u) k xi‖ ^ 2)) := by
    rw [hsq (physCoeff u k xi), hY, hZ,
      ← ENNReal.ofReal_add (sq_nonneg _) hY0,
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) hY0) hZ0,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hLHS, hRHS]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ## The deliverable -/

/-- **The weighted coefficient square of the physical analysis map.**

    ∑ₖ ∫_ξ ⟨k,ξ⟩^{2σ}‖physCoeff u k ξ‖² dξ
      ≤ (1+2d)^n (2π)^d ( ∫‖u‖² + ∑ᵢ∫‖∂_{xᵢ}^n u‖² + ∑ᵢ∫‖∂_{vᵢ}^n u‖² ) ,

for every real `σ` with `0 ≤ σ ≤ n`.  The constant depends on `d` and `n` alone and is bound
outside every quantifier.

Regime: every `d`, `n`, every real `σ ≤ n`; `u` and its `2d` pure derivatives of order `n` in
`Limit.PhysL2Data`, with the two multiplier identities at order `n`. -/
theorem weightedCoeffSq_physCoeff_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (n : ℕ) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ))
    (hu : PhysL2Data u)
    (hx : ∀ i : Fin d, PhysL2Data (iteratedPositionDeriv i n u))
    (hv : ∀ i : Fin d, PhysL2Data (iteratedVelocityDeriv i n u))
    (hmx : ∀ (i : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      physCoeff (iteratedPositionDeriv i n u) k xi
        = (Complex.I * ((k i : ℝ) : ℂ)) ^ n * physCoeff u k xi)
    (hmv : ∀ (i : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      physCoeff (iteratedVelocityDeriv i n u) k xi
        = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n * physCoeff u k xi) :
    weightedCoeffSq (sobolevWeight σ) (mixedCoeffUncurry (physCoeff u))
      ≤ ENNReal.ofReal (((1 + 2 * d : ℕ) : ℝ) ^ n) * ENNReal.ofReal ((2 * Real.pi) ^ d)
        * ((∫⁻ p : X d × EuclideanSpace ℝ (Fin d), ‖u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d))
          + (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
              ‖iteratedPositionDeriv i n u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d))
          + ∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
              ‖iteratedVelocityDeriv i n u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d)) := by
  classical
  have hmain := weightedCoeffSq_le_of_pointwise
    (a := physCoeff u)
    (b := fun i => physCoeff (iteratedPositionDeriv i n u))
    (c := fun i => physCoeff (iteratedVelocityDeriv i n u))
    (W := sobolevWeight σ) (C := ((1 + 2 * d : ℕ) : ℝ) ^ n)
    hu.aemeasurable_enorm_sq (fun i => (hx i).aemeasurable_enorm_sq)
    (fun i => (hv i).aemeasurable_enorm_sq)
    (sobolevWeight_sq_mul_le n hσn hmx hmv)
  refine hmain.trans (le_of_eq ?_)
  rw [hu.mixedCoeffSquare]
  rw [Finset.sum_congr rfl (fun i _ => (hx i).mixedCoeffSquare),
    Finset.sum_congr rfl (fun i _ => (hv i).mixedCoeffSquare),
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end

end Limit

end LandauDamping
