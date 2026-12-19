import LandauDamping.Limit.EquilibriumBridge.PhysicalDatum
import LandauDamping.Gevrey.Background.Equilibrium.Bounds

/-!
# `Limit.AnalyticMomentDatum` from an arbitrary smooth velocity profile

`EquilibriumBridge/PhysicalDatum.lean` builds the datum at one concrete profile, the Gaussian
`f̂⁰(η) = e^{-‖η‖²/2}`. This file keeps that file's *structure* and drops its *function*: for an
arbitrary `C^∞` profile `G : X d → ℂ` — which downstream is `𝓕 f⁰` for a Schwartz physical `f⁰` —

    momentFamilyOfProfile G α k := 1_{k=0}·(−i)^{|α|}·∂^α G

is a velocity-moment family, and all four fields of `Limit.AnalyticMomentDatum` hold as soon as
`G`'s coordinate derivatives up to order `q+1` satisfy cleanLD's own displayed `L²` finiteness
`AnalyticProfileL2`.

## What each field costs, and where the one radius margin comes from

* `hvel`, `hhom` — pure calculus and the mode cutoff: multi-index additivity
  (`CoordSobolev.iteratedCoordDerivX_add`, which needs only `C^∞`) and `i^{|α|}(−i)^{|α|} = 1`.
  **No decay is used.**
* `hL2` — cleanLD's own hypothesis, at a radius `λ ≤ λ₀`, verbatim.
* `hreg` — the `S3RegX` bundle for `Ψ·(f0 β)`. Leibniz against the landed weight-derivative bound
  reduces every derivative of the product to `e^{λ⟨ζ⟩}‖∂^μ G‖` with `|μ| ≤ q + 1`, exactly
  cleanLD's `M₀`; that function must be in **`L¹ ∩ L²`**.

  The `L²` half costs nothing (`e^{λ⟨ζ⟩} ≤ e^{λ}e^{λ‖ζ‖}`, `λ ≤ λ₀`). **The `L¹` half genuinely
  costs a radius margin `λ < λ₀`**, and that is not an artefact of this proof: for
  `F(η) = e^{-λ₀⟨η⟩}⟨η⟩^{-(d+1)/2}` — a Schwartz function — `e^{λ₀‖η‖}F` is in `L²` (and so is
  every derivative) while `e^{λ₀⟨η⟩}F = ⟨η⟩^{-(d+1)/2}` is **not** in `L¹` for `d ≥ 1`. So no
  amount of Schwartz decay upgrades cleanLD's displayed `L²` bound at `λ₀` to the `L¹` bound at
  `λ₀`; a strictly smaller radius is necessary. At `λ < λ₀` it is immediate, by Cauchy–Schwarz
  against `e^{-(λ₀-λ)⟨·⟩}` (`Background.integrable_exp_neg_mul_jbr`).

  cleanLD's own `λ₀ > λ₁ > λ₂ > 0` supplies the margin, so nothing downstream is lost; see
  `_formalization/deferrals.yaml#MATH-R3-hreg-radius-margin`.

## Interval and regime

No time variable, no `ε`, no `LDParameters`. Every dimension `d`, every `q : ℕ`, every mode, and
every pair `0 ≤ λ < λ₀`. Global on `X d`.

## Faithfulness

`helper` throughout — no labelled source statement is formalized here. This is the
profile-independent skeleton of `EquilibriumBridge/PhysicalDatum.lean`, whose Gaussian instance is
recovered as `Limit.gaussianMomentFamily_eq_momentFamilyOfProfile`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## The family attached to a profile -/

/-- **The velocity-moment family of a velocity profile.**

`f0 α k := 1_{k=0}·(−i)^{|α|}·∂^α_ζ G`, the unique spatially homogeneous family satisfying
`ass:P07-f0`'s naming identity `∂^α (f0 β)_k = i^{|α|}(f0 (α+β))_k` with zeroth moment `G`. The
mode cutoff is a **real** scalar, which is what keeps every derivative computation below free of a
case split (`Limit.isVelocityMomentFamily_gaussian`'s own design point). -/
noncomputable def momentFamilyOfProfile (G : X d → ℂ) : (Fin d → ℕ) → MixedCoeffField d d :=
  fun α k => zeroModeIndicator k •
    fun η : EuclideanSpace ℝ (Fin d) =>
      (-Complex.I) ^ (∑ i, α i) * iteratedCoordDerivX α G (euclideanToX η)

theorem momentFamilyOfProfile_apply (G : X d → ℂ) (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    momentFamilyOfProfile G α k η
      = zeroModeIndicator k •
          ((-Complex.I) ^ (∑ i, α i) * iteratedCoordDerivX α G (euclideanToX η)) := rfl

/-- The Gaussian family of `Limit/AdmissibleWitness.lean` is this construction at the Gaussian
profile — definitionally, so the two developments cannot drift. -/
theorem gaussianMomentFamily_eq_momentFamilyOfProfile :
    gaussianMomentFamily d = momentFamilyOfProfile (witnessGaussianX d) := rfl

/-- The family on the chart: a constant times a coordinate derivative of the profile. -/
theorem momentFamilyOfProfile_comp_xToEuclidean (G : X d → ℂ) (β : Fin d → ℕ)
    (k : LatticeVec d) :
    (fun ζ : X d => momentFamilyOfProfile G β k (xToEuclidean ζ))
      = fun ζ : X d => (((zeroModeIndicator k : ℝ) : ℂ) * (-Complex.I) ^ (∑ i, β i))
          * iteratedCoordDerivX β G ζ := by
  funext ζ
  rw [momentFamilyOfProfile_apply, euclideanToX_xToEuclidean, Complex.real_smul, mul_assoc]

/-- The zero-mode fibre, with the cutoff evaluated. -/
theorem momentFamilyOfProfile_zero_comp (G : X d → ℂ) (β : Fin d → ℕ) :
    (fun ζ : X d => momentFamilyOfProfile G β (0 : LatticeVec d) (xToEuclidean ζ))
      = fun ζ : X d => (-Complex.I) ^ (∑ i, β i) * iteratedCoordDerivX β G ζ := by
  funext ζ
  rw [congrFun (momentFamilyOfProfile_comp_xToEuclidean G β (0 : LatticeVec d)) ζ,
    zeroModeIndicator_zero]
  simp

/-- **`AnalyticMomentDatum.hhom`** — spatial homogeneity, by construction. -/
theorem momentFamilyOfProfile_of_ne (G : X d → ℂ) (β : Fin d → ℕ) {k : LatticeVec d}
    (hk : k ≠ 0) (η : EuclideanSpace ℝ (Fin d)) : momentFamilyOfProfile G β k η = 0 := by
  rw [momentFamilyOfProfile_apply, zeroModeIndicator_of_ne hk]
  simp

/-! ## `hvel`: the naming equation at two levels -/

/-- `i^{|α|}·(−i)^{|α|+|β|} = (−i)^{|β|}`, the only algebra `hvel` needs. -/
private theorem I_pow_mul_negI_pow' (m n : ℕ) :
    Complex.I ^ m * (-Complex.I) ^ (m + n) = (-Complex.I) ^ n := by
  have hunit : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc Complex.I ^ m * (-Complex.I) ^ (m + n)
      = (Complex.I ^ m * (-Complex.I) ^ m) * (-Complex.I) ^ n := by rw [pow_add]; ring
    _ = (-Complex.I) ^ n := by rw [← mul_pow, hunit, one_pow, one_mul]

/-- **`AnalyticMomentDatum.hvel` for `momentFamilyOfProfile`, at both levels**:

    ∂^α (f0 β)_k = i^{|α|} (f0 (α+β))_k .

Only `C^∞` of the profile is used — no decay, no radius. -/
theorem iteratedCoordDerivX_momentFamilyOfProfile {G : X d → ℂ} (hG : ContDiff ℝ ∞ G)
    (α β : Fin d → ℕ) (k : LatticeVec d) :
    iteratedCoordDerivX α (fun ζ : X d => momentFamilyOfProfile G β k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * momentFamilyOfProfile G (α + β) k (xToEuclidean ζ) := by
  have hsum : (∑ i, (α + β) i) = (∑ i, α i) + (∑ i, β i) := by
    simp only [Pi.add_apply]
    exact Finset.sum_add_distrib
  rw [momentFamilyOfProfile_comp_xToEuclidean G β k,
    iteratedCoordDerivX_const_mul_complex α
      (((zeroModeIndicator k : ℝ) : ℂ) * (-Complex.I) ^ (∑ i, β i))
      (contDiff_iteratedCoordDerivX β hG)]
  funext ζ
  rw [congrFun (momentFamilyOfProfile_comp_xToEuclidean G (α + β) k) ζ,
    ← iteratedCoordDerivX_add α β hG, hsum,
    ← I_pow_mul_negI_pow' (∑ i, α i) (∑ i, β i)]
  ring

/-! ## The two weighted decay hypotheses -/

/-- **cleanLD's displayed finiteness, on the chart.** Every coordinate derivative of the profile
up to order `M`, weighted by `e^{λ‖·‖}`, is square-integrable. This is not an addition to cleanLD:
its displayed bound *asserts* these `L²` norms are finite (see `AnalyticMomentDatum.hL2`). -/
def AnalyticProfileL2 (M : ℕ) (lam : ℝ) (G : X d → ℂ) : Prop :=
  ∀ μ : Fin d → ℕ, (∑ i, μ i) ≤ M →
    Integrable (fun ζ : X d =>
      (Real.exp (lam * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2)

/-- `e^{-c⟨ζ⟩}` is integrable on the chart, for `0 < c` — the landed
`Background.integrable_exp_neg_mul_jbr` transported along the measure-preserving re-norming. This
is the **only** place the radius margin is spent. -/
theorem integrable_expNegMulJbr_chart {c : ℝ} (hc : 0 < c) :
    Integrable (fun ζ : X d => Real.exp (-c * jbr (xToEuclidean ζ))) volume := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have h := ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb
    (g := fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-c * jbr ξ))).mpr
    (Background.integrable_exp_neg_mul_jbr hc)
  simpa only [Function.comp_def, neg_mul] using h

/-- Continuity of the weighted derivative, for the measurability side conditions. -/
theorem continuous_expMulJbr_mul_profileDeriv (lam : ℝ) {G : X d → ℂ} (hG : ContDiff ℝ ∞ G)
    (μ : Fin d → ℕ) :
    Continuous (fun ζ : X d =>
      Real.exp (lam * jbr (xToEuclidean ζ)) * ‖iteratedCoordDerivX μ G ζ‖) := by
  have hjbr : Continuous (fun ζ : X d => jbr (xToEuclidean ζ)) :=
    continuous_jbr_euclid.comp (piLpCLE d).symm.continuous
  exact (Real.continuous_exp.comp (hjbr.const_mul lam)).mul
    (contDiff_iteratedCoordDerivX μ hG).continuous.norm

/-- **`L²` at the analytic weight, with no radius margin.** `e^{λ⟨ζ⟩} ≤ e^{λ}e^{λ₀‖ζ‖}` for
`0 ≤ λ ≤ λ₀`, so cleanLD's displayed `L²` finiteness gives this directly. -/
theorem memLp_expMulJbr_mul_profileDeriv {lam lam0 : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ lam0)
    {G : X d → ℂ} (hG : ContDiff ℝ ∞ G) {μ : Fin d → ℕ}
    (hint : Integrable (fun ζ : X d =>
      (Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2)) :
    MemLp (fun ζ : X d =>
      Real.exp (lam * jbr (xToEuclidean ζ)) * ‖iteratedCoordDerivX μ G ζ‖) 2
      (volume : Measure (X d)) := by
  have hcont := continuous_expMulJbr_mul_profileDeriv lam hG μ
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (hint.const_mul (Real.exp lam ^ 2)).mono'
    ((hcont.norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun ζ => ?_)
  have hX : (0 : ℝ) ≤ ‖iteratedCoordDerivX μ G ζ‖ := norm_nonneg _
  have hbr : Real.exp (lam * jbr (xToEuclidean ζ))
      ≤ Real.exp lam * Real.exp (lam0 * ‖xToEuclidean ζ‖) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : jbr (xToEuclidean ζ) ≤ 1 + ‖xToEuclidean ζ‖ := jbr_le_one_add_norm _
    have h2 : lam * jbr (xToEuclidean ζ) ≤ lam * (1 + ‖xToEuclidean ζ‖) :=
      mul_le_mul_of_nonneg_left h1 hlam
    have h3 : lam * ‖xToEuclidean ζ‖ ≤ lam0 * ‖xToEuclidean ζ‖ :=
      mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    nlinarith [h2, h3]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (Real.exp (lam * jbr (xToEuclidean ζ)) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2
      ≤ ((Real.exp lam * Real.exp (lam0 * ‖xToEuclidean ζ‖))
          * ‖iteratedCoordDerivX μ G ζ‖) ^ 2 := by gcongr
    _ = Real.exp lam ^ 2
          * (Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2 := by ring

/-- **`L¹` at the analytic weight, at the cost of a strictly smaller radius.**

Cauchy–Schwarz against `e^{λ⟨ζ⟩ − λ₀‖ζ‖} ≤ e^{λ₀}e^{−(λ₀−λ)⟨ζ⟩}`, whose square is integrable by
`integrable_expNegMulJbr_chart`. The strict inequality `λ < λ₀` is **necessary**, not an artefact:
see the module docstring's counterexample. -/
theorem integrable_expMulJbr_mul_profileDeriv {lam lam0 : ℝ} (hlam : 0 ≤ lam) (hlt : lam < lam0)
    {G : X d → ℂ} (hG : ContDiff ℝ ∞ G) {μ : Fin d → ℕ}
    (hint : Integrable (fun ζ : X d =>
      (Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2)) :
    Integrable (fun ζ : X d =>
      Real.exp (lam * jbr (xToEuclidean ζ)) * ‖iteratedCoordDerivX μ G ζ‖) := by
  have hjbr : Continuous (fun ζ : X d => jbr (xToEuclidean ζ)) :=
    continuous_jbr_euclid.comp (piLpCLE d).symm.continuous
  have hnorm : Continuous (fun ζ : X d => ‖xToEuclidean ζ‖) :=
    continuous_norm.comp (piLpCLE d).symm.continuous
  -- the Cauchy--Schwarz partner, carrying the whole radius margin
  have hwcont : Continuous (fun ζ : X d =>
      Real.exp (lam * jbr (xToEuclidean ζ) - lam0 * ‖xToEuclidean ζ‖)) :=
    Real.continuous_exp.comp ((hjbr.const_mul lam).sub (hnorm.const_mul lam0))
  have hw2 : MemLp (fun ζ : X d =>
      Real.exp (lam * jbr (xToEuclidean ζ) - lam0 * ‖xToEuclidean ζ‖)) 2
      (volume : Measure (X d)) := by
    rw [memLp_two_iff_integrable_sq_norm hwcont.aestronglyMeasurable]
    refine ((integrable_expNegMulJbr_chart (d := d) (c := 2 * (lam0 - lam))
        (by linarith)).const_mul (Real.exp (2 * lam0))).mono'
      ((hwcont.norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun ζ => ?_)
    have hbr : jbr (xToEuclidean ζ) ≤ 1 + ‖xToEuclidean ζ‖ := jbr_le_one_add_norm _
    have hsq : ‖Real.exp (lam * jbr (xToEuclidean ζ) - lam0 * ‖xToEuclidean ζ‖)‖ ^ 2
        = Real.exp (2 * (lam * jbr (xToEuclidean ζ) - lam0 * ‖xToEuclidean ζ‖)) := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 1
    rw [Real.norm_of_nonneg (by positivity), hsq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlam0pos : (0 : ℝ) < lam0 := lt_of_le_of_lt hlam hlt
    have hle : lam0 * (jbr (xToEuclidean ζ) - 1) ≤ lam0 * ‖xToEuclidean ζ‖ :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0pos.le
    nlinarith [hle]
  -- cleanLD's own square-integrable factor
  have hgcont : Continuous (fun ζ : X d =>
      Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) :=
    (Real.continuous_exp.comp (hnorm.const_mul lam0)).mul
      (contDiff_iteratedCoordDerivX μ hG).continuous.norm
  have hg2 : MemLp (fun ζ : X d =>
      Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) 2
      (volume : Measure (X d)) := by
    rw [memLp_two_iff_integrable_sq_norm hgcont.aestronglyMeasurable]
    refine hint.congr (Filter.Eventually.of_forall fun ζ => ?_)
    change (Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2
        = ‖Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖‖ ^ 2
    rw [Real.norm_of_nonneg (by positivity)]
  have hmul := hw2.integrable_mul hg2
  refine hmul.congr (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ## `hreg`: the `S3RegX` bundle for the weighted fibres -/

/-- The order bookkeeping behind `hreg`: a Leibniz term `∂^{γ-δ+β}` at `|γ| ≤ q` and `|β| ≤ 1`
sits at order `≤ q + 1`, which is exactly cleanLD's `M₀`. -/
theorem sum_sub_add_le {q : ℕ} {γ δ β : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ q)
    (hβ : (∑ i, β i) ≤ 1) : (∑ i, (γ - δ + β) i) ≤ q + 1 := by
  have hsplit : (∑ i, (γ - δ + β) i) = (∑ i, (γ i - δ i)) + ∑ i, β i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    exact Finset.sum_add_distrib
  have hsub : (∑ i, (γ i - δ i)) ≤ ∑ i, γ i :=
    Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  omega

/-- The pointwise Leibniz bound behind `hreg`: every derivative of `Ψ·(f0 β)` is a finite sum of
`e^{λ⟨ζ⟩}‖∂^μ G(ζ)‖`, the weight-derivative bound supplying each `∂^δ Ψ ≤ C_δ Ψ`. -/
theorem norm_iteratedCoordDerivX_weight_mul_profile_le {lam : ℝ} {G : X d → ℂ}
    (hG : ContDiff ℝ ∞ G) (β γ : Fin d → ℕ) (ζ : X d)
    (hWcd : ContDiff ℝ ∞ (fun z : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)))
    (hGcd : ContDiff ℝ ∞ (fun z : X d => (-Complex.I) ^ (∑ i, β i)
      * iteratedCoordDerivX β G z)) :
    ‖iteratedCoordDerivX γ (fun z : X d =>
        ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)
          * ((-Complex.I) ^ (∑ i, β i) * iteratedCoordDerivX β G z)) ζ‖
      ≤ ∑ δ ∈ Finset.Iic γ,
          ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam 1 0)
            * (Real.exp (lam * jbr (xToEuclidean ζ))
                * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖) := by
  refine (CoordSobolev.norm_iteratedCoordDerivX_mul_le γ hWcd hGcd ζ).trans ?_
  refine Finset.sum_le_sum fun δ _ => ?_
  have hW := norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le (mu := lam) (p := 1)
    (r := 0) le_rfl (0 : LatticeVec d) δ ζ
  rw [sobolevGevreyWeight_zero_analytic] at hW
  have hGd : ‖iteratedCoordDerivX (γ - δ) (fun z : X d => (-Complex.I) ^ (∑ i, β i)
        * iteratedCoordDerivX β G z) ζ‖
      = ‖iteratedCoordDerivX (γ - δ + β) G ζ‖ := by
    rw [iteratedCoordDerivX_const_mul_complex (γ - δ) ((-Complex.I) ^ (∑ i, β i))
      (contDiff_iteratedCoordDerivX β hG)]
    simp only [← iteratedCoordDerivX_add (γ - δ) β hG, norm_mul, norm_pow, norm_neg,
      Complex.norm_I, one_pow, one_mul]
  have hchoose : (0 : ℝ) ≤ ∏ j, (Nat.choose (γ j) (δ j) : ℝ) := by positivity
  have hexp : (0 : ℝ) ≤ Real.exp (lam * jbr (xToEuclidean ζ)) := Real.exp_nonneg _
  have hconst : (0 : ℝ) < symbolDerivConst (∑ j, δ j) lam 1 0 := symbolDerivConst_pos _ _ _ _
  calc (∏ j, (Nat.choose (γ j) (δ j) : ℝ))
        * ‖iteratedCoordDerivX δ (fun z : X d =>
            ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)) ζ‖
        * ‖iteratedCoordDerivX (γ - δ) (fun z : X d => (-Complex.I) ^ (∑ i, β i)
            * iteratedCoordDerivX β G z) ζ‖
      = (∏ j, (Nat.choose (γ j) (δ j) : ℝ))
        * ‖iteratedCoordDerivX δ (fun z : X d =>
            ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)) ζ‖
        * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖ := by rw [hGd]
    _ ≤ (∏ j, (Nat.choose (γ j) (δ j) : ℝ))
        * (symbolDerivConst (∑ j, δ j) lam 1 0 * Real.exp (lam * jbr (xToEuclidean ζ)))
        * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖ := by gcongr
    _ = ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam 1 0)
        * (Real.exp (lam * jbr (xToEuclidean ζ))
            * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖) := by ring

/-- **`AnalyticMomentDatum.hreg` for `momentFamilyOfProfile`.** -/
theorem s3RegX_weight_mul_momentFamilyOfProfile (q : ℕ) {lam lam0 : ℝ} (hlam : 0 ≤ lam)
    (hlt : lam < lam0) {G : X d → ℂ} (hG : ContDiff ℝ ∞ G)
    (hL2 : AnalyticProfileL2 (q + 1) lam0 G) {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ 1)
    (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam 1 k (xToEuclidean ζ) : ℝ) : ℂ)
        * momentFamilyOfProfile G β k (xToEuclidean ζ)) := by
  by_cases hk : k = 0
  · subst hk
    have hfun : (fun ζ : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean ζ) : ℝ) : ℂ)
            * momentFamilyOfProfile G β (0 : LatticeVec d) (xToEuclidean ζ))
        = fun ζ : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean ζ) : ℝ) : ℂ)
            * ((-Complex.I) ^ (∑ i, β i) * iteratedCoordDerivX β G ζ) := by
      funext ζ
      rw [congrFun (momentFamilyOfProfile_zero_comp G β) ζ]
    rw [hfun]
    have hWcd : ContDiff ℝ ∞ (fun z : X d =>
        ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (((contDiff_sobolevGevreyWeight lam 1 0 (0 : LatticeVec d)).of_le le_top).comp
          (piLpCLE d).symm.contDiff)
    have hGcd : ContDiff ℝ ∞ (fun z : X d => (-Complex.I) ^ (∑ i, β i)
        * iteratedCoordDerivX β G z) :=
      contDiff_const.mul (contDiff_iteratedCoordDerivX β hG)
    have hnn : ∀ (γ : Fin d → ℕ) (ζ : X d), (0 : ℝ) ≤
        ∑ δ ∈ Finset.Iic γ,
          ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam 1 0)
            * (Real.exp (lam * jbr (xToEuclidean ζ))
                * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖) := by
      intro γ ζ
      refine Finset.sum_nonneg fun δ _ => ?_
      have h1 : (0 : ℝ) ≤ ∏ j, (Nat.choose (γ j) (δ j) : ℝ) := by positivity
      have h2 : (0 : ℝ) < symbolDerivConst (∑ j, δ j) lam 1 0 := symbolDerivConst_pos _ _ _ _
      have h3 : (0 : ℝ) ≤ Real.exp (lam * jbr (xToEuclidean ζ)) := Real.exp_nonneg _
      positivity
    have hmeas : ∀ γ : Fin d → ℕ, AEStronglyMeasurable
        (iteratedCoordDerivX γ (fun z : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) (xToEuclidean z) : ℝ) : ℂ)
            * ((-Complex.I) ^ (∑ i, β i) * iteratedCoordDerivX β G z)))
        (volume : Measure (X d)) := fun γ =>
      (contDiff_iteratedCoordDerivX γ (hWcd.mul hGcd)).continuous.aestronglyMeasurable
    refine ⟨CoordSobolev.contDiff_nat_of_infty (hWcd.mul hGcd) (q + 2), ?_, ?_⟩
    · intro γ hγ
      refine Integrable.mono' (g := fun ζ : X d =>
          ∑ δ ∈ Finset.Iic γ,
            ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam 1 0)
              * (Real.exp (lam * jbr (xToEuclidean ζ))
                  * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖))
        (integrable_finsetSum _ fun δ _ =>
          (integrable_expMulJbr_mul_profileDeriv hlam hlt hG
            (hL2 (γ - δ + β) (sum_sub_add_le hγ hβ))).const_mul _)
        (hmeas γ) (Filter.Eventually.of_forall fun ζ => ?_)
      exact norm_iteratedCoordDerivX_weight_mul_profile_le hG β γ ζ hWcd hGcd
    · intro γ hγ
      refine MemLp.mono' (g := fun ζ : X d =>
          ∑ δ ∈ Finset.Iic γ,
            ((∏ j, (Nat.choose (γ j) (δ j) : ℝ)) * symbolDerivConst (∑ j, δ j) lam 1 0)
              * (Real.exp (lam * jbr (xToEuclidean ζ))
                  * ‖iteratedCoordDerivX (γ - δ + β) G ζ‖))
        (memLp_finsetSum _ fun δ _ =>
          (memLp_expMulJbr_mul_profileDeriv hlam hlt.le hG
            (hL2 (γ - δ + β) (sum_sub_add_le hγ hβ))).const_mul _)
        (hmeas γ) (Filter.Eventually.of_forall fun ζ => ?_)
      exact norm_iteratedCoordDerivX_weight_mul_profile_le hG β γ ζ hWcd hGcd
  · have hzero : (fun ζ : X d =>
          ((sobolevGevreyWeight (0 : ℝ) lam 1 k (xToEuclidean ζ) : ℝ) : ℂ)
            * momentFamilyOfProfile G β k (xToEuclidean ζ))
        = fun _ : X d => (0 : ℂ) := by
      funext ζ
      rw [momentFamilyOfProfile_of_ne G β hk, mul_zero]
    rw [hzero]
    exact s3RegX_zero_fun q

/-! ## `hL2`: cleanLD's own weighted `L²` bound -/

/-- **`AnalyticMomentDatum.hL2` for `momentFamilyOfProfile`**, transported to `EuclideanSpace`
along the measure-preserving re-norming. -/
theorem integrable_analyticWeight_sq_momentFamilyOfProfile {lam lam0 : ℝ}
    (hle : lam ≤ lam0) {G : X d → ℂ} (hG : ContDiff ℝ ∞ G) {α : Fin d → ℕ}
    (hint : Integrable (fun ζ : X d =>
      (Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX α G ζ‖) ^ 2)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam * ‖ξ‖) * ‖momentFamilyOfProfile G α 0 ξ‖) ^ 2) := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [← (xToEuclidean_measurePreserving d).integrable_comp_emb hemb
    (g := fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam * ‖ξ‖) * ‖momentFamilyOfProfile G α 0 ξ‖) ^ 2)]
  have hfun : ((fun ξ : EuclideanSpace ℝ (Fin d) =>
        (Real.exp (lam * ‖ξ‖) * ‖momentFamilyOfProfile G α 0 ξ‖) ^ 2) ∘ xToEuclidean)
      = fun ζ : X d => (Real.exp (lam * ‖xToEuclidean ζ‖)
          * ‖iteratedCoordDerivX α G ζ‖) ^ 2 := by
    funext ζ
    have h := congrFun (momentFamilyOfProfile_zero_comp G α) ζ
    simp only [Function.comp_apply, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
      one_mul]
  rw [hfun]
  have hnorm : Continuous (fun ζ : X d => ‖xToEuclidean ζ‖) :=
    continuous_norm.comp (piLpCLE d).symm.continuous
  have hcont : Continuous (fun ζ : X d => (Real.exp (lam * ‖xToEuclidean ζ‖)
      * ‖iteratedCoordDerivX α G ζ‖) ^ 2) :=
    (((Real.continuous_exp.comp (hnorm.const_mul lam)).mul
      (contDiff_iteratedCoordDerivX α hG).continuous.norm).pow 2)
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle' : Real.exp (lam * ‖xToEuclidean ζ‖) ≤ Real.exp (lam0 * ‖xToEuclidean ζ‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  have hX : (0 : ℝ) ≤ ‖iteratedCoordDerivX α G ζ‖ := norm_nonneg _
  gcongr

/-! ## The datum -/

/-- **`Limit.AnalyticMomentDatum` from a smooth profile with cleanLD's displayed finiteness.**

All four fields at `momentFamilyOfProfile G`, for every Sobolev order `q`, at any radius
`0 ≤ λ` strictly below the radius `λ₀` at which the profile's derivatives of order `≤ q+1` are
`e^{λ₀‖·‖}`-weighted square-integrable. The strict margin is spent only in `hreg`'s `L¹` leg and
is necessary there (module docstring). -/
theorem analyticMomentDatum_of_profile (q : ℕ) {lam lam0 : ℝ} (hlam : 0 ≤ lam) (hlt : lam < lam0)
    {G : X d → ℂ} (hG : ContDiff ℝ ∞ G) (hL2 : AnalyticProfileL2 (q + 1) lam0 G) :
    AnalyticMomentDatum q lam (momentFamilyOfProfile G) where
  hvel := fun α β k => iteratedCoordDerivX_momentFamilyOfProfile hG α β k
  hhom := fun β _k hk η => momentFamilyOfProfile_of_ne G β hk η
  hreg := fun _ hβ k => s3RegX_weight_mul_momentFamilyOfProfile q hlam hlt hG hL2 hβ k
  hL2 := fun α hα => integrable_analyticWeight_sq_momentFamilyOfProfile hlt.le hG
    (hL2 α (mem_multiIndexLeDeg.mp hα))
  hsm := by
    have hfun : (fun ζ : X d => momentFamilyOfProfile G 0 0 (xToEuclidean ζ)) = G := by
      funext ζ
      rw [momentFamilyOfProfile_apply]
      rw [show ((0 : Fin d → ℕ)) = (fun _ => 0) from rfl, iteratedCoordDerivX_zero,
        euclideanToX_xToEuclidean]
      simp [zeroModeIndicator_zero]
    rw [hfun]
    exact hG

end Limit

end LandauDamping
