import LandauDamping.Limit.EquilibriumBridge.PhysicalDatum
import LandauDamping.Limit.EquilibriumBridge

/-!
# The public bridge, non-vacuously: a small nondegenerate equilibrium

`EquilibriumBridge/PhysicalDatum.lean` inhabits `Limit.AnalyticMomentDatum`. That closes the
vacuity risk on the *hypothesis bundle*, but not quite on
`Limit.equilibriumClass_of_analyticMomentDatum` itself: that theorem also asks for cleanLD's
smallness `physicalMomentSum (q+1) lam0 f0 ≤ delta0 ≤ bridgeDelta0`, and the Gaussian's moment sum
is a *fixed* positive number. The all-zero family satisfies the smallness trivially, so the
conjunction was satisfiable only degenerately — exactly the reading `Limit.equilibriumClass_zero`
warns against.

**`Limit.nonempty_equilibriumClass_nondegenerate` closes that.** Scaling the Gaussian moment family
by a real constant `c` preserves every field of `AnalyticMomentDatum` and scales
`physicalMomentSum` by `|c|` (degree-1 homogeneity), so choosing

    c := bridgeDelta0 d q lam0 C_W / (1 + physicalMomentSum (q+1) lam0 (gaussianMomentFamily d))

— strictly positive, because `bridgeDelta0` is (`Limit.bridgeDelta0_pos`) — lands the moment sum
*at* the threshold while keeping `f0 0 0 ≠ 0`. So the public bridge produces a genuine
`Limit.EquilibriumClass` at a datum whose zeroth moment is a nonzero Gaussian.

## What the scaling costs, and why it is done at the Gaussian rather than generically

`AnalyticMomentDatum.const_mul` cannot be stated for an arbitrary datum: the naming equation `hvel`
is quantified over *every* `β`, and proving it for the scaled family needs smoothness of
`f0 β k ∘ xToEuclidean` at every `β`, while the datum only supplies the `S3` bundle for `|β| ≤ 1`.
At the Gaussian every derivative is smooth (`contDiff_witnessGaussianX_deriv`), so the four fields
go through concretely. `S3RegX_const_mul` — the one genuinely general step — is stated separately.

## Interval and regime

No time variable, no `ε`. Every dimension `d`, every `q` with `d < 2q`, every radius `0 < λ₀` with
`P.lam1 < λ₀`, every potential `W` and every real `C_W` (no sign hypothesis: `bridgeDelta0` divides
by `1 + |C_W|`). Both hypotheses on `λ₀` are cleanLD's own (`thm:MV` opens
`λ₀ > λ₁ > λ₂ > 0`), per the R3 packet's recorded finding (iii).

## Faithfulness

`exact`, as an inhabitation witness with no source label — the same convention as
`PhysicalDatum.lean` and `Limit.equilibriumClass_gaussian`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## `S3RegX` is closed under multiplication by a constant -/

/-- **The one general step.** A complex constant times an `S3` bundle member is again one:
`iteratedCoordDerivX_const_mul_complex` moves the constant out of every derivative, and
`Integrable.const_mul`/`MemLp.const_mul` absorb it. Regime: every `d`, `q`, `c`. -/
theorem S3RegX_const_mul (q : ℕ) (c : ℂ) {g : X d → ℂ} (hg : S3RegX q g) :
    S3RegX q (fun ζ => c * g ζ) := by
  refine ⟨contDiff_const.mul hg.1, ?_, ?_⟩
  · intro γ hγ
    rw [iteratedCoordDerivX_const_mul_complex_of_le γ c hg.1 (by omega)]
    exact (hg.2.1 γ hγ).const_mul c
  · intro γ hγ
    rw [iteratedCoordDerivX_const_mul_complex_of_le γ c hg.1 (by omega)]
    exact (hg.2.2 γ hγ).const_mul c

/-! ## The scaled Gaussian moment family -/

/-- The Gaussian velocity-moment family scaled by a real constant. Scaling by a **real** constant
is deliberate: `physicalMomentSum`'s homogeneity below then reads `|c|` and the nondegeneracy reads
`c ≠ 0`, with no complex modulus bookkeeping. -/
noncomputable def scaledGaussianMomentFamily (d : ℕ) (c : ℝ) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  fun α k η => (c : ℂ) * gaussianMomentFamily d α k η

@[simp] theorem scaledGaussianMomentFamily_apply (c : ℝ) (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianMomentFamily d c α k η = (c : ℂ) * gaussianMomentFamily d α k η := rfl

/-- Every fibre of the Gaussian family is smooth on the chart — which is what lets `hvel` be
proved for the scaled family at **every** `β`, not only at `|β| ≤ 1`. -/
theorem contDiff_gaussianMomentFamily_comp (β : Fin d → ℕ) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => gaussianMomentFamily d β k (xToEuclidean ζ)) := by
  rw [gaussianMomentFamily_comp_xToEuclidean β k]
  exact contDiff_const.mul (contDiff_witnessGaussianX_deriv β)

/-- `hvel` for the scaled family, at both levels: the constant commutes past `i^{|α|}`. -/
theorem iteratedCoordDerivX_scaledGaussianMomentFamily (c : ℝ) (α β : Fin d → ℕ)
    (k : LatticeVec d) :
    iteratedCoordDerivX α
        (fun ζ : X d => scaledGaussianMomentFamily d c β k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * scaledGaussianMomentFamily d c (α + β) k (xToEuclidean ζ) := by
  have hfun : (fun ζ : X d => scaledGaussianMomentFamily d c β k (xToEuclidean ζ))
      = fun ζ : X d => (c : ℂ) * gaussianMomentFamily d β k (xToEuclidean ζ) := by
    funext ζ
    rw [scaledGaussianMomentFamily_apply]
  rw [hfun, iteratedCoordDerivX_const_mul_complex α (c : ℂ)
    (contDiff_gaussianMomentFamily_comp β k),
    iteratedCoordDerivX_gaussianMomentFamily α β k]
  funext ζ
  rw [scaledGaussianMomentFamily_apply]
  ring

/-- `hhom` for the scaled family. -/
theorem scaledGaussianMomentFamily_of_ne (c : ℝ) (β : Fin d → ℕ) {k : LatticeVec d} (hk : k ≠ 0)
    (η : EuclideanSpace ℝ (Fin d)) : scaledGaussianMomentFamily d c β k η = 0 := by
  rw [scaledGaussianMomentFamily_apply, gaussianMomentFamily_of_ne β hk, mul_zero]

/-- `hreg` for the scaled family, from `S3RegX_const_mul`. -/
theorem s3RegX_weight_mul_scaledGaussianMomentFamily (q : ℕ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (c : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
        * scaledGaussianMomentFamily d c β k (xToEuclidean ζ)) := by
  have hfun : (fun ζ : X d =>
        ((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
          * scaledGaussianMomentFamily d c β k (xToEuclidean ζ))
      = fun ζ : X d => (c : ℂ) *
          (((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
            * gaussianMomentFamily d β k (xToEuclidean ζ)) := by
    funext ζ
    rw [scaledGaussianMomentFamily_apply]
    ring
  rw [hfun]
  exact S3RegX_const_mul q (c : ℂ) (s3RegX_weight_mul_gaussianMomentFamily q hlam0 β k)

/-- `hL2` for the scaled family: the weight-squared integrand picks up the factor `|c|²`. -/
theorem integrable_analyticWeight_sq_scaledGaussianMomentFamily {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (c : ℝ) (α : Fin d → ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖ξ‖) * ‖scaledGaussianMomentFamily d c α 0 ξ‖) ^ 2) := by
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (Real.exp (lam0 * ‖ξ‖) * ‖scaledGaussianMomentFamily d c α 0 ξ‖) ^ 2)
      = fun ξ : EuclideanSpace ℝ (Fin d) =>
        |c| ^ 2 * (Real.exp (lam0 * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2 := by
    funext ξ
    rw [scaledGaussianMomentFamily_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [hfun]
  exact (integrable_analyticWeight_sq_gaussianMomentFamily hlam0 α).const_mul _

/-- **`Limit.AnalyticMomentDatum` at the scaled Gaussian**, at every real `c`. -/
theorem analyticMomentDatum_scaledGaussian (q : ℕ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (c : ℝ) :
    AnalyticMomentDatum q lam0 (scaledGaussianMomentFamily d c) where
  hvel := fun α β k => iteratedCoordDerivX_scaledGaussianMomentFamily c α β k
  hhom := fun β _k hk η => scaledGaussianMomentFamily_of_ne c β hk η
  hreg := fun β _ k => s3RegX_weight_mul_scaledGaussianMomentFamily q hlam0 c β k
  hL2 := fun α _ => integrable_analyticWeight_sq_scaledGaussianMomentFamily hlam0 c α
  hsm := by
    have hfun : (fun ζ : X d => scaledGaussianMomentFamily d c 0 0 (xToEuclidean ζ))
        = fun ζ : X d => (c : ℂ) * gaussianMomentFamily d 0 0 (xToEuclidean ζ) := by
      funext ζ; rw [scaledGaussianMomentFamily_apply]
    rw [hfun]
    exact contDiff_const.mul (contDiff_gaussianMomentFamily_comp 0 0)

/-! ## Degree-1 homogeneity of the physical moment sum -/

/-- **`physicalMomentSum` is homogeneous of degree one**: each summand is
`√(∫ |c|²(…)²) = |c|√(∫(…)²)`. This is the whole reason a *small* nondegenerate datum exists. -/
theorem physicalMomentSum_scaledGaussian (M : ℕ) (lam c : ℝ) :
    physicalMomentSum M lam (scaledGaussianMomentFamily d c)
      = |c| * physicalMomentSum M lam (gaussianMomentFamily d) := by
  rw [physicalMomentSum, physicalMomentSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (Real.exp (lam * ‖ξ‖) * ‖scaledGaussianMomentFamily d c α 0 ξ‖) ^ 2)
      = fun ξ : EuclideanSpace ℝ (Fin d) =>
        |c| ^ 2 * (Real.exp (lam * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2 := by
    funext ξ
    rw [scaledGaussianMomentFamily_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [show (∫ ξ : EuclideanSpace ℝ (Fin d),
        (Real.exp (lam * ‖ξ‖) * ‖scaledGaussianMomentFamily d c α 0 ξ‖) ^ 2)
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
        |c| ^ 2 * (Real.exp (lam * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2 from by rw [hpt],
    integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg c)]

/-! ## The small nondegenerate datum, and the public bridge at it -/

/-- The scaling constant: `bridgeDelta0` divided by one more than the unscaled moment sum. -/
noncomputable def smallGaussianScale (d q : ℕ) (lam0 C_W : ℝ) : ℝ :=
  bridgeDelta0 d q lam0 C_W
    / (1 + physicalMomentSum (q + 1) lam0 (gaussianMomentFamily d))

theorem smallGaussianScale_pos (d q : ℕ) (hq : d < 2 * q) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (C_W : ℝ) : 0 < smallGaussianScale d q lam0 C_W := by
  have hS : (0 : ℝ) ≤ physicalMomentSum (q + 1) lam0 (gaussianMomentFamily d) :=
    physicalMomentSum_nonneg _ _ _
  exact div_pos (bridgeDelta0_pos d q hq hlam0 C_W) (by linarith)

/-- At that scale the moment sum is **at** the threshold. -/
theorem physicalMomentSum_smallGaussian_le (d q : ℕ) (hq : d < 2 * q) {lam0 : ℝ}
    (hlam0 : 0 < lam0) (C_W : ℝ) :
    physicalMomentSum (q + 1) lam0
        (scaledGaussianMomentFamily d (smallGaussianScale d q lam0 C_W))
      ≤ bridgeDelta0 d q lam0 C_W := by
  set S : ℝ := physicalMomentSum (q + 1) lam0 (gaussianMomentFamily d) with hSdef
  have hS : (0 : ℝ) ≤ S := physicalMomentSum_nonneg _ _ _
  have hden : (0 : ℝ) < 1 + S := by linarith
  have hc : 0 < smallGaussianScale d q lam0 C_W := smallGaussianScale_pos d q hq hlam0 C_W
  rw [physicalMomentSum_scaledGaussian, ← hSdef, abs_of_pos hc, smallGaussianScale, ← hSdef]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hD : (0 : ℝ) < bridgeDelta0 d q lam0 C_W := bridgeDelta0_pos d q hq hlam0 C_W
  nlinarith [hD, hS]

/-- The scaled family is nondegenerate for `c ≠ 0`: its zeroth moment at the zero mode takes the
value `c` at `η = 0`, because `f̂⁰(0) = e^0 = 1`. -/
theorem scaledGaussianMomentFamily_zero_zero_ne_zero {c : ℝ} (hc : c ≠ 0) :
    scaledGaussianMomentFamily d c 0 (0 : LatticeVec d) ≠ 0 := by
  intro hcon
  have h0 : scaledGaussianMomentFamily d c 0 (0 : LatticeVec d) 0 = 0 := by rw [hcon]; rfl
  rw [scaledGaussianMomentFamily_apply, gaussianMomentFamily_zero_zero,
    Volterra.Resolvent.witnessGaussian_apply] at h0
  simp only [norm_zero] at h0
  norm_num at h0
  exact hc h0

/-- **A small nondegenerate datum exists.** All four fields of `AnalyticMomentDatum`, a nonzero
zeroth moment, and cleanLD's smallness at the explicit threshold `bridgeDelta0` — all at once. -/
theorem exists_small_nondegenerate_analyticMomentDatum {q : ℕ} (hq : d < 2 * q) {lam0 : ℝ}
    (hlam0 : 0 < lam0) (C_W : ℝ) :
    ∃ f0 : (Fin d → ℕ) → MixedCoeffField d d,
      AnalyticMomentDatum q lam0 f0 ∧ f0 0 0 ≠ 0
        ∧ physicalMomentSum (q + 1) lam0 f0 ≤ bridgeDelta0 d q lam0 C_W :=
  ⟨scaledGaussianMomentFamily d (smallGaussianScale d q lam0 C_W),
    analyticMomentDatum_scaledGaussian q hlam0.le _,
    scaledGaussianMomentFamily_zero_zero_ne_zero
      (smallGaussianScale_pos d q hq hlam0 C_W).ne',
    physicalMomentSum_smallGaussian_le d q hq hlam0 C_W⟩

/-- **THE DELIVERABLE: `Limit.equilibriumClass_of_analyticMomentDatum` is non-vacuous, and not
degenerately so.** Its whole hypothesis list — the datum bundle *and* cleanLD's smallness — is
satisfied simultaneously by a family whose zeroth moment is a nonzero Gaussian, so the public
bridge really does produce an equilibrium class.

Regime: every `d`, every `q` with `d < 2q` (cleanLD's `M₀ > d/2 + 1`), every `0 < λ₀` with
`P.lam1 < λ₀` (cleanLD's `λ₀ > λ₁`), every `W` and every real `C_W`. -/
theorem nonempty_equilibriumClass_nondegenerate (P : LDParameters d) (W : LatticeVec d → ℂ)
    (C_W : ℝ) {q : ℕ} (hq : d < 2 * q) {lam0 : ℝ} (hlam0 : 0 < lam0) (hlam1 : P.lam1 < lam0) :
    ∃ f0 : (Fin d → ℕ) → MixedCoeffField d d,
      f0 0 0 ≠ 0 ∧ Nonempty (EquilibriumClass P W C_W f0) := by
  obtain ⟨f0, D, hne, hsmall⟩ :=
    exists_small_nondegenerate_analyticMomentDatum hq hlam0 C_W
  exact ⟨f0, hne,
    ⟨equilibriumClass_of_analyticMomentDatum hq P W C_W hlam0 hlam1 D hsmall le_rfl⟩⟩

end Limit

end LandauDamping
