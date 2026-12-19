import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Regularized
import LandauDamping.Limit.EquilibriumBridge.Embedding

/-!
# R8 Stage 1b — the joint Gevrey decay of `limitCoeffRep`, and its fibre continuity

`PointwiseGevrey/Regularized.lean` establishes, uniformly in the regularization scale,

    ‖â₀^ε(t, k, η)‖  ≤  C(t)·e^{−λ(t)·⟨k,η⟩^s} ,      C(t) = gevreySupConst d P t M .

Since the right-hand side does not mention `ε`, and the regularized zeroth moments converge to
`EpsilonLimitSetup.limitCoeffRep` **pointwise** at every frequency
(`regZeroMoment_tendsto_limitCoeffRep`), the bound passes to the limit unchanged.  That is the
whole of this module's first half, and it closes the estimate half of the deferral
`MATH-R8-limitCoeffRep-pointwise-decay`.

**No a.e.-bridge is used, and none is needed.**  The register entry's route ran through
`limitCoeffRep_ae_eq_xlowCoeffRep` to transfer the carrier's `L²` Gevrey control to the pointwise
representative.  That is unnecessary: the estimate is proved at the *regularized* profiles, where
the class data live, and `limitCoeffRep` is a **pointwise** limit of those, so the transfer is a
limit of scalars, not a transfer between a.e.-classes.  A bound that holds at every `ε` at a fixed
`(k, η)` holds at the limit at that `(k, η)`.

## The second half: continuity of the limiting fibre

The reconstruction also needs `η ↦ limitCoeffRep t k η` to be continuous (it is the measurability
input of every integrability statement about the inverted profile).  This is *not* implied by the
decay bound and is proved separately, from the fact that
`norm_regZeroMoment_sub_le_uniform`'s scalar majorant depends on the two scales alone: the
convergence is therefore uniform in `η`, and each regularized fibre is smooth
(`RegClass.hareg`).  `uniformCauchySeqOn_regZeroMoment_index` is the landed uniform-Cauchy estimate
read in the `η` slot instead of the `t` slot.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every lattice mode `k`, every velocity frequency `η`.  The rate
is the Gevrey radius `λ(t) > 0` at the exponent `s = P.s ∈ (1/3, 1)` — **not** the analytic
endpoint `s = 1`, which this project's energy does not carry (`LDParameters.hs`,
`LDParameters.hsstar` put `s < s_* ≤ 1` strictly).  The amplitude `gevreySupConst d P t M` depends
on the time only through `λ(t)` inside `C_sup`, and on nothing else.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The limiting fibre is continuous in the velocity frequency -/

/-- Each regularized zeroth-moment fibre is continuous in the velocity frequency: `RegClass.hareg`
is smoothness in the sup-normed chart `X d`, transported by `continuous_of_comp_xToEuclidean`. -/
theorem EpsilonLimitSetup.continuous_regZeroMoment_freq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => (D.S eps).a t 0 k eta) :=
  continuous_of_comp_xToEuclidean ((D.C eps heps).hareg t ht k).continuous

/-- **The convergence to the limiting representative is uniform in the velocity frequency.**
Same estimate as the landed horizon-uniformity, read in the `η` slot: the majorant of
`norm_regZeroMoment_sub_le_uniform` depends on the two scales alone. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_freq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) :
    TendstoUniformlyOn (fun eps (eta : EuclideanSpace ℝ (Fin d)) => (D.S eps).a t 0 k eta)
      (fun eta => D.limitCoeffRep t k eta) (𝓝[Set.Ioi 0] 0) Set.univ :=
  (D.uniformCauchySeqOn_regZeroMoment_index
      (s := (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) (fun _ => t) (fun _ => k)
      (fun eta => eta) (fun _ _ => ht)).tendstoUniformlyOn_of_tendsto
    (fun eta _ => D.regZeroMoment_tendsto_limitCoeffRep ht k eta)

/-- **The limiting fibre is continuous in the velocity frequency.**

A uniform limit of continuous functions.  This is the measurability input the double Fourier
inversion consumes at every step, and it is the one property of `limitCoeffRep` that the decay
bound below does not supply. -/
theorem EpsilonLimitSetup.continuous_limitCoeffRep_freq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => D.limitCoeffRep t k eta) := by
  rw [← continuousOn_univ]
  refine (D.tendstoUniformlyOn_regZeroMoment_freq ht k).continuousOn ?_
  refine (Filter.Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (D.continuous_regZeroMoment_freq heps t (Set.mem_Ici.mpr ht.1) k).continuousOn

/-! ## The Gevrey decay of the limiting representative -/

/-- **The Gevrey-weighted sup bound at the limit.**

    ⟨k,η⟩^{σ−d}·e^{λ(t)⟨k,η⟩^s}·‖â₀(t,k,η)‖  ≤  C_sup(d,⌊m⌋,λ(t),s,σ−d)·M .

The `ε`-uniform bound `gevreyWeight_mul_norm_regZeroMoment_le` passed through the pointwise
convergence of the regularized moments; the weight is a constant in the scale, so nothing is
lost. -/
theorem EpsilonLimitSetup.gevreyWeight_mul_norm_limitCoeffRep_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta * ‖D.limitCoeffRep t k eta‖
      ≤ gevreySupConst d P t D.M := by
  have htend : Tendsto (fun eps => sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta
      * ‖(D.S eps).a t 0 k eta‖) (𝓝[Set.Ioi 0] 0)
      (𝓝 (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta
        * ‖D.limitCoeffRep t k eta‖)) :=
    tendsto_const_nhds.mul (D.regZeroMoment_tendsto_limitCoeffRep ht k eta).norm
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact D.gevreyWeight_mul_norm_regZeroMoment_le heps ht k eta

/-- **The joint Gevrey decay of the landed `ε`-limit representative.**

    ‖â₀(t, k, η)‖  ≤  C(t)·e^{−λ(t)·⟨k,η⟩^s} ,     C(t) = gevreySupConst d P t M ,

at every horizon time, every lattice mode and every velocity frequency.  `⟨k,η⟩` is
`CylinderFourier.mixedBracket`, which is **joint** in `k` and `η`, so this single inequality
carries both the lattice-summability and the velocity-integrability the classical reconstruction
needs.

This is the statement `MATH-R8-limitCoeffRep-pointwise-decay` records as missing, and the reason
it was missing is that the only landed pointwise bound
(`EpsilonLimitSetup.norm_limitCoeffRep_le`) ran the sup embedding at `μ = p = 0`, where the weight
cancels and no decay survives.  Running it at the genuine Gevrey parameters is what
`PointwiseGevrey/Regularized.lean` does. -/
theorem EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.limitCoeffRep t k eta‖
      ≤ gevreySupConst d P t D.M * Real.exp (-(lam P t * mixedBracket k eta ^ P.s)) := by
  refine le_of_tendsto (D.regZeroMoment_tendsto_limitCoeffRep ht k eta).norm ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact D.norm_regZeroMoment_gevrey_le heps ht k eta

end

end Limit

end LandauDamping
