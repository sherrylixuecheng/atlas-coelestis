import LandauDamping.Limit.Domination
import LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv
import LandauDamping.Base.FieldTrace.FiberSobolev.YoungConvolution
import LandauDamping.Base.GevreySymbol.GaussAbsorption

/-!
# `lem:P15-reg-bounded` — the regularizers are bounded on the energy

The `S_ε` and `J^♭_ε` halves of `lem:P15-reg-bounded`: both regularizers are bounded on the
`𝓔_t`-quantity of `def:P15-Enorm`, with **one** constant `C_J` that is uniform in `t ≥ 0` and in
`ε ∈ (0, ε₁]`.

## The constant

`CJ d P eps1` is an explicit closed expression: the Peetre factor `2^{(σ+1)/2}` of
`sobolevGevreyWeight_prod_le_of_bare`, times the `L¹` mass of the Gevrey-weighted heat kernel

    ∫ Θ_ε(w)·e^{λ(0)⟨w⟩^s}⟨w⟩^{σ+1} dw ,

which is bounded uniformly for `0 < ε ≤ 1` by P11's Gaussian–Gevrey absorption constant
`GammaStarMoment d 0 (σ+1) (λ(0)) s` (`Base/GevreySymbol/GaussAbsorption.lean`). It is `≥ 1` by
construction, so both halves may be stated at the same constant even though the `S_ε` half is a
contraction.

## Divergence 1 — the member-wise convention

The regularizer is applied to **each member of the velocity-moment family separately**: the
quantity bounded is `∑_α ‖B(t,∇)(R_ε (v^α h)^)‖_{L²}` rather than `𝓔_t` of the moment family
recomputed for `R_ε h`. For `J^♭_ε` the two readings agree exactly, because `Π_ε` depends on `k`
only and `Θ_ε ∗` is a convolution in `η`, so both commute with `∂_η^α`; for the Gaussian `S_ε`
they differ by the Leibniz terms of `lem:P00-Smap`.

## Divergence 2 — the repaired regularizer (`MATH-P11-repair-intake`)

The source states these for `J_ε = M_{ϑ_ε}S_ε`; the Lean is proved for the landed repaired
regularizer `J^♭_ε = M_{ϑ_ε}Π_ε`, in which the Gaussian Fourier multiplier is replaced by the
mode cutoff `Π_ε(k) = 1_{|k| ≤ 1/ε}`. The cutoff half is a contraction rather than merely
bounded, so the Lean conclusion is at least as strong as the source's at the same constant.
`rem:P15-no-contraction-claim` remains correct and load-bearing for the `Θ_ε` half.

## Interval and regime

The two halves differ in `t`. The `S_ε` half holds at **every** real `t`: the Gaussian symbol is a
pointwise multiplier of modulus `≤ 1`, and nothing in that proof inspects `λ`. The `J^♭_ε` half
needs `0 ≤ t`, and genuinely: its constant is `t`-free only because `lam_le_lam_zero` pins the
Gevrey radius at `λ(0)`, and `λ` is antitone, so at `t < 0` the Peetre factor the heat kernel must
absorb is larger than `C_J` allows. That is the source's own regime — `lem:P15-reg-bounded` is
stated for `t ≥ 0` and `𝓔_t` is used nowhere else — but it is a real hypothesis and is carried as
one. `ε` ranges over `(0, ε₁]` with `ε₁ ≤ 1`, the regime in which the Gaussian–Gevrey absorption
of `gevrey_weight_smul_le` applies.

The finiteness hypotheses `hfin` are the standing ones every `𝓔_t`-level statement in this
development carries: `gevreyNormB` takes the junk value `0` when its `ℝ≥0∞` functional is
infinite, so a comparison whose *dominating* side is infinite is false as stated in `ℝ`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## The zero-mode bracket

`sobolevGevreyWeight_prod_le_of_bare` is applied at `ℓ = 0`, so every factor it produces carries
`mixedBracket 0 ξ`. That is the plain Japanese bracket `⟨ξ⟩` of the Gaussian–Gevrey absorption
layer, which is the form `GammaStarMoment` and `gevrey_weight_smul_le` are stated in. -/

/-- `⟨0, ξ⟩ = ⟨ξ⟩`: the mixed bracket at the zero lattice mode is the Japanese bracket. -/
theorem mixedBracket_zero (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (0 : LatticeVec d) η = jbr η := by
  simp [mixedBracket, jbr, latticeNorm_zero]

/-! ## Item 18 — the constant `C_J` -/

/-- **The `Θ_ε` Young factor of `lem:P15-reg-bounded`**, bounded uniformly in `ε ∈ (0,1]`.

`Γ_*^{(0)}(σ+1, λ(0), s) = ∫ (4π)^{-d/2}e^{-‖y‖²/4}e^{λ(0)⟨y⟩^s}⟨y⟩^{σ+1}dy` is P11's
Gaussian–Gevrey absorption moment at order `j = 0`; after the substitution `w = εy` it dominates
`∫ Θ_ε(w)e^{λ(0)⟨w⟩^s}⟨w⟩^{σ+1}dw` for every `0 < ε ≤ 1`, because `⟨εy⟩ ≤ ⟨y⟩`
(`jbr_smul_le` — this is where `ε ≤ 1` is spent). -/
noncomputable def thetaYoungConst (d : ℕ) (P : LDParameters d) : ℝ :=
  GammaStarMoment d 0 (P.sigma + 1) (lam P 0) P.s

/-- **The constant `C_J` of `lem:P15-reg-bounded`.**

`C_J := 2^{(σ+1)/2} · max 1 Γ_*^{(0)}(σ+1, λ(0), s)`, the Peetre factor times the (truncated)
Gevrey-weighted heat mass. The `max 1` is what makes `one_le_CJ` unconditional, so that the
contraction half (`S_ε`) and the genuinely bounded half (`Θ_ε ∗`) can be stated at one constant.

`eps1` does not occur: the absorption bound is uniform on the whole regime `0 < ε ≤ 1`, so the
constant is independent of which `ε₁ ≤ 1` the packet fixes. It is retained as an argument because
every consumer names it and because a later sharpening may want it. -/
noncomputable def CJ (d : ℕ) (P : LDParameters d) (_eps1 : ℝ) : ℝ :=
  2 ^ ((P.sigma + 1) / 2) * max 1 (thetaYoungConst d P)

theorem CJ_def (d : ℕ) (P : LDParameters d) (eps1 : ℝ) :
    CJ d P eps1 = 2 ^ ((P.sigma + 1) / 2) * max 1 (thetaYoungConst d P) := rfl

/-- `1 ≤ C_J`. Both factors are `≥ 1`: the Peetre factor because `σ + 1 ≥ 0`, the second by
construction. -/
theorem one_le_CJ (d : ℕ) (P : LDParameters d) (eps1 : ℝ) : 1 ≤ CJ d P eps1 := by
  have h1 : (1 : ℝ) ≤ 2 ^ ((P.sigma + 1) / 2) := by
    refine Real.one_le_rpow (by norm_num) ?_
    have := sigma_nonneg P
    linarith
  have h2 : (1 : ℝ) ≤ max 1 (thetaYoungConst d P) := le_max_left _ _
  rw [CJ]
  nlinarith

theorem CJ_pos (d : ℕ) (P : LDParameters d) (eps1 : ℝ) : 0 < CJ d P eps1 :=
  lt_of_lt_of_le zero_lt_one (one_le_CJ d P eps1)

theorem CJ_nonneg (d : ℕ) (P : LDParameters d) (eps1 : ℝ) : 0 ≤ CJ d P eps1 :=
  (CJ_pos d P eps1).le

/-! ## Item 19 — the `S_ε` half

`S_ε` is a pointwise multiplier of modulus `≤ 1` on the coefficient carrier, so in the member-wise
reading it is a genuine **contraction** on every `gevreyNormB`: the constant is `1`, and `C_J ≥ 1`
only widens it. -/

/-- The single-multi-index `S_ε` bound, at constant `1`. -/
theorem gevreyNormB_Seps_le (P : LDParameters d) (t ε : ℝ) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry c) ≠ ⊤) :
    gevreyNormB P t (mixedCoeffUncurry (Seps ε c))
      ≤ gevreyNormB P t (mixedCoeffUncurry c) := by
  rw [gevreyNormB_def, gevreyNormB_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  refine weightedCoeffSq_mono_field _ (fun k => Filter.Eventually.of_forall (fun η => ?_))
  have hpt : ‖Seps ε c k η‖ = sepsSymbol ε k η * ‖c k η‖ := by
    rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg ε k η)]
  simp only [mixedCoeffUncurry_apply]
  rw [hpt]
  nlinarith [sepsSymbol_le_one ε k η, sepsSymbol_nonneg ε k η, norm_nonneg (c k η)]

/-- **`lem:P15-reg-bounded`, the `S_ε` half.**

    ∑_{|α| ≤ ⌊m⌋} ‖B(t,∇) (S_ε (v^α h)^)‖_{L²} ≤ C_J ∑_{|α| ≤ ⌊m⌋} ‖B(t,∇)(v^α h)^‖_{L²} ,

with constant `1` in fact (module docstring). No hypothesis on `t` or on `ε`. -/
theorem enerFun_Seps_le (P : LDParameters d) (t eps1 ε : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b α)) ≠ ⊤) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P t (mixedCoeffUncurry (Seps ε (b α)))
      ≤ CJ d P eps1 * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (b α)) := by
  have hsum0 : (0 : ℝ) ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b α)) :=
    Finset.sum_nonneg fun α _ => gevreyNormB_nonneg P t _
  have hstep : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (Seps ε (b α)))
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (b α)) :=
    Finset.sum_le_sum fun α hα => gevreyNormB_Seps_le P t ε (b α) (hfin α hα)
  nlinarith [one_le_CJ d P eps1]

/-! ## Young's inequality on the velocity-frequency fibre

Two forms, and item 20 uses the second.

`FieldTrace.young_convolution_L2_X` is landed on the sup-normed carrier `X d`; the coefficient
fibres of `MixedCoeffField d d` live on `EuclideanSpace ℝ (Fin d)`. The two are the same vector
space under two equivalent norms and **the same measure**
(`FieldTrace.xToEuclidean_measurePreserving`), so the transport is free — but it is not `rfl`,
because `WithLp.toLp` is a genuine map, and the `η ↦ η − ξ` structure of the convolution has to
be carried across it. That transport is `young_convolution_L2_E`.

`lintegral_conv_sq_le` is the same inequality in `ℝ≥0∞`, proved from scratch by Cauchy–Schwarz
and Tonelli. It is what item 20 below actually consumes, because **it carries no integrability
side conditions at all**: `∫⁻` needs none, whereas the `eLpNorm` route would additionally have to
transport `young_convolution_L2_X`'s a.e.-integrability clause across `xToEuclidean` in order to
license the pointwise majorization at the null set where the convolution integrand fails to be
integrable. `young_convolution_L2_E` is kept because it is correct, on-topic and the natural form
for any consumer that already works in `L^p`; nothing in this file depends on it. -/

/-- **Young's inequality `L¹ ∗ L² → L²` on `EuclideanSpace ℝ (Fin d)`**, transported from
`young_convolution_L2_X` along the measure-preserving re-norming `xToEuclidean`. -/
theorem young_convolution_L2_E {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g 2 volume) :
    eLpNorm (fun η : EuclideanSpace ℝ (Fin d) => ∫ ξ, f ξ * g (η - ξ)) 2 volume
      ≤ eLpNorm f 1 volume * eLpNorm g 2 volume := by
  have hmp := xToEuclidean_measurePreserving d
  have hmp' : MeasurePreserving (euclideanToX (n := d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure (X d)) :=
    hmp.symm (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hFm : MemLp (fun x : X d => f (xToEuclidean x)) 1 volume :=
    hf.comp_measurePreserving hmp
  have hGm : MemLp (fun x : X d => g (xToEuclidean x)) 2 volume :=
    hg.comp_measurePreserving hmp
  obtain ⟨-, hmem, hY⟩ := young_convolution_L2_X hFm hGm
  have hcomp : (fun x : X d => ∫ ξ : X d, f (xToEuclidean ξ) * g (xToEuclidean (x - ξ)))
      = (fun η : EuclideanSpace ℝ (Fin d) => ∫ ξ, f ξ * g (η - ξ)) ∘ xToEuclidean := by
    funext x
    exact hmp.integral_comp hemb (fun ζ => f ζ * g (xToEuclidean x - ζ))
  rw [hcomp] at hmem hY
  have hE2 : MemLp (fun η : EuclideanSpace ℝ (Fin d) => ∫ ξ, f ξ * g (η - ξ)) 2 volume := by
    let convE := fun η : EuclideanSpace ℝ (Fin d) => ∫ ξ, f ξ * g (η - ξ)
    have hRoundTrip : (convE ∘ xToEuclidean) ∘ euclideanToX = convE := by
      funext η
      change convE (xToEuclidean (euclideanToX η)) = convE η
      rw [xToEuclidean_euclideanToX]
    have hBack : MemLp ((convE ∘ xToEuclidean) ∘ euclideanToX) 2 volume :=
      hmem.comp_measurePreserving hmp'
    rw [hRoundTrip] at hBack
    exact hBack
  have hfE : eLpNorm (fun x : X d => f (xToEuclidean x)) 1 volume = eLpNorm f 1 volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have hgE : eLpNorm (fun x : X d => g (xToEuclidean x)) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmp
  have hLHS : eLpNorm ((fun η : EuclideanSpace ℝ (Fin d) => ∫ ξ, f ξ * g (η - ξ))
        ∘ xToEuclidean) 2 volume
      = eLpNorm (fun η : EuclideanSpace ℝ (Fin d) => ∫ ξ, f ξ * g (η - ξ)) 2 volume :=
    eLpNorm_comp_measurePreserving hE2.aestronglyMeasurable hmp
  rw [hfE, hgE, hLHS] at hY
  exact hY

/-- **Young's inequality `L¹ ∗ L² → L²` in `ℝ≥0∞`**, at the exponent pair `(1,2)`:

    ∫ (κ ∗ G)² ≤ (∫ κ)² ∫ G² .

Proved directly: Cauchy–Schwarz in `ℝ≥0∞` (`CylinderFourier.lintegral_mul_sq_le`) against the
splitting `κ(η−ξ)G(ξ) = κ(η−ξ)^{1/2}·(κ(η−ξ)^{1/2}G(ξ))`, then Tonelli. **No integrability
hypothesis appears**, which is the whole reason item 20 takes this route rather than the
`eLpNorm` one; only the finiteness of the kernel mass is needed, and only to pull the constant
out of the `η`-integral.

`G` is allowed to be merely a.e.-measurable: the statement is invariant under changing `G` on a
null set, so the proof replaces it by a measurable representative at the start and everything
after that is honest measurability. -/
theorem lintegral_conv_sq_le {κ G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hκ : Measurable κ) (hG : AEMeasurable G volume)
    (hM : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ≠ ⊤) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d), (∫⁻ ξ : EuclideanSpace ℝ (Fin d), κ (η - ξ) * G ξ) ^ 2)
      ≤ (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ^ 2
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), G ξ ^ 2 := by
  obtain ⟨G', hG'meas, hGG'⟩ := hG
  have hc1 : ∀ η : EuclideanSpace ℝ (Fin d),
      (∫⁻ ξ, κ (η - ξ) * G ξ) = ∫⁻ ξ, κ (η - ξ) * G' ξ := by
    intro η
    exact lintegral_congr_ae (hGG'.mono fun ξ h => by simp only [h])
  have hc2 : (∫⁻ ξ : EuclideanSpace ℝ (Fin d), G ξ ^ 2) = ∫⁻ ξ, G' ξ ^ 2 :=
    lintegral_congr_ae (hGG'.mono fun ξ h => by simp only [h])
  simp only [hc1, hc2]
  set M : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ (Fin d), κ w with hMdef
  -- Cauchy–Schwarz, one `η` at a time
  have hCS : ∀ η : EuclideanSpace ℝ (Fin d),
      (∫⁻ ξ, κ (η - ξ) * G' ξ) ^ 2 ≤ M * ∫⁻ ξ, κ (η - ξ) * G' ξ ^ 2 := by
    intro η
    have hshift : Measurable fun ξ : EuclideanSpace ℝ (Fin d) => κ (η - ξ) :=
      hκ.comp (measurable_const.sub measurable_id)
    have hA : AEMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) => κ (η - ξ) ^ ((1 : ℝ) / 2)) volume :=
      (hshift.pow_const _).aemeasurable
    have hB : AEMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) => κ (η - ξ) ^ ((1 : ℝ) / 2) * G' ξ) volume :=
      ((hshift.pow_const _).mul hG'meas).aemeasurable
    have hhalf : ∀ x : ℝ≥0∞, x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
      intro x
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have hprod : ∀ ξ : EuclideanSpace ℝ (Fin d),
        κ (η - ξ) ^ ((1 : ℝ) / 2) * (κ (η - ξ) ^ ((1 : ℝ) / 2) * G' ξ)
          = κ (η - ξ) * G' ξ := by
      intro ξ
      rw [← mul_assoc, hhalf]
    have hsq1 : ∀ ξ : EuclideanSpace ℝ (Fin d),
        (κ (η - ξ) ^ ((1 : ℝ) / 2)) ^ 2 = κ (η - ξ) := by
      intro ξ
      rw [sq, hhalf]
    have hsq2 : ∀ ξ : EuclideanSpace ℝ (Fin d),
        (κ (η - ξ) ^ ((1 : ℝ) / 2) * G' ξ) ^ 2 = κ (η - ξ) * G' ξ ^ 2 := by
      intro ξ
      rw [mul_pow, hsq1]
    have hcs := lintegral_mul_sq_le (volume : Measure (EuclideanSpace ℝ (Fin d))) hA hB
    simp only [hprod, hsq1, hsq2] at hcs
    rwa [lintegral_sub_left_eq_self κ η] at hcs
  -- integrate in `η`, then Tonelli
  have hswap : (∫⁻ η : EuclideanSpace ℝ (Fin d), ∫⁻ ξ, κ (η - ξ) * G' ξ ^ 2)
      = ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∫⁻ η, κ (η - ξ) * G' ξ ^ 2 := by
    refine lintegral_lintegral_swap ?_
    exact ((hκ.comp (measurable_fst.sub measurable_snd)).mul
      ((hG'meas.comp measurable_snd).pow_const 2)).aemeasurable
  calc (∫⁻ η : EuclideanSpace ℝ (Fin d), (∫⁻ ξ, κ (η - ξ) * G' ξ) ^ 2)
      ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d), M * ∫⁻ ξ, κ (η - ξ) * G' ξ ^ 2 :=
        lintegral_mono hCS
    _ = M * ∫⁻ η : EuclideanSpace ℝ (Fin d), ∫⁻ ξ, κ (η - ξ) * G' ξ ^ 2 :=
        lintegral_const_mul' _ _ hM
    _ = M * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∫⁻ η, κ (η - ξ) * G' ξ ^ 2 := by rw [hswap]
    _ = M * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), M * G' ξ ^ 2 := by
        congr 1
        refine lintegral_congr fun ξ => ?_
        have hmξ : Measurable fun η : EuclideanSpace ℝ (Fin d) => κ (η - ξ) :=
          hκ.comp (measurable_id.sub_const ξ)
        rw [lintegral_mul_const _ hmξ, lintegral_sub_right_eq_self κ ξ, hMdef]
    _ = M ^ 2 * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), G' ξ ^ 2 := by
        rw [lintegral_const_mul' _ _ hM, sq, mul_assoc]

/-! ## The Gevrey-weighted heat kernel

The `L¹` factor of Young's inequality: the heat kernel carrying the Peetre factor and the Gevrey
weight that `sobolevGevreyWeight_prod_le_of_bare` sheds when it moves `B(t,k,·)` across the
convolution. Its mass is `≤ C_J` for **every** `0 < ε ≤ 1`, which is the whole point. -/

/-- `K_ε(w) := 2^{(σ+1)/2}·Θ_ε(w)·e^{λ(0)⟨w⟩^{s}}·⟨w⟩^{σ+1}`, the `L¹` kernel of item 20.

The Gevrey radius is pinned at `λ(0)`, its largest value on the forward half-line
(`lam_le_lam_zero`), which is what makes the kernel — and hence `C_J` — independent of `t`. -/
noncomputable def heatGevreyKernel (P : LDParameters d) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 ^ ((P.sigma + 1) / 2)
    * (thetaepsHeat ε w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ (P.sigma + 1))

theorem heatGevreyKernel_nonneg (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ heatGevreyKernel P ε w := by
  have h1 : (0 : ℝ) ≤ thetaepsHeat ε w := thetaepsHeat_nonneg hε w
  have h2 : (0 : ℝ) ≤ jbr w ^ (P.sigma + 1) := Real.rpow_nonneg (jbr_pos w).le _
  have h3 : (0 : ℝ) < 2 ^ ((P.sigma + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [heatGevreyKernel]
  positivity

theorem continuous_heatGevreyKernel (P : LDParameters d) (ε : ℝ) :
    Continuous (heatGevreyKernel P ε) := by
  have h1 : Continuous fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w := by
    unfold thetaepsHeat
    exact continuous_const.mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const (4 * ε ^ 2)))
  exact continuous_const.mul
    ((h1.mul (Real.continuous_exp.comp
      ((continuous_jbr_rpow P.s).const_mul (lam P 0)))).mul (continuous_jbr_rpow (P.sigma + 1)))

/-- The kernel is integrable for `0 < ε ≤ 1` — P11's `integrable_thetaepsHeat_mul_gevrey`, times
a constant. -/
theorem integrable_heatGevreyKernel (P : LDParameters d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (heatGevreyKernel P ε) volume := by
  have h := integrable_thetaepsHeat_mul_gevrey (n := d) hε0 hε1
    (r := P.sigma + 1) (mu := lam P 0) (p := P.s)
    (by linarith [sigma_nonneg P]) (lam_pos P 0).le (s_pos P)
    (by linarith [s_le_one P])
  exact h.const_mul _

/-- **The kernel mass is `≤ C_J`, uniformly in `ε ∈ (0,1]`.**

This is the step `C5` of the source insists on: the smearing is absorbed at cost `Γ_*^{(0)}` and
not at cost `1`. `integral_thetaepsHeat_mul_pow_gevrey_le` at `j = 0` supplies it, with the
substitution `w = ε•y` already performed inside that lemma. -/
theorem integral_heatGevreyKernel_le (P : LDParameters d) {eps1 ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : ∫ w : EuclideanSpace ℝ (Fin d), heatGevreyKernel P ε w ≤ CJ d P eps1 := by
  have hj := integral_thetaepsHeat_mul_pow_gevrey_le (n := d) hε0 hε1 0
    (r := P.sigma + 1) (mu := lam P 0) (p := P.s)
    (by linarith [sigma_nonneg P]) (lam_pos P 0).le (s_pos P) (by linarith [s_le_one P])
  have hcongr : ∫ w : EuclideanSpace ℝ (Fin d),
      thetaepsHeat ε w * ‖w‖ ^ 0 * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ (P.sigma + 1)
      = ∫ w : EuclideanSpace ℝ (Fin d),
          thetaepsHeat ε w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ (P.sigma + 1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [pow_zero, mul_one])
  rw [hcongr, pow_zero, one_mul] at hj
  have hpow : (0 : ℝ) < 2 ^ ((P.sigma + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : ∫ w : EuclideanSpace ℝ (Fin d), heatGevreyKernel P ε w
      = 2 ^ ((P.sigma + 1) / 2) * ∫ w : EuclideanSpace ℝ (Fin d),
          thetaepsHeat ε w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ (P.sigma + 1) := by
    simp only [heatGevreyKernel]
    exact integral_const_mul _ _
  rw [hmul, CJ]
  have hle : thetaYoungConst d P ≤ max 1 (thetaYoungConst d P) := le_max_right _ _
  calc 2 ^ ((P.sigma + 1) / 2) * ∫ w : EuclideanSpace ℝ (Fin d),
          thetaepsHeat ε w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ (P.sigma + 1)
      ≤ 2 ^ ((P.sigma + 1) / 2) * thetaYoungConst d P :=
        mul_le_mul_of_nonneg_left hj hpow.le
    _ ≤ 2 ^ ((P.sigma + 1) / 2) * max 1 (thetaYoungConst d P) :=
        mul_le_mul_of_nonneg_left hle hpow.le

/-! ## The two pointwise ingredients -/

/-- The `J^♭_ε` fibre is dominated by the heat convolution of the datum's fibre, in `ℝ≥0∞`.

Unconditional: `enorm_integral_le_lintegral_enorm` needs no integrability, and the mode cutoff
`Π_ε` contributes a factor `≤ 1` (`Pieps_le_one`). This is where the cutoff half of `J^♭_ε` is
spent, and it is spent for free — it is a contraction. -/
theorem enorm_Jeps_le_lintegral {ε : ℝ} (hε : 0 < ε) (c : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖Jeps ε c k η‖ₑ
      ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
  rw [Jeps_apply, enorm_mul]
  have hPi : ‖((Pieps ε k : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Pieps_nonneg ε k)]
    exact ENNReal.ofReal_le_one.mpr (Pieps_le_one ε k)
  calc ‖((Pieps ε k : ℝ) : ℂ)‖ₑ
        * ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖ₑ
      ≤ 1 * ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖ₑ := by
        gcongr
    _ = ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖ₑ := one_mul _
    _ ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖(thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
        refine lintegral_congr fun ξ => ?_
        rw [enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (thetaepsHeat_nonneg hε _)]

/-- **The Peetre step**, moving the Gevrey weight across the heat kernel:

    B(t,k,η)·Θ_ε(η−ξ) ≤ K_ε(η−ξ)·B(t,k,ξ) .

`sobolevGevreyWeight_prod_le_of_bare` at `ℓ = 0` (where `⟨0,ξ⟩ = ⟨ξ⟩`, `mixedBracket_zero`),
followed by `lam_le_lam_zero` — **which is the only place `0 ≤ t` is used, and it is genuinely
needed**: `λ` is antitone, so at `t < 0` the exponential factor exceeds the one `K_ε` carries. -/
theorem gevrey_weight_mul_thetaeps_le (P : LDParameters d) {t ε : ℝ} (ht : 0 ≤ t)
    (hε : 0 < ε) (k : LatticeVec d) (η ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * thetaepsHeat ε (η - ξ)
      ≤ heatGevreyKernel P ε (η - ξ)
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ := by
  have hpeetre := sobolevGevreyWeight_prod_le_of_bare
    (r := P.sigma + 1) (s := P.s) (lam := lam P t)
    (by linarith [sigma_nonneg P]) (s_pos P).le (s_le_one P) (lam_pos P t).le
    k 0 η (η - ξ)
  rw [sub_zero, sub_sub_cancel, mixedBracket_zero] at hpeetre
  have hB0 : (0 : ℝ) ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ :=
    (sobolevGevreyWeight_pos _ _ _ k ξ).le
  have hth : (0 : ℝ) ≤ thetaepsHeat ε (η - ξ) := thetaepsHeat_nonneg hε _
  have hjb : (0 : ℝ) ≤ jbr (η - ξ) ^ (P.sigma + 1) := Real.rpow_nonneg (jbr_pos _).le _
  have hpow : (0 : ℝ) < 2 ^ ((P.sigma + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hlam : Real.exp (lam P t * jbr (η - ξ) ^ P.s)
      ≤ Real.exp (lam P 0 * jbr (η - ξ) ^ P.s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (lam_le_lam_zero P ht)
      (Real.rpow_nonneg (jbr_pos _).le _))
  have hstep : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * thetaepsHeat ε (η - ξ)
      ≤ (2 ^ ((P.sigma + 1) / 2) * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ
          * Real.exp (lam P 0 * jbr (η - ξ) ^ P.s) * jbr (η - ξ) ^ (P.sigma + 1))
        * thetaepsHeat ε (η - ξ) := by
    refine mul_le_mul_of_nonneg_right (hpeetre.trans ?_) hth
    gcongr
  refine hstep.trans (le_of_eq ?_)
  rw [heatGevreyKernel]
  ring

/-! ## Item 20 — the `J^♭_ε` half -/

/-- The `k`-fibre of item 20: Young's inequality applied once, at one lattice mode. -/
theorem lintegral_gevrey_Jeps_le (P : LDParameters d) {eps1 t ε : ℝ} (ht : 0 ≤ t)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (c : MixedCoeffField d d)
    (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume) (k : LatticeVec d) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) ^ 2
          * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2)
      ≤ ENNReal.ofReal (CJ d P eps1) ^ 2
          * ∫⁻ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) ^ 2
                * ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
  set B : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun η => sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η with hBdef
  set κ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (heatGevreyKernel P ε w) with hκdef
  set G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun ξ => ENNReal.ofReal (B ξ) * ‖c k ξ‖ₑ with hGdef
  have hκmeas : Measurable κ :=
    (continuous_heatGevreyKernel P ε).measurable.ennreal_ofReal
  have hGmeas : AEMeasurable G volume :=
    (((measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t)
      P.s k).ennreal_ofReal).aemeasurable).mul (hc k).enorm
  have hmass : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w)
      = ENNReal.ofReal (∫ w : EuclideanSpace ℝ (Fin d), heatGevreyKernel P ε w) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_heatGevreyKernel P hε0 hε1)
      (Filter.Eventually.of_forall (heatGevreyKernel_nonneg P hε0))).symm
  have hMne : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ≠ ⊤ := by
    rw [hmass]; exact ENNReal.ofReal_ne_top
  have hMle : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ≤ ENNReal.ofReal (CJ d P eps1) := by
    rw [hmass]; exact ENNReal.ofReal_le_ofReal (integral_heatGevreyKernel_le P hε0 hε1)
  have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (B η) * ‖Jeps ε c k η‖ₑ ≤ ∫⁻ ξ, κ (η - ξ) * G ξ := by
    intro η
    calc ENNReal.ofReal (B η) * ‖Jeps ε c k η‖ₑ
        ≤ ENNReal.ofReal (B η)
            * ∫⁻ ξ, ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
          gcongr
          exact enorm_Jeps_le_lintegral hε0 c k η
      _ = ∫⁻ ξ, ENNReal.ofReal (B η)
            * (ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ξ, κ (η - ξ) * G ξ := by
          refine lintegral_mono fun ξ => ?_
          have hreal := gevrey_weight_mul_thetaeps_le P ht hε0 k η ξ
          have hB0 : (0 : ℝ) ≤ B η := (sobolevGevreyWeight_pos _ _ _ k η).le
          have hK0 : (0 : ℝ) ≤ heatGevreyKernel P ε (η - ξ) :=
            heatGevreyKernel_nonneg P hε0 _
          calc ENNReal.ofReal (B η)
                * (ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ)
              = ENNReal.ofReal (B η * thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
                rw [ENNReal.ofReal_mul hB0, mul_assoc]
            _ ≤ ENNReal.ofReal (heatGevreyKernel P ε (η - ξ) * B ξ) * ‖c k ξ‖ₑ := by
                gcongr
            _ = κ (η - ξ) * G ξ := by
                rw [hκdef, hGdef, ENNReal.ofReal_mul hK0, mul_assoc]
  have hsq : ∀ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2
        ≤ (∫⁻ ξ, κ (η - ξ) * G ξ) ^ 2 := by
    intro η
    rw [mixedCoeffUncurry_apply, ← mul_pow]
    exact pow_le_pow_left' (hpt η) 2
  calc (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2)
      ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d), (∫⁻ ξ, κ (η - ξ) * G ξ) ^ 2 := lintegral_mono hsq
    _ ≤ (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ^ 2
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), G ξ ^ 2 :=
        lintegral_conv_sq_le hκmeas hGmeas hMne
    _ ≤ ENNReal.ofReal (CJ d P eps1) ^ 2
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), G ξ ^ 2 := by gcongr
    _ = ENNReal.ofReal (CJ d P eps1) ^ 2
          * ∫⁻ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun ξ => ?_
        rw [hGdef, mixedCoeffUncurry_apply, mul_pow]

/-- The single-multi-index `J^♭_ε` bound: `lintegral_gevrey_Jeps_le` summed over the lattice and
carried through the `ℝ≥0∞`-to-`ℝ` passage. -/
theorem gevreyNormB_Jeps_le (P : LDParameters d) {eps1 t ε : ℝ} (ht : 0 ≤ t)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (c : MixedCoeffField d d)
    (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry c) ≠ ⊤) :
    gevreyNormB P t (mixedCoeffUncurry (Jeps ε c))
      ≤ CJ d P eps1 * gevreyNormB P t (mixedCoeffUncurry c) := by
  have hkey : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (Jeps ε c))
      ≤ ENNReal.ofReal (CJ d P eps1) ^ 2
        * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry c) := by
    rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => lintegral_gevrey_Jeps_le P ht hε0 hε1 c hc k
  have hne : ENNReal.ofReal (CJ d P eps1) ^ 2
      * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
          (mixedCoeffUncurry c) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  rw [gevreyNormB_def, gevreyNormB_def]
  calc Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
          (mixedCoeffUncurry (Jeps ε c))).toReal
      ≤ Real.sqrt (ENNReal.ofReal (CJ d P eps1) ^ 2
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry c)).toReal :=
        Real.sqrt_le_sqrt (ENNReal.toReal_mono hne hkey)
    _ = CJ d P eps1 * Real.sqrt (weightedCoeffSq
          (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (mixedCoeffUncurry c)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (CJ_nonneg d P eps1),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (CJ_nonneg d P eps1)]

/-- **`lem:P15-reg-bounded`, the `J^♭_ε` half.**

    ∑_{|α| ≤ ⌊m⌋} ‖B(t,∇)(J^♭_ε (v^α h)^)‖_{L²} ≤ C_J ∑_{|α| ≤ ⌊m⌋} ‖B(t,∇)(v^α h)^‖_{L²} ,

uniformly in `t ≥ 0` and in `ε ∈ (0, ε₁]` with `ε₁ ≤ 1`.

`J^♭_ε = M_{Θ_ε} ∘ Π_ε` splits into two independent halves: the mode cutoff `Π_ε` is a genuine
contraction (`Pieps_le_one`, spent in `enorm_Jeps_le_lintegral`), and the heat convolution
`Θ_ε ∗_η` is bounded by the Peetre split `sobolevGevreyWeight_prod_le_of_bare` at `ℓ = 0`,

    B(t,k,η) ≤ 2^{(σ+1)/2}·B(t,k,ξ)·e^{λ(t)⟨η−ξ⟩^{s}}⟨η−ξ⟩^{σ+1}

(`gevrey_weight_mul_thetaeps_le`), followed by Young's inequality in `ℝ≥0∞`
(`lintegral_conv_sq_le`) against the `L¹` kernel `heatGevreyKernel`, whose mass is `≤ C_J` for
every `0 < ε ≤ 1` (`integral_heatGevreyKernel_le`, off P11's `Γ_*^{(0)}`).

## Why `0 ≤ t` is a hypothesis here and not in the `S_ε` half

`lam_le_lam_zero` is what makes the `L¹` kernel — and therefore `C_J` — independent of `t`, by
pinning the Gevrey radius at its largest forward value `λ(0)`. `λ` is **antitone**, so at `t < 0`
the Peetre factor `e^{λ(t)⟨w⟩^{s}}` exceeds the one `heatGevreyKernel` carries and the constant
is not an upper bound. The source states `lem:P15-reg-bounded` on `t ≥ 0` throughout, and `𝓔_t`
is only ever used there, so this is the source's own regime rather than an added restriction; it
is nevertheless a real hypothesis, and `enerFun_Seps_le` genuinely does not need it (the Gaussian
multiplier is a contraction at every `t`). -/
theorem enerFun_Jeps_le (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t) {eps1 ε : ℝ}
    (hε : 0 < ε) (hεle : ε ≤ eps1) (heps1 : eps1 ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α, ∀ k : LatticeVec d, AEStronglyMeasurable (b α k) volume)
    (_hL2 : ∀ α, MixedCoeffL2 (b α))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b α)) ≠ ⊤) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P t (mixedCoeffUncurry (Jeps ε (b α)))
      ≤ CJ d P eps1 * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (b α)) := by
  have hε1 : ε ≤ 1 := le_trans hεle heps1
  have hstep := Finset.sum_le_sum fun α (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) =>
    gevreyNormB_Jeps_le P (eps1 := eps1) ht hε hε1 (b α) (hmeas α) (hfin α hα)
  rwa [← Finset.mul_sum] at hstep

end Limit

end LandauDamping
