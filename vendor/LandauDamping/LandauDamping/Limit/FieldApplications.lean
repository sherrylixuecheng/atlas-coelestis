import LandauDamping.Limit.FieldModeSum

/-!
# `lem:P15-field` assembled, and `cor:P15-field-appl`

Steps 1–3 (`bareFieldCoeff_mode_sum_le`) and Step 4
(`phaseSupSobolevNorm_barePullbackField_le`) composed into `eq:P15-field-concl`,

    ‖𝓕[u](t)‖_{W^{N,∞}_{z,v}} ≤ (1+t)^N · (2π)^{-d/2} · C_{N,P} · 𝔐 ,

and the two applications `cor:P15-field-appl` makes of it: at a regularized datum `J_ε f_ε(t)`,
and at a difference of two regularizations of the same datum.

## What the constant does and does not mention

`C_{N,P} = fieldSumConst d q N P C_W γ_W` is a closed expression in `(d, q, N, P, C_W, γ_W)`.
**No `ε`, no horizon `T`, no `t`.** That is the entire point of `lem:P15-field` and what
`lem:P00-field-bound`'s `C_{ε,N,T}` — built from the Gaussian regularizer's normalizing constant
`M_ε ∼ ε^{-d/2}` — cannot give. The only `t`-dependence in the conclusion is the free-transport
chain-rule factor `(1+t)^N`, which is explicit.

## Why the two applications are compositions rather than re-derivations

`bareTrace`/`bareFieldCoeff`/`barePullbackField` are the landed regularized objects with the
regularizer argument removed, and `pullbackField ε W b t = barePullbackField W (J_ε b) t` holds by
`rfl` (`LandauDamping/Limit/BareField.lean`). So "apply `lem:P15-field` with `u := J_ε f_ε(t)`" is
literally a rewrite, and the difference application is that rewrite plus linearity of
`u ↦ 𝓕[u]`.

## The velocity-moment family of the regularized datum

`lem:P15-field`'s hypothesis is about the moment family of `u`, not about `u` alone (register
entry `MATH-P15-field-moment-reading`). For `u = J^♭_ε b` that family is `α ↦ J^♭_ε (v^α b)^`,
because the repaired regularizer `J^♭_ε = M_{ϑ_ε}Π_ε` **commutes exactly** with `∂_η^α`: `Π_ε`
depends on `k` only, and `Θ_ε ∗` is a convolution in `η`. That commutation is not proved here; the
moment family of the regularized datum is taken as a hypothesis (`ha0`, `hvel`), which is what the
`GlobalData` bundle supplies at every real datum and what any later Layer D/E instantiation must
discharge.

## Interval and regime

`0 ≤ t`, and every real `t` beyond that; no horizon enters. `q` is the velocity-moment order,
constrained only by `d < 2q`; `P` is the joint Sobolev order, constrained by
`d/2 < P + γ_W − N`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open PeriodicSynthesis
open scoped ENNReal

variable {d : ℕ}

/-! ## `eq:P15-field-concl` -/

/-- **`lem:P15-field`, `eq:P15-field-concl`** — Steps 1–3 and Step 4 composed.

    ‖𝓕[a₀](t)‖_{W^{N,∞}_{z,v}} ≤ (1+t)^N · (2π)^{-d/2} · C_{N,P} · 𝔐 ,

where `𝔐` bounds the joint Sobolev norm of the velocity-moment family `a` at order `P`. -/
theorem barePullbackField_WNinf_le
    {q N : ℕ} (hq : d < 2 * q) {Pw C_W gamma : ℝ}
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hPw : 0 ≤ Pw)
    (hsum : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ (j : Fin d) (m : ℕ),
      Summable (fun k : LatticeVec d => ‖bareFieldCoeff W (a 0) t k j‖ * latticeNorm k ^ m))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∑ α ∈ multiIndexLeDeg d q, sobolevNormQ Pw (mixedCoeffUncurry (a α)) ≤ M) :
    phaseSupSobolevNorm N (barePullbackField W (a 0) t)
      ≤ ENNReal.ofReal ((1 + t) ^ N
          * (fourierModeNormalization d * (fieldSumConst d q N Pw C_W gamma * M))) := by
  have hCpos : 0 < fieldSumConst d q N Pw C_W gamma := fieldSumConst_pos hq hCW hsum
  have hK0 : 0 ≤ fieldSumConst d q N Pw C_W gamma * M := mul_nonneg hCpos.le hM0
  refine phaseSupSobolevNorm_barePullbackField_le ht hK0 hS fun j => ?_
  refine le_trans (bareFieldCoeff_mode_sum_le hq hCW hgam hPw hsum W hW a hvel hreg hL2
    hfin t j).2 ?_
  exact mul_le_mul_of_nonneg_left hM hCpos.le

/-! ## `cor:P15-field-appl`(a) — the regularized datum -/

/-- **`cor:P15-field-appl`(a), `eq:P15-field-background`.** `lem:P15-field` read at a regularized
datum, through the `rfl` bridge `pullbackField ε W b t = barePullbackField W (J_ε b) t`.

`a` is the velocity-moment family of `J_ε b`; `ha0` is the naming equation that identifies its
`α = 0` member. -/
theorem pullbackField_WNinf_le_uniform
    {q N : ℕ} (hq : d < 2 * q) {Pw C_W gamma : ℝ}
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hPw : 0 ≤ Pw)
    (hsum : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (ε : ℝ) (b : MixedCoeffField d d)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (ha0 : a 0 = Jeps ε b)
    (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ (j : Fin d) (m : ℕ),
      Summable (fun k : LatticeVec d => ‖bareFieldCoeff W (a 0) t k j‖ * latticeNorm k ^ m))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∑ α ∈ multiIndexLeDeg d q, sobolevNormQ Pw (mixedCoeffUncurry (a α)) ≤ M) :
    phaseSupSobolevNorm N (pullbackField ε W b t)
      ≤ ENNReal.ofReal ((1 + t) ^ N
          * (fourierModeNormalization d * (fieldSumConst d q N Pw C_W gamma * M))) := by
  rw [pullbackField_eq_barePullbackField ε W b t, ← ha0]
  exact barePullbackField_WNinf_le hq hCW hgam hPw hsum W hW a hvel hreg hL2 hfin t ht hS hM0 hM

/-! ## Linearity, and `cor:P15-field-appl`(b) -/

/-- The bare field coefficient is subtractive in the datum — pointwise, no hypotheses. -/
theorem bareFieldCoeff_sub (W : LatticeVec d → ℂ) (b₁ b₂ : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) (j : Fin d) :
    bareFieldCoeff W (b₁ - b₂) t k j
      = bareFieldCoeff W b₁ t k j - bareFieldCoeff W b₂ t k j := by
  simp only [bareFieldCoeff, bareTrace, Pi.sub_apply]
  ring

/-- **Linearity of `u ↦ 𝓕[u]`**, the first step of `cor:P15-field-appl`(b). Both mode families
are assumed summable, which is what licenses splitting the lattice series. -/
theorem barePullbackField_sub (W : LatticeVec d → ℂ) {b₁ b₂ : MixedCoeffField d d} (t : ℝ)
    (hS₁ : ∀ j : Fin d, Summable (fun k : LatticeVec d => ‖bareFieldCoeff W b₁ t k j‖))
    (hS₂ : ∀ j : Fin d, Summable (fun k : LatticeVec d => ‖bareFieldCoeff W b₂ t k j‖))
    (z v : X d) :
    barePullbackField W (b₁ - b₂) t z v
      = barePullbackField W b₁ t z v - barePullbackField W b₂ t z v := by
  funext j
  have h₁ : Summable (fun k : LatticeVec d => bareFieldCoeff W b₁ t k j * fourierMode k (z + t • v))
      := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      ((hS₁ j).mul_right (fourierModeNormalization d))
    rw [norm_mul, norm_fourierMode]
  have h₂ : Summable (fun k : LatticeVec d => bareFieldCoeff W b₂ t k j * fourierMode k (z + t • v))
      := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      ((hS₂ j).mul_right (fourierModeNormalization d))
    rw [norm_mul, norm_fourierMode]
  change inverseFourierSeries (fun k => bareFieldCoeff W (b₁ - b₂) t k j) (z + t • v)
      = inverseFourierSeries (fun k => bareFieldCoeff W b₁ t k j) (z + t • v)
        - inverseFourierSeries (fun k => bareFieldCoeff W b₂ t k j) (z + t • v)
  rw [inverseFourierSeries_def, inverseFourierSeries_def, inverseFourierSeries_def,
    ← h₁.tsum_sub h₂]
  refine tsum_congr fun k => ?_
  rw [bareFieldCoeff_sub]
  ring

/-- **`cor:P15-field-appl`(b), `eq:P15-field-regdiff`.** The difference of two regularizations of
the *same* datum is the bare field of the difference of the two regularized data:

    𝓕_ε[b] − 𝓕_{ε'}[b] = 𝓕[(J_ε − J_{ε'})b] ,

so `lem:P15-field` applies to it directly, at whatever Sobolev order `P` the difference is
controlled in. -/
theorem pullbackField_sub_regularizers (W : LatticeVec d → ℂ) (ε ε' : ℝ)
    (b : MixedCoeffField d d) (t : ℝ)
    (hS₁ : ∀ j : Fin d, Summable (fun k : LatticeVec d => ‖bareFieldCoeff W (Jeps ε b) t k j‖))
    (hS₂ : ∀ j : Fin d, Summable (fun k : LatticeVec d => ‖bareFieldCoeff W (Jeps ε' b) t k j‖))
    (z v : X d) :
    pullbackField ε W b t z v - pullbackField ε' W b t z v
      = barePullbackField W (Jeps ε b - Jeps ε' b) t z v := by
  rw [pullbackField_eq_barePullbackField ε W b t, pullbackField_eq_barePullbackField ε' W b t,
    barePullbackField_sub W t hS₁ hS₂ z v]

end Limit

end LandauDamping
