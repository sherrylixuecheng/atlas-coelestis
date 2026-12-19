import LandauDamping.Limit.RegularizerBounded

/-!
# `lem:P15-reg-error` — the regularizer errors vanish in `X_low`

`S_ε → I` and `J^♭_ε → I` in `X_low`, uniformly on the energy ball: for every velocity-moment
family `h` with `𝓔_t(h) ≤ 𝔐`,

    ‖(R_ε − R_{ε'})h‖_{X_low} ≤ ϖ(ε, ε')·𝔐 ,      ϖ(ε,ε') → 0 as ε, ε' → 0 ,

with `ϖ` explicit and independent of `h`, of `t` and of the horizon.

## The rate, and why it is deliberately unsharp (source flag F2)

The `S_ε` half is a frequency split at a radius `R`: below `R` the mean-value bound
`|e^{-a} − e^{-b}| ≤ |a − b|` gives `|σ_ε − σ_{ε'}| ≤ |ε² − ε'²|⟨k,η⟩² ≤ (ε^♯)²R²`, and above `R`
the trivial bound `|σ_ε − σ_{ε'}| ≤ 2` is paid for by `⟨k,η⟩^{q_0} ≤ R^{-ν}⟨k,η⟩^{σ+1}` with
`ν := σ + 1 − q_0 > 0`. Optimizing at `R := (ε^♯)^{-1/(ν+2)}` balances the two at the exponents
`(2ν+2)/(ν+2)` and `ν/(ν+2)`; `varpi` records **both** terms and `varpi_le` collapses them to the
slower one. Any positive power suffices for every consumer, so no attempt is made to sharpen it.

**The split never reaches the functional.** Both majorants are multiples of the *same* weight
`B(t,·)`, and both coefficients are nonnegative, so the case distinction on `⟨k,η⟩ ≤ R` collapses
**pointwise** to the single inequality `⟨k,η⟩^{q_0}|σ_ε − σ_{ε'}| ≤ ϖ(ε,ε')·B(t,k,η)` before any
integral is taken. No decomposition of `weightedCoeffSq` over a frequency region is needed — which
is why `ϖ` is stated as a *sum* of the two contributions rather than their maximum.

## Divergence — the repaired regularizer (`MATH-P11-repair-intake`)

The source states `lem:P15-reg-error` for `J_ε = M_{ϑ_ε}S_ε`; the Lean is proved for the landed
repaired regularizer `J^♭_ε = M_{ϑ_ε}Π_ε`, in which the Gaussian Fourier multiplier is replaced
by the mode cutoff `Π_ε(k) = 1_{|k| ≤ 1/ε}`. The cutoff half is a contraction rather than merely
bounded, and here it admits a **one-step high-frequency proof** with the strictly better rate
`(max ε ε')^ν` in place of `(max ε ε')^{ν/(ν+2)}`: `Π_ε(k) ≠ Π_{ε'}(k)` forces
`|k| > (max ε ε')^{-1}`, hence `⟨k,η⟩ > (max ε ε')^{-1}` and `⟨k,η⟩^{q_0} ≤ (max ε ε')^ν B(t,k,η)`
with no low/high split and no optimization in `R`. **The source's mean-value step
`|σ_ε − σ_{ε'}| ≤ |ε²−ε'²|⟨k,η⟩²` is false for an indicator and is not used.**

## Divergence — the `J^♭_ε` half's modulus is `C_J·ϖ`

`eq:P15-Seps-error` displays the *same* `ϖ` for both halves, but the `J^♭_ε` half cannot avoid
`lem:P15-reg-bounded`'s constant: absorbing the heat convolution is bounded and **not** a
contraction (`rem:P15-no-contraction-claim`), so its bound carries a factor `C_J ≥ 1` that the
landed two-term `varpi` — pinned to what the `S_ε` half produces, with no constant — cannot
absorb on the whole regime `max ε ε' ≤ 1`. This is the source's own "**enlarging `ϖ` if necessary
to dominate both rate functions**" at the end of `lem:P15-reg-error`'s Step 2, made explicit.

## Divergence — the member-wise convention

As in `RegularizerBounded.lean`: the regularizer is applied to each member of the velocity-moment
family separately, i.e. the quantity bounded is `∑_α ‖⟨∇⟩^{q_0}((R_ε − R_{ε'})(v^α h)^)‖_{L²}`
rather than `‖·‖_{X_low}` of the moment family recomputed for `(R_ε − R_{ε'})h`. For `J^♭_ε` the
two readings agree exactly (`Π_ε` is `k`-only and `Θ_ε ∗` is a convolution in `η`, so both commute
with `∂_η^α`); for the Gaussian `S_ε` they differ by the Leibniz terms of `lem:P00-Smap`.

## Interval and regime

`ε, ε' ∈ (0, 1]` — the mean-value/optimization step needs `max ε ε' ≤ 1` and nothing more — and
`t` is a single frozen time, arbitrary. The energy bound `𝔐` is the hypothesis, not a conclusion:
these are statements *on the energy ball*, exactly as `lem:P15-reg-error` is.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## Item 21 — the modulus `ϖ` -/

/-- **The spectral gap `ν := σ + 1 − q_0`** between the `X_low` order and the Gevrey order.
Positive exactly by `q0Admissible`'s second clause. -/
noncomputable def nuOf (P : LDParameters d) (q0 : ℝ) : ℝ := P.sigma + 1 - q0

theorem nuOf_pos {P : LDParameters d} {q0 : ℝ} (hq0 : q0Admissible P q0) :
    0 < nuOf P q0 := by
  have := hq0.2
  rw [nuOf]; linarith

theorem two_add_nuOf_pos {P : LDParameters d} {q0 : ℝ} (hq0 : q0Admissible P q0) :
    0 < nuOf P q0 + 2 :=
  by linarith [nuOf_pos hq0]

/-- **The numerical constant of `eq:P15-varpi-decay`.** `C_ϖ = 3 = 1 + 2`: one from the
low-frequency mean-value term and two from the high-frequency bound `|σ_ε − σ_{ε'}| ≤ 2`. It is a
pure number — the whole `(d, P, q_0)`-dependence of the modulus sits in the exponent. -/
noncomputable def Cvarpi : ℝ := 3

theorem Cvarpi_pos : 0 < Cvarpi := by rw [Cvarpi]; norm_num

/-- **`eq:P15-varpi-decay`, the modulus `ϖ(ε,ε')`** produced by the frequency split at the
optimized radius `R = (ε^♯)^{-1/(ν+2)}`, `ε^♯ := max ε ε'`:

    ϖ(ε,ε') := (ε^♯)^{(2ν+2)/(ν+2)} + 2·(ε^♯)^{ν/(ν+2)} .

The first summand is the low-frequency contribution `|ε²−ε'²|R²`, the second the high-frequency
contribution `2R^{-ν}`. -/
noncomputable def varpi (d : ℕ) (P : LDParameters d) (q0 eps eps' : ℝ) : ℝ :=
  max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2))
    + 2 * max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2))

theorem varpi_def (d : ℕ) (P : LDParameters d) (q0 eps eps' : ℝ) :
    varpi d P q0 eps eps'
      = max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2))
          + 2 * max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) := rfl

theorem varpi_nonneg (d : ℕ) (P : LDParameters d) {q0 eps eps' : ℝ}
    (heps : 0 < eps) : 0 ≤ varpi d P q0 eps eps' := by
  have hm : (0 : ℝ) < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have h1 : (0 : ℝ) ≤ max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2)) :=
    Real.rpow_nonneg hm.le _
  have h2 : (0 : ℝ) ≤ max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) :=
    Real.rpow_nonneg hm.le _
  rw [varpi]
  linarith

/-- **`eq:P15-varpi-decay`.** The modulus decays at the (deliberately unoptimized) rate
`(ε^♯)^{ν/(ν+2)}`, with `ν = σ+1−q_0 > 0`: the low-frequency exponent `(2ν+2)/(ν+2)` exceeds the
high-frequency one `ν/(ν+2)`, so on `ε^♯ ≤ 1` the first summand is dominated by the second. -/
theorem varpi_le (d : ℕ) (P : LDParameters d) {q0 eps eps' : ℝ} (hq0 : q0Admissible P q0)
    (heps : 0 < eps) (hmax : max eps eps' ≤ 1) :
    varpi d P q0 eps eps' ≤ Cvarpi * max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) := by
  have hm : (0 : ℝ) < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have hnu : 0 < nuOf P q0 := nuOf_pos hq0
  have hden : 0 < nuOf P q0 + 2 := by linarith
  have hexp : nuOf P q0 / (nuOf P q0 + 2) ≤ (2 * nuOf P q0 + 2) / (nuOf P q0 + 2) := by
    refine div_le_div_of_nonneg_right ?_ hden.le
    linarith
  have hlow : max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2))
      ≤ max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hm hmax hexp
  rw [varpi, Cvarpi]
  linarith

/-! ## The scalar ingredients of the frequency split -/

/-- `|e^{-a} − e^{-b}| ≤ |a − b|` for `a, b ≥ 0` — the mean-value step of `lem:P15-reg-error`'s
low-frequency half, in the only form it is used.

Proved without the mean value theorem: `e^{-x} − e^{-y} = e^{-x}(1 − e^{-(y−x)})` for `x ≤ y`, and
`1 − e^{-u} ≤ u` is `Real.add_one_le_exp` at `-u`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    intro x y hx hxy
    have hfac : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : Real.exp (-x) ≤ 1 := by
      have := Real.exp_le_exp.mpr (show -x ≤ (0 : ℝ) by linarith)
      simpa using this
    have h2 : Real.exp (-(y - x)) ≤ 1 := by
      have := Real.exp_le_exp.mpr (show -(y - x) ≤ (0 : ℝ) by linarith)
      simpa using this
    have h3 : -(y - x) + 1 ≤ Real.exp (-(y - x)) := Real.add_one_le_exp _
    have hpos : 0 < Real.exp (-x) := Real.exp_pos _
    rw [hfac]
    nlinarith
  rcases le_total a b with h | h
  · have h1 := key a b ha h
    have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (-a) - Real.exp (-b)),
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    linarith
  · have h1 := key b a hb h
    have h2 : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (by linarith : Real.exp (-a) - Real.exp (-b) ≤ 0),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - b)]
    linarith

/-- The mean-value bound on the Gaussian symbol difference,
`|σ_ε(k,η) − σ_{ε'}(k,η)| ≤ |ε² − ε'²|·⟨k,η⟩²`. -/
theorem abs_sepsSymbol_sub_le (eps eps' : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    |sepsSymbol eps k η - sepsSymbol eps' k η|
      ≤ |eps ^ 2 - eps' ^ 2| * mixedBracket k η ^ 2 := by
  have hB : (0 : ℝ) ≤ mixedBracket k η ^ 2 := sq_nonneg _
  have e1 : sepsSymbol eps k η = Real.exp (-(eps ^ 2 * mixedBracket k η ^ 2)) := by
    rw [sepsSymbol]; congr 1; ring
  have e2 : sepsSymbol eps' k η = Real.exp (-(eps' ^ 2 * mixedBracket k η ^ 2)) := by
    rw [sepsSymbol]; congr 1; ring
  have h := abs_exp_neg_sub_le (a := eps ^ 2 * mixedBracket k η ^ 2)
      (b := eps' ^ 2 * mixedBracket k η ^ 2) (by positivity) (by positivity)
  rw [e1, e2]
  refine h.trans (le_of_eq ?_)
  rw [show eps ^ 2 * mixedBracket k η ^ 2 - eps' ^ 2 * mixedBracket k η ^ 2
      = (eps ^ 2 - eps' ^ 2) * mixedBracket k η ^ 2 from by ring, abs_mul, abs_of_nonneg hB]

/-- **Transfer between two weighted functionals at two different fields.** A pointwise bound on
`W·‖c‖` by `V·‖a‖` transfers to `𝓜(Wc) ≤ 𝓜(Va)`.

The landed `weightedCoeffSq_*` API moves the weight at a fixed field
(`weightedCoeffSq_mono_weight`, `weightedCoeffSq_le_of_le_mul`) or the field at a fixed weight
(`weightedCoeffSq_mono_field`); the regularizer errors move both at once, because the symbol
difference is naturally read as part of the weight. -/
theorem weightedCoeffSq_le_of_weight_norm_le {W V : MixedWeight d d}
    {c a : CoeffIndex d d → ℂ} (hW : ∀ k η, 0 ≤ W k η) (hV : ∀ k η, 0 ≤ V k η)
    (h : ∀ k η, W k η * ‖c (k, η)‖ ≤ V k η * ‖a (k, η)‖) :
    weightedCoeffSq W c ≤ weightedCoeffSq V a := by
  rw [weightedCoeffSq, weightedCoeffSq]
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun η => ?_
  have e1 : ENNReal.ofReal (W k η) ^ 2 * ‖c (k, η)‖ₑ ^ 2
      = ENNReal.ofReal (W k η * ‖c (k, η)‖) ^ 2 := by
    rw [ENNReal.ofReal_mul (hW k η), mul_pow, ofReal_norm_eq_enorm]
  have e2 : ENNReal.ofReal (V k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2
      = ENNReal.ofReal (V k η * ‖a (k, η)‖) ^ 2 := by
    rw [ENNReal.ofReal_mul (hV k η), mul_pow, ofReal_norm_eq_enorm]
  rw [e1, e2]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h k η)) 2

/-- `√𝓜((C·B)a) ≤ C·‖a‖_{B}`: a constant multiple of the Gevrey weight costs exactly that
constant on the norm. -/
theorem coeffNorm_const_mul_gevrey (P : LDParameters d) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a ≠ ⊤) :
    Real.sqrt (weightedCoeffSq
        (fun k η => C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) a).toReal
      ≤ C * gevreyNormB P t a := by
  have hle : weightedCoeffSq
      (fun k η => C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) a
      ≤ ENNReal.ofReal C ^ 2
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a :=
    weightedCoeffSq_le_of_le_mul hC (fun k η => le_rfl) a
  have hne : ENNReal.ofReal C ^ 2
      * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  calc Real.sqrt (weightedCoeffSq
          (fun k η => C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) a).toReal
      ≤ Real.sqrt (ENNReal.ofReal C ^ 2
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a).toReal :=
        Real.sqrt_le_sqrt (ENNReal.toReal_mono hne hle)
    _ = C * gevreyNormB P t a := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC,
          Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, gevreyNormB_def]

/-! ## Item 22 — the `S_ε` error -/

/-- **`lem:P15-reg-error`, `eq:P15-Seps-error`, the `S_ε` half.**

On the energy ball `𝓔_t(h) ≤ 𝔐`,

    ‖(S_ε − S_{ε'})h‖_{X_low} ≤ ϖ(ε,ε')·𝔐 ,

with `ϖ` the modulus of item 21 and no dependence on `t`, on the horizon or on `h` beyond `𝔐`.

The hypothesis `hM` is `EnergyBootstrap.enerFun P fcoeff t ≤ M` written out at
`fcoeff t α = mixedCoeffUncurry (b α)`, which is that definition unfolded.

## The split does not need a decomposition of the functional

The source's frequency split is a case distinction on `⟨k,η⟩ ≤ R`, and it is natural to expect it
to need a "restrict the weight to a sublevel set and add" decomposition of `weightedCoeffSq`.
It does not, because **both majorants are multiples of the same weight** `B(t,·)`: below `R` the
mean-value bound gives `⟨k,η⟩^{q_0}|σ_ε−σ_{ε'}| ≤ (ε^♯)²R²·B(t,k,η)`, above `R` the trivial bound
gives `⟨k,η⟩^{q_0}|σ_ε−σ_{ε'}| ≤ 2R^{-ν}·B(t,k,η)`, and since both coefficients are nonnegative the
disjunction collapses **pointwise** to `⟨k,η⟩^{q_0}|σ_ε−σ_{ε'}| ≤ ϖ(ε,ε')·B(t,k,η)` at every
frequency (`hsym` in the proof). Only then is the functional touched, once, through
`weightedCoeffSq_le_of_weight_norm_le`. That is why `ϖ` records **both** terms rather than their
maximum: the sum is what makes the collapse valid with no case analysis surviving into the
integral.

## `hmax` is retained and unused

`max ε ε' ≤ 1` is **not** needed for this bound — the two scalar identities `(ε^♯)²R²` and
`R^{-ν}` hold at the optimized radius for every `ε^♯ > 0`. It is kept because it is the regime
`lem:P15-reg-error` is stated on and because `varpi_le`, the decay statement every consumer
actually uses, does need it; the binder is underscored on the same convention as
`MomentSup.sqrt_integral_norm_iteratedCoordDerivX_sq_le`'s `_hmu`. -/
theorem Seps_sub_xlow_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {eps eps' t M : ℝ} (heps : 0 < eps) (heps' : 0 < eps') (_hmax : max eps eps' ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hM : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b α)) ≤ M) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry
        (fun k => Seps eps (b α) k - Seps eps' (b α) k))
      ≤ varpi d P q0 eps eps' * M := by
  have hEpos : 0 < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have hnu : 0 < nuOf P q0 := nuOf_pos hq0
  have hden : 0 < nuOf P q0 + 2 := by linarith
  have hnuval : nuOf P q0 = P.sigma + 1 - q0 := rfl
  have hq0le : q0 ≤ P.sigma + 1 := hq0.2.le
  have hvarpi0 : 0 ≤ varpi d P q0 eps eps' := varpi_nonneg d P heps
  have hnn1 : (0 : ℝ) ≤ max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2)) :=
    Real.rpow_nonneg hEpos.le _
  have hnn2 : (0 : ℝ) ≤ max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) :=
    Real.rpow_nonneg hEpos.le _
  -- the optimized radius `R = (ε^♯)^{-1/(ν+2)}` and the two identities it satisfies
  have hRpos : 0 < max eps eps' ^ (-(1 / (nuOf P q0 + 2))) := Real.rpow_pos_of_pos hEpos _
  have hR2 : (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ 2
      = max eps eps' ^ (-(2 / (nuOf P q0 + 2))) := by
    rw [← Real.rpow_natCast (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) 2,
      ← Real.rpow_mul hEpos.le]
    congr 1
    push_cast
    ring
  have hlowid : max eps eps' ^ 2 * (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ 2
      = max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2)) := by
    rw [hR2, ← Real.rpow_natCast (max eps eps') 2, ← Real.rpow_add hEpos]
    congr 1
    push_cast
    field_simp
    ring
  have hhighid : (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ (-nuOf P q0)
      = max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) := by
    rw [← Real.rpow_mul hEpos.le]
    congr 1
    field_simp
  -- the pointwise symbol bound: `⟨k,η⟩^{q_0}|σ_ε − σ_{ε'}| ≤ ϖ·B(t,k,η)` at every frequency
  have hsym : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevWeight q0 k η * |sepsSymbol eps k η - sepsSymbol eps' k η|
        ≤ varpi d P q0 eps eps'
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
    intro k η
    have hB : 0 < mixedBracket k η := mixedBracket_pos k η
    have hGpos : 0 < sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
      sobolevGevreyWeight_pos _ _ _ k η
    have hvarpi_eq : varpi d P q0 eps eps'
        = max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2))
            + 2 * max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2)) := rfl
    rcases le_or_gt (mixedBracket k η) (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) with hc | hc
    · -- low frequencies: the mean-value bound, paid for by `⟨k,η⟩ ≤ R`
      have hlowW : sobolevWeight q0 k η
          ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
        sobolevWeight_le_sobolevGevreyWeight P t hq0le k η
      have hepsq : |eps ^ 2 - eps' ^ 2| ≤ max eps eps' ^ 2 := by
        have h1 : eps ≤ max eps eps' := le_max_left _ _
        have h2 : eps' ≤ max eps eps' := le_max_right _ _
        rw [abs_le]
        constructor <;> nlinarith [heps.le, heps'.le]
      have hBR : mixedBracket k η ^ 2
          ≤ (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ 2 :=
        pow_le_pow_left₀ hB.le hc 2
      have hdiff : |sepsSymbol eps k η - sepsSymbol eps' k η|
          ≤ max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2)) := by
        refine (abs_sepsSymbol_sub_le eps eps' k η).trans ?_
        rw [← hlowid]
        exact mul_le_mul hepsq hBR (sq_nonneg _) (sq_nonneg _)
      have hstep : sobolevWeight q0 k η * |sepsSymbol eps k η - sepsSymbol eps' k η|
          ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
              * max eps eps' ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2)) :=
        mul_le_mul hlowW hdiff (abs_nonneg _) hGpos.le
      refine hstep.trans ?_
      rw [hvarpi_eq]
      nlinarith [hGpos.le, hnn1, hnn2]
    · -- high frequencies: the trivial symbol bound, paid for by the spectral gap `ν`
      have hdiff2 : |sepsSymbol eps k η - sepsSymbol eps' k η| ≤ 2 := by
        have h1 := sepsSymbol_le_one (n := d) eps k η
        have h2 := sepsSymbol_pos (n := d) eps k η
        have h3 := sepsSymbol_le_one (n := d) eps' k η
        have h4 := sepsSymbol_pos (n := d) eps' k η
        rw [abs_le]
        constructor <;> linarith
      have hinv : mixedBracket k η ^ (-nuOf P q0)
          ≤ (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ (-nuOf P q0) := by
        have hRB : (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ nuOf P q0
            ≤ mixedBracket k η ^ nuOf P q0 :=
          Real.rpow_le_rpow hRpos.le hc.le hnu.le
        rw [Real.rpow_neg hB.le, Real.rpow_neg hRpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hRpos _) hRB
      have hsplit : sobolevWeight q0 k η
          = sobolevWeight (P.sigma + 1) k η * mixedBracket k η ^ (-nuOf P q0) := by
        rw [sobolevWeight_apply, sobolevWeight_apply, ← Real.rpow_add hB]
        congr 1
        rw [hnuval]
        ring
      have hle1 : sobolevWeight (P.sigma + 1) k η
          ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
        sobolevWeight_le_sobolevGevreyWeight P t le_rfl k η
      have hstep : sobolevWeight q0 k η
          ≤ max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2))
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
        rw [hsplit]
        calc sobolevWeight (P.sigma + 1) k η * mixedBracket k η ^ (-nuOf P q0)
            ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * (max eps eps' ^ (-(1 / (nuOf P q0 + 2)))) ^ (-nuOf P q0) :=
              mul_le_mul hle1 hinv (Real.rpow_nonneg hB.le _) hGpos.le
          _ = max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2))
                * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
              rw [hhighid]; ring
      have hfin2 : sobolevWeight q0 k η * |sepsSymbol eps k η - sepsSymbol eps' k η|
          ≤ (max eps eps' ^ (nuOf P q0 / (nuOf P q0 + 2))
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) * 2 :=
        mul_le_mul hstep hdiff2 (abs_nonneg _) (by positivity)
      refine hfin2.trans ?_
      rw [hvarpi_eq]
      nlinarith [hGpos.le, hnn1, hnn2]
  -- per multi-index, then sum
  have hper : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry
          (fun k => Seps eps (b α) k - Seps eps' (b α) k))
        ≤ varpi d P q0 eps eps' * gevreyNormB P t (mixedCoeffUncurry (b α)) := by
    intro α hα
    have htransfer : weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (fun k => Seps eps (b α) k - Seps eps' (b α) k))
        ≤ weightedCoeffSq
            (fun k η => varpi d P q0 eps eps'
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η)
            (mixedCoeffUncurry (b α)) := by
      refine weightedCoeffSq_le_of_weight_norm_le
        (fun k η => (sobolevWeight_pos q0 k η).le)
        (fun k η => by
          have := (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k η).le
          positivity)
        (fun k η => ?_)
      have hfield : ‖mixedCoeffUncurry
            (fun k => Seps eps (b α) k - Seps eps' (b α) k) (k, η)‖
          = |sepsSymbol eps k η - sepsSymbol eps' k η| * ‖b α k η‖ := by
        simp only [mixedCoeffUncurry_apply, Pi.sub_apply, Seps_apply]
        rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hfield]
      simp only [mixedCoeffUncurry_apply]
      calc sobolevWeight q0 k η * (|sepsSymbol eps k η - sepsSymbol eps' k η| * ‖b α k η‖)
          = sobolevWeight q0 k η * |sepsSymbol eps k η - sepsSymbol eps' k η|
              * ‖b α k η‖ := by ring
        _ ≤ varpi d P q0 eps eps'
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖b α k η‖ :=
            mul_le_mul_of_nonneg_right (hsym k η) (norm_nonneg _)
    have hne : weightedCoeffSq
        (fun k η => varpi d P q0 eps eps'
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η)
        (mixedCoeffUncurry (b α)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (weightedCoeffSq_le_of_le_mul hvarpi0
        (fun k η => le_rfl) (mixedCoeffUncurry (b α)))
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hfin α hα)
    calc sobolevNormQ q0 (mixedCoeffUncurry
            (fun k => Seps eps (b α) k - Seps eps' (b α) k))
        ≤ Real.sqrt (weightedCoeffSq
            (fun k η => varpi d P q0 eps eps'
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η)
            (mixedCoeffUncurry (b α))).toReal := by
          rw [sobolevNormQ_def]
          exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hne htransfer)
      _ ≤ varpi d P q0 eps eps' * gevreyNormB P t (mixedCoeffUncurry (b α)) :=
          coeffNorm_const_mul_gevrey P t hvarpi0 _ (hfin α hα)
  calc xlowNorm P q0 (fun α => mixedCoeffUncurry
          (fun k => Seps eps (b α) k - Seps eps' (b α) k))
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          varpi d P q0 eps eps' * gevreyNormB P t (mixedCoeffUncurry (b α)) :=
        Finset.sum_le_sum hper
    _ = varpi d P q0 eps eps'
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              gevreyNormB P t (mixedCoeffUncurry (b α)) := by
        rw [Finset.mul_sum]
    _ ≤ varpi d P q0 eps eps' * M := mul_le_mul_of_nonneg_left hM hvarpi0

/-! ## The mode-cutoff difference

The `J^♭_ε` half's first summand rests on a single observation: the two mode cutoffs agree except
at high lattice frequency, and there the spectral gap `ν` pays for the whole rate in **one** step —
no low/high split, no optimization in `R`, and a strictly better exponent than the `S_ε` half's.
Both lemmas below are complete; they are what item 23's first summand consumes. -/

/-- **The mode cutoffs differ only at high lattice frequency.**

`Π_ε(k) = 1_{|k| ≤ 1/ε}`, so `Π_ε(k) ≠ Π_{ε'}(k)` forces `|k| > 1/max(ε,ε')`: at
`|k| ≤ 1/max(ε,ε') ≤ min(1/ε, 1/ε')` both indicators equal `1`. -/
theorem latticeNorm_gt_of_Pieps_ne {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    {k : LatticeVec d} (hne : Pieps eps k ≠ Pieps eps' k) :
    (max eps eps')⁻¹ < latticeNorm k := by
  by_contra hcon
  have hle : latticeNorm k ≤ (max eps eps')⁻¹ := not_lt.mp hcon
  have h1 : (max eps eps')⁻¹ ≤ eps⁻¹ := inv_anti₀ heps (le_max_left _ _)
  have h2 : (max eps eps')⁻¹ ≤ eps'⁻¹ := inv_anti₀ heps' (le_max_right _ _)
  exact hne (by rw [Pieps_eq_one_of_le (hle.trans h1), Pieps_eq_one_of_le (hle.trans h2)])

/-- **The one-step rate of the mode-cutoff difference.**

Wherever the two cutoffs differ, `⟨k,η⟩ ≥ |k| > 1/ε^♯` and therefore

    ⟨k,η⟩^{q_0} = ⟨k,η⟩^{σ+1}⟨k,η⟩^{-ν} ≤ (ε^♯)^{ν} B(t,k,η) ,

with `ε^♯ = max(ε,ε')`. This is the `S_ε` half's high-frequency step with the cutoff radius
supplied by `Π_ε` itself rather than optimized — which is why the exponent is the bare `ν` and not
`ν/(ν+2)` (register entry `MATH-P11-repair-intake`). -/
theorem sobolevWeight_le_of_Pieps_ne (P : LDParameters d) {q0 t : ℝ}
    (hq0 : q0Admissible P q0) {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    {k : LatticeVec d} (hne : Pieps eps k ≠ Pieps eps' k) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q0 k η
      ≤ max eps eps' ^ nuOf P q0
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
  have hB : 0 < mixedBracket k η := mixedBracket_pos k η
  have hnu : 0 < nuOf P q0 := nuOf_pos hq0
  have hmpos : 0 < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have hminv : 0 < (max eps eps')⁻¹ := inv_pos.mpr hmpos
  have hk : (max eps eps')⁻¹ < latticeNorm k := latticeNorm_gt_of_Pieps_ne heps heps' hne
  have hBge : (max eps eps')⁻¹ < mixedBracket k η :=
    lt_of_lt_of_le hk (latticeNorm_le_mixedBracket k η)
  -- `⟨k,η⟩^{-ν} ≤ (ε^♯)^{ν}`
  have hinv : mixedBracket k η ^ (-nuOf P q0) ≤ max eps eps' ^ nuOf P q0 := by
    have hmono : ((max eps eps')⁻¹) ^ nuOf P q0 ≤ mixedBracket k η ^ nuOf P q0 :=
      Real.rpow_le_rpow hminv.le hBge.le hnu.le
    have hpos : (0 : ℝ) < ((max eps eps')⁻¹) ^ nuOf P q0 :=
      Real.rpow_pos_of_pos hminv _
    have hval : (((max eps eps')⁻¹) ^ nuOf P q0)⁻¹ = max eps eps' ^ nuOf P q0 := by
      rw [Real.inv_rpow hmpos.le, inv_inv]
    rw [Real.rpow_neg hB.le, ← hval]
    exact inv_anti₀ hpos hmono
  -- split the Sobolev weight at the Gevrey order
  have hsplit : sobolevWeight q0 k η
      = sobolevWeight (P.sigma + 1) k η * mixedBracket k η ^ (-nuOf P q0) := by
    rw [sobolevWeight_apply, sobolevWeight_apply, ← Real.rpow_add hB]
    congr 1
    rw [nuOf]
    ring
  have hle1 : sobolevWeight (P.sigma + 1) k η
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
    sobolevWeight_le_sobolevGevreyWeight P t le_rfl k η
  have hG0 : (0 : ℝ) ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
    (sobolevGevreyWeight_pos _ _ _ k η).le
  rw [hsplit]
  calc sobolevWeight (P.sigma + 1) k η * mixedBracket k η ^ (-nuOf P q0)
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * max eps eps' ^ nuOf P q0 :=
        mul_le_mul hle1 hinv (Real.rpow_nonneg hB.le _) hG0
    _ = max eps eps' ^ nuOf P q0
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by ring

/-! ## Item 23 — the `J^♭_ε` error: **NOT FORMALIZED**, and why

**`lem:P15-reg-error`, `eq:P15-Seps-error`, the `J^♭_ε` half — no declaration.**

Same statement with the repaired regularizer `J^♭_ε = M_{Θ_ε}Π_ε` in place of `S_ε`, and with the
modulus `C_J·ϖ` rather than the bare `ϖ` the source displays.

## The modulus is `C_J·ϖ`, and that is the source's own instruction

Absorbing the heat convolution costs `C_J`, and `C_J` is not `1`: `rem:P15-no-contraction-claim`
says in as many words that the regularizers are *bounded* on `𝓔_t` and **not** contractions. So
the first summand below is bounded by `C_J(ε^♯)^{ν}𝔐`, and `C_J(ε^♯)^{ν} ≤ ϖ(ε,ε')` would need
`C_J(ε^♯)^{ν(ν+1)/(ν+2)} ≤ 2`, which fails on the stated regime `max ε ε' ≤ 1` — it holds only
below an `ε`-threshold depending on `C_J`. `lem:P15-reg-error`'s own Step 2 anticipates exactly
this: it produces the first summand "up to an absolute multiplicative constant", the second for
"an analogous rate function `ϖ'`", and then says "**enlarging `ϖ` if necessary to dominate both
rate functions**". The landed `varpi` is pinned to the two-term formula the `S_ε` half produces,
with no constant, so the enlargement is made explicit here as the factor `C_J`.

## The route, and what is left

    J^♭_ε − J^♭_{ε'} = M_{Θ_ε}(Π_ε − Π_{ε'}) + (M_{Θ_ε} − M_{Θ_{ε'}})Π_{ε'} .

**First summand — done, and it is the easy half.** Its entire content is
`latticeNorm_gt_of_Pieps_ne` and `sobolevWeight_le_of_Pieps_ne` above, both proved: wherever the
cutoffs differ, `⟨k,η⟩^{q_0} ≤ (ε^♯)^{ν}B(t,k,η)` in **one** step, with no frequency split and no
optimization in `R`, and at the strictly better exponent `ν` instead of `ν/(ν+2)`. The assembly is
`weightedCoeffSq_le_of_weight_norm_le` against that pointwise bound, then `gevreyNormB_Jeps_le`
(item 20) to absorb the surviving heat convolution at cost `C_J`.

**Second summand — open, and the obvious route is refuted.** It needs
`(M_{Θ_ε} − M_{Θ_{ε'}})Π_{ε'}` small from `X_low` back to `𝓔_t`.

*What does not work, and must not be attempted again.* Any route that sees the kernel difference
only through Young's inequality is dead, because Young sees it only through `‖Θ_ε − Θ_{ε'}‖_{L¹}`,
and **that quantity does not decay with `max(ε,ε')`**: `Θ_ε` and `Θ_{ε'}` are probability
densities at scales `ε` and `ε'`, so when `ε ≪ ε'` they are nearly mutually singular and the `L¹`
distance tends to `2`. Taking `ε = (ε')²` with `ε' → 0` gives `max(ε,ε') → 0` while
`∫|Θ_ε − Θ_{ε'}| → 2`, so no bound `∫|Θ_ε − Θ_{ε'}|e^{λ(0)⟨w⟩^{s}}⟨w⟩^{σ+1}dw ≤ C(max ε ε')^{θ}`
can hold for any `θ > 0`. The same example rules out the low/high split in `w`: the two kernels
are individually concentrated at *different* scales, so neither is small where the other lives.

*What does work — and what it costs.* The gain is not in the kernel, it is in the **velocity
moments**, exactly as the source says. On the `v` side the operator is multiplication by
`ϑ_ε(v) − ϑ_{ε'}(v) = e^{-ε²|v|²} − e^{-ε'²|v|²}`, with
`|ϑ_ε − ϑ_{ε'}| ≤ min(|ε²−ε'²||v|², 2)`; so it is `O((ε^♯)²R²)` on `|v| ≤ R` and on `|v| > R` it
is paid for by `‖f‖_{L²(|v|>R)} ≤ R^{-j}‖|v|^{j}f‖_{L²}`, at `R ≈ 1/ε^♯`. Two things are missing.
**(i)** A Plancherel bridge on the velocity fibre: the coefficient carrier holds `ĥ(k,·)`, so an
`η`-convolution has to be recognized as a `v`-multiplier before `|ϑ_ε − ϑ_{ε'}|` can be used at
all, and no such fibrewise bridge exists in either repository. **(ii)** At the top index
`|α| = ⌊m⌋` there is no further moment: the tail estimate consumes `|v|^{j}(v^α h)`, i.e. the
member `b (α + β)` of the moment family, which `𝓔_t` carries only for `|α + β| ≤ ⌊m⌋`. The honest
statement therefore probably loses one moment order — bounding `∑_{|α| ≤ ⌊m⌋−1}` by
`∑_{|α| ≤ ⌊m⌋}` — and the source's "controlled by the `m ≥ 1` velocity moments already carried in
`X_low` and `𝓔_t`" glosses that.

What is **not** a blocker, contrary to an earlier report: no decomposition of `weightedCoeffSq`
over a frequency region is needed. As item 22's docstring records, the majorants are multiples of
the same weight `B(t,·)`, so the case distinction collapses pointwise before any integral.

## What the intended statement was

    xlowNorm P q0 (fun α => mixedCoeffUncurry
        (fun k => Jeps eps (b α) k - Jeps eps' (b α) k))
      ≤ CJ d P eps1 * varpi d P q0 eps eps' * M

under `q0Admissible P q0`, `0 ≤ t`, `0 < eps`, `0 < eps'`, `eps, eps' ≤ eps1 ≤ 1`, the standing
measurability/`L²`/finiteness of the moment family `b`, and `∑_α gevreyNormB P t (b α) ≤ M`.
It is **not** declared: a `sorry`-carrying declaration is forbidden here, and asserting a weaker
statement that does close would be theorem drift. Register entry
`MATH-P15-Jeps-error-velocity` carries the obligation; the two lemmas above are the first
summand's whole content and stay.
-/

end Limit

end LandauDamping
