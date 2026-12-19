import LandauDamping.Limit.CauchyRepair.Product
import LandauDamping.Limit.Profile.Moments

/-!
# P15a Layer H-D, second seam — the streaming multiplier costs exactly one Sobolev order

Every term of the profile difference equation whose data factor is a *moment bracket*
`dtMoment t c α` carries the streaming symbol `i(η − t·k)_j`, and `norm_dtSymbol_le` prices it at
`(1 + |t|)·⟨k,η⟩`: one power of the bracket, with a `(1+|t|)` in front (blueprint finding **M1**).
The product estimate `shearDot_vector_sobolevNormQ_le` measures its data factor in `H^{q_0}`, so a
bracket must be *paid for* out of the family's regularity — which is why the uniqueness class
carries one Sobolev order above `q_0` and spends it here, once.

## What is general and what is about `𝒟ₜ`

`weightedCoeffSq_symbol_mul_le` and `sobolevNormQ_symbol_mul_le` are about an **arbitrary** Fourier
multiplier dominated by `C·⟨k,η⟩^{-n}`-many powers — they are the norm-level form of the
"multiplier costs `n` orders" bookkeeping and carry no Landau-damping object. Only
`sobolevNormQ_dtMoment_le` is about `𝒟ₜ`, and its content is the two-term shape of `dtMoment`: one
summand with a bracket to pay for, one lower moment with nothing to pay.

## The `≠ ⊤` conjunct is not decoration

`sobolevNormQ` is a `toReal`, so a bound on it is vacuous on the infinite branch. Both estimates
below therefore return **finiteness of the left-hand side together with the bound**: that is what
`sobolevNormQ_add_le`, `l1L2Norm_le_sobolevNormQ` and the Cauchy–Schwarz of `Pairing.lean` all
consume, and it is exactly the gap `Product.lean`'s own page flags ("items 23–24 do not assert
`≠ ⊤` for their left-hand side. Layer H is where that becomes load-bearing").

## Interval and regime

Every real `t` — the constant is `1 + |t|`, even in `t` — every real Sobolev order `q`, every
`n ≥ 0`, every `d`. `shearDot_dtMoment_split` is an identity at a fixed frequency, valid for every
`t`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `rem:P15a-vbeta-Jeps` (the split "one lower moment, no
extra derivative", which the source defers and which `shearDot_dtMoment_split` carries out) and the
`𝒟ₜ`-pricing inside `lem:P15a-product`'s application
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D, item 42 and the multiplier bounds its
consumers need — the blueprint's item 49 at a general symbol).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Measurability of the streaming symbol on the coefficient carrier -/

/-- The uncurried streaming symbol is measurable on `coeffMeasure d d`: the lattice factor of
`CoeffIndex d d` is countable and discrete, so `measurable_from_prod_countable_right` reduces this
to continuity in `η` at a frozen `k`. -/
theorem measurable_dtSymbol_uncurry (t : ℝ) (j : Fin d) :
    Measurable fun p : CoeffIndex d d => Nonlinear.dtSymbol t p.1 p.2 j := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      Nonlinear.dtSymbol t k η j := by
    simp only [Nonlinear.dtSymbol_apply]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_id.sub continuous_const)))
  exact hcont.measurable

/-- A Fourier multiplier times a coefficient field is a.e.-strongly measurable on `coeffMeasure`
when both factors are. -/
theorem aestronglyMeasurable_symbol_mul
    {μs : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hμ : Measurable fun p : CoeffIndex d d => μs p.1 p.2) (g : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry g) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffUncurry (fun k η => μs k η * g k η)) (coeffMeasure d d) :=
  hμ.aestronglyMeasurable.mul hm

/-! ## A multiplier dominated by `C·⟨k,η⟩^{n}` costs `n` Sobolev orders -/

/-- **The weighted coefficient square under a dominated multiplier.**

If `|μ(k,η)| ≤ C·⟨k,η⟩^{n}` pointwise then

    𝓜_{⟨·⟩^{q}}(μ·g) ≤ C²·𝓜_{⟨·⟩^{q+n}}(g) ,

with no measurability, summability or finiteness hypothesis: both sides are `[0,∞]`-valued and the
comparison is pointwise under `∑'_k ∫⁻ dη`.

Faithfulness: exact (helper; the norm-level form of the blueprint's item 49, at a general
symbol). -/
theorem weightedCoeffSq_symbol_mul_le {q n C : ℝ} (hC : 0 ≤ C)
    (μs : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hμ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖μs k η‖ ≤ C * mixedBracket k η ^ n)
    (g : MixedCoeffField d d) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (fun k η => μs k η * g k η))
      ≤ ENNReal.ofReal C ^ 2
          * weightedCoeffSq (sobolevWeight (q + n)) (mixedCoeffUncurry g) := by
  rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun η => ?_
  have hbr : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hmu : ‖μs k η‖ₑ
      ≤ ENNReal.ofReal C * ENNReal.ofReal (mixedBracket k η ^ n) := by
    rw [← ENNReal.ofReal_mul hC, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hμ k η)
  have hkey : ‖mixedCoeffUncurry (fun k η => μs k η * g k η) (k, η)‖ₑ
      ≤ ENNReal.ofReal C * ENNReal.ofReal (mixedBracket k η ^ n)
          * ‖mixedCoeffUncurry g (k, η)‖ₑ := by
    rw [mixedCoeffUncurry_apply, enorm_mul, mixedCoeffUncurry_apply]
    gcongr
  have hsplit : ENNReal.ofReal (sobolevWeight (q + n) k η)
      = ENNReal.ofReal (sobolevWeight q k η)
          * ENNReal.ofReal (mixedBracket k η ^ n) := by
    rw [sobolevWeight_apply, sobolevWeight_apply, Real.rpow_add hbr,
      ENNReal.ofReal_mul (Real.rpow_nonneg hbr.le q)]
  calc ENNReal.ofReal (sobolevWeight q k η) ^ 2
          * ‖mixedCoeffUncurry (fun k η => μs k η * g k η) (k, η)‖ₑ ^ 2
      ≤ ENNReal.ofReal (sobolevWeight q k η) ^ 2
          * (ENNReal.ofReal C * ENNReal.ofReal (mixedBracket k η ^ n)
              * ‖mixedCoeffUncurry g (k, η)‖ₑ) ^ 2 := by
        gcongr
    _ = ENNReal.ofReal C ^ 2
          * (ENNReal.ofReal (sobolevWeight (q + n) k η) ^ 2
              * ‖mixedCoeffUncurry g (k, η)‖ₑ ^ 2) := by
        rw [hsplit]; ring

/-- **The Sobolev norm under a dominated multiplier**, with the finiteness the consumers need:

    ‖μ·g‖_{H^{q}} ≤ C·‖g‖_{H^{q+n}} ,

and `𝓜_{⟨·⟩^{q}}(μ·g) ≠ ⊤`.

The `≠ ⊤` conjunct is load-bearing, not decoration: `sobolevNormQ` is a `toReal`, so without it
every downstream triangle inequality and Cauchy–Schwarz would be vacuous on the infinite branch.

Faithfulness: exact (helper; the blueprint's item 49 at a general symbol, with the finiteness
clause added because Layer H consumes it). -/
theorem sobolevNormQ_symbol_mul_le {q n C : ℝ} (hC : 0 ≤ C)
    (μs : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hμ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖μs k η‖ ≤ C * mixedBracket k η ^ n)
    (g : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight (q + n)) (mixedCoeffUncurry g) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (fun k η => μs k η * g k η)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (fun k η => μs k η * g k η))
          ≤ C * sobolevNormQ (q + n) (mixedCoeffUncurry g) := by
  have hle := weightedCoeffSq_symbol_mul_le (q := q) hC μs hμ g
  have hrhs : ENNReal.ofReal C ^ 2
      * weightedCoeffSq (sobolevWeight (q + n)) (mixedCoeffUncurry g) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  have hfin' : weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (fun k η => μs k η * g k η)) ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs hle
  refine ⟨hfin', ?_⟩
  have htoReal : (weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (fun k η => μs k η * g k η))).toReal
      ≤ C ^ 2 * (weightedCoeffSq (sobolevWeight (q + n)) (mixedCoeffUncurry g)).toReal := by
    have h1 := ENNReal.toReal_mono hrhs hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC] at h1
  rw [sobolevNormQ, sobolevNormQ]
  calc Real.sqrt (weightedCoeffSq (sobolevWeight q)
          (mixedCoeffUncurry (fun k η => μs k η * g k η))).toReal
      ≤ Real.sqrt (C ^ 2
          * (weightedCoeffSq (sobolevWeight (q + n)) (mixedCoeffUncurry g)).toReal) :=
        Real.sqrt_le_sqrt htoReal
    _ = C * Real.sqrt (weightedCoeffSq (sobolevWeight (q + n))
          (mixedCoeffUncurry g)).toReal := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-! ## The moment bracket `dtMoment`, priced -/

/-- **The moment bracket costs one Sobolev order, and nothing else.**

    ‖(𝒟ₜc)_α^j‖_{H^{q}} ≤ (1 + |t|)·‖c_α‖_{H^{q+1}} + α_j·‖c_{α−e_j}‖_{H^{q}} ,

with finiteness of the left-hand side. The first summand is the streaming symbol, priced by
`norm_dtSymbol_le` at `(1+|t|)·⟨k,η⟩` (blueprint finding **M1**); the second is
`eq:P07-leibniz`'s single remainder, a **lower** moment with no bracket to pay for — the source's
`rem:P15a-vbeta-Jeps` describes exactly this asymmetry.

`α - Pi.single j 1` is truncated `ℕ` subtraction; at `α j = 0` the second summand dies by its own
coefficient `(α j : ℝ) = 0` rather than by a case split.

Regime: every real `t` (the constant `1 + |t|` is even in `t`), every real `q`, every `d`.

Faithfulness: exact — the honest two-term price of `M4`'s bracket. -/
theorem sobolevNormQ_dtMoment_le (q t : ℝ) (c : (Fin d → ℕ) → MixedCoeffField d d)
    (α : Fin d → ℕ) (j : Fin d)
    (hmα : AEStronglyMeasurable (mixedCoeffUncurry (c α)) (coeffMeasure d d))
    (hmβ : AEStronglyMeasurable (mixedCoeffUncurry (c (α - Pi.single j 1)))
      (coeffMeasure d d))
    (hfin1 : weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry (c α)) ≠ ⊤)
    (hfin0 : weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (c (α - Pi.single j 1))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (dtMoment t c α j)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (dtMoment t c α j))
          ≤ (1 + |t|) * sobolevNormQ (q + 1) (mixedCoeffUncurry (c α))
            + (α j : ℝ) * sobolevNormQ q
                (mixedCoeffUncurry (c (α - Pi.single j 1))) := by
  classical
  -- the streaming half: the symbol is dominated by `(1+|t|)·⟨k,η⟩¹`
  have hdtdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η ^ (1 : ℝ) := by
    intro k η
    rw [Real.rpow_one]
    exact norm_dtSymbol_le t k η j
  have hA := sobolevNormQ_symbol_mul_le (q := q) (n := 1)
    (by positivity : (0 : ℝ) ≤ 1 + |t|)
    (fun k η => Nonlinear.dtSymbol t k η j) hdtdom (c α) hfin1
  -- the lower-moment half: a constant multiplier, `n = 0`
  have hcstdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((α j : ℕ) : ℂ)‖ ≤ (α j : ℝ) * mixedBracket k η ^ (0 : ℝ) := by
    intro k η
    rw [Real.rpow_zero, mul_one, Complex.norm_natCast]
  have hBraw := sobolevNormQ_symbol_mul_le (q := q) (n := 0)
    (Nat.cast_nonneg (α j) : (0 : ℝ) ≤ (α j : ℝ))
    (fun _ _ => ((α j : ℕ) : ℂ)) hcstdom (c (α - Pi.single j 1)) (by rwa [add_zero])
  rw [add_zero] at hBraw
  -- the two halves assemble to the bracket
  have hsplit : mixedCoeffUncurry (dtMoment t c α j)
      = mixedCoeffUncurry (fun k η => Nonlinear.dtSymbol t k η j * c α k η)
        + mixedCoeffUncurry
            (fun k η => ((α j : ℕ) : ℂ) * c (α - Pi.single j 1) k η) := by
    funext p
    change Nonlinear.dtSymbol t p.1 p.2 j * c α p.1 p.2
        + ((α j : ℕ) : ℂ) * c (α - Pi.single j 1) p.1 p.2
      = Nonlinear.dtSymbol t p.1 p.2 j * c α p.1 p.2
        + ((α j : ℕ) : ℂ) * c (α - Pi.single j 1) p.1 p.2
    rfl
  have hmA : AEStronglyMeasurable
      (mixedCoeffUncurry (fun k η => Nonlinear.dtSymbol t k η j * c α k η))
      (coeffMeasure d d) :=
    aestronglyMeasurable_symbol_mul (measurable_dtSymbol_uncurry t j) (c α) hmα
  have hmB : AEStronglyMeasurable
      (mixedCoeffUncurry (fun k η => ((α j : ℕ) : ℂ) * c (α - Pi.single j 1) k η))
      (coeffMeasure d d) :=
    aestronglyMeasurable_symbol_mul (measurable_const) (c (α - Pi.single j 1)) hmβ
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    refine ne_top_of_le_ne_top ?_
      (weightedCoeffSq_add_le (measurable_sobolevWeight q) hmA hmB)
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨hA.1, hBraw.1⟩)
  · rw [hsplit]
    exact le_trans (sobolevNormQ_add_le q hmA hmB hA.1 hBraw.1)
      (add_le_add hA.2 hBraw.2)

/-! ## The `∇_v f⁰` bracket, priced the same way -/

/-- The uncurried coordinate symbol `i·η_j` is measurable on `coeffMeasure d d`: the lattice factor
is countable and discrete, so `measurable_from_prod_countable_right` reduces this to continuity in
`η` at a frozen `k`. -/
theorem measurable_gradVSymbol_uncurry (j : Fin d) :
    Measurable fun p : CoeffIndex d d => Complex.I * ((p.2 j : ℝ) : ℂ) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      Complex.I * ((η j : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  exact hcont.measurable

/-- **A single Euclidean coordinate is bounded by the norm.** The step
`norm_dtSymbol_le` performs inline; named here because `sobolevNormQ_gradVCoeff_le` needs it at the
unsheared coordinate `η_j`. -/
theorem abs_coord_le_norm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ∑ m : Fin d, ‖x m‖ ^ 2 :=
    Finset.single_le_sum (f := fun m : Fin d => ‖x m‖ ^ 2) (fun m _ => sq_nonneg _)
      (Finset.mem_univ i)
  calc |x i| = Real.sqrt (‖x i‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg (x i)), Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ m : Fin d, ‖x m‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖x‖ := (EuclideanSpace.norm_eq x).symm

/-- **The equilibrium bracket `(∇_v f⁰)_α` costs one Sobolev order, and nothing else.**

    ‖(∇_v f⁰)_α^j‖_{H^{q}} ≤ ‖f̂⁰_α‖_{H^{q+1}} + α_j·‖f̂⁰_{α−e_j}‖_{H^{q}} ,

with finiteness of the left-hand side. Exactly `sobolevNormQ_dtMoment_le`'s shape and proof at the
coordinate symbol `iη_j` in place of the streaming symbol `i(η−t·k)_j`: `|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩`, so
the multiplier constant is `1` and there is **no** `t`-factor — `gradVCoeff` is the *unsheared*
bracket, `eq:P07-leibniz` at the linear factor `η_j`.

**Why this exists**: it lets the uniqueness class carry size and finiteness data about the datum
`f̂⁰` itself rather than about `∇_v f̂⁰`, which is what `GATE-H4(β)`'s invariant asks for (no field
of the class may mention `gradVCoeff`).

`α - Pi.single j 1` is truncated `ℕ` subtraction; at `α_j = 0` the second summand dies by its own
coefficient.

Regime: every real `q`, every `d`, no `t`.

Faithfulness: exact — the honest two-term price of `eq:P07-leibniz`'s bracket. -/
theorem sobolevNormQ_gradVCoeff_le (q : ℝ) (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (α : Fin d → ℕ) (j : Fin d)
    (hmα : AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure d d))
    (hmβ : AEStronglyMeasurable (mixedCoeffUncurry (f0 (α - Pi.single j 1)))
      (coeffMeasure d d))
    (hfin1 : weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hfin0 : weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (f0 (α - Pi.single j 1))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (gradVCoeff f0 α j)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (gradVCoeff f0 α j))
          ≤ sobolevNormQ (q + 1) (mixedCoeffUncurry (f0 α))
            + (α j : ℝ) * sobolevNormQ q
                (mixedCoeffUncurry (f0 (α - Pi.single j 1))) := by
  classical
  -- the coordinate symbol is dominated by `1·⟨k,η⟩¹`
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖Complex.I * ((η j : ℝ) : ℂ)‖ ≤ 1 * mixedBracket k η ^ (1 : ℝ) := by
    intro k η
    rw [Real.rpow_one, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact le_trans (abs_coord_le_norm η j) (norm_le_mixedBracket k η)
  have hA := sobolevNormQ_symbol_mul_le (q := q) (n := 1) (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ η => Complex.I * ((η j : ℝ) : ℂ)) hdom (f0 α) hfin1
  rw [one_mul] at hA
  -- the lower-moment half: a constant multiplier, `n = 0`
  have hcstdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((α j : ℕ) : ℂ)‖ ≤ (α j : ℝ) * mixedBracket k η ^ (0 : ℝ) := by
    intro k η
    rw [Real.rpow_zero, mul_one, Complex.norm_natCast]
  have hBraw := sobolevNormQ_symbol_mul_le (q := q) (n := 0)
    (Nat.cast_nonneg (α j) : (0 : ℝ) ≤ (α j : ℝ))
    (fun _ _ => ((α j : ℕ) : ℂ)) hcstdom (f0 (α - Pi.single j 1)) (by rwa [add_zero])
  rw [add_zero] at hBraw
  -- the two halves assemble to the bracket
  have hsplit : mixedCoeffUncurry (gradVCoeff f0 α j)
      = mixedCoeffUncurry (fun k η => Complex.I * ((η j : ℝ) : ℂ) * f0 α k η)
        + mixedCoeffUncurry
            (fun k η => ((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η) := by
    funext p
    rfl
  have hmA : AEStronglyMeasurable
      (mixedCoeffUncurry (fun k η => Complex.I * ((η j : ℝ) : ℂ) * f0 α k η))
      (coeffMeasure d d) :=
    aestronglyMeasurable_symbol_mul (measurable_gradVSymbol_uncurry j) (f0 α) hmα
  have hmB : AEStronglyMeasurable
      (mixedCoeffUncurry (fun k η => ((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η))
      (coeffMeasure d d) :=
    aestronglyMeasurable_symbol_mul measurable_const (f0 (α - Pi.single j 1)) hmβ
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    refine ne_top_of_le_ne_top ?_
      (weightedCoeffSq_add_le (measurable_sobolevWeight q) hmA hmB)
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨hA.1, hBraw.1⟩)
  · rw [hsplit]
    exact le_trans (sobolevNormQ_add_le q hmA hmB hA.1 hBraw.1)
      (add_le_add hA.2 hBraw.2)

/-! ## Item 42 — the moment bracket splits under the shear -/

/-- **Item 42 — the shear of a moment bracket splits into a top-order term and a lower moment.**

    Φ·(𝒟ₜc)_α = Φ·(𝒟ₜ c_α) + Φ·(α_j c_{α−e_j})_j ,

at a fixed frequency `(k, η)`.

**This is the declaration that makes the exact cancellation reach every multi-index.** The first
summand is precisely `re_inner_sobolev_shear_eq_re_inner_comm`'s shape
(`fun j k η => dtSymbol t k η j * g k η` at `g := c α`), so `eq:P15a-exact-cancel` applies to it
verbatim; the second is a **lower**-moment shear with no derivative on the data, hence bounded by
the product estimate with nothing lost. The source's `rem:P15a-vbeta-Jeps` describes exactly this
split ("one lower moment, no extra derivative") and defers it; here it is carried out.

The two summability hypotheses are needed for **truth**, not merely for the proof: `shearDot` is a
`tsum`, and a non-summable family makes both sides Mathlib's junk value `0` independently, so the
identity would be an accident rather than a theorem.

Faithfulness: exact. -/
theorem shearDot_dtMoment_split (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d))
    (h1 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * (Nonlinear.dtSymbol t (k - l) (η - t • latticeToEuclidean l) j
        * c α (k - l) (η - t • latticeToEuclidean l)))
    (h2 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * (((α j : ℕ) : ℂ)
        * c (α - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l))) :
    shearDot t E (dtMoment t c α) k η
      = shearDot t E (dtMul t (c α)) k η
        + shearDot t E
            (fun j k' η' => ((α j : ℕ) : ℂ) * c (α - Pi.single j 1) k' η') k η := by
  classical
  rw [shearDot_apply, shearDot_apply, shearDot_apply]
  have hb1 : ∀ l : LatticeVec d,
      (∑ j : Fin d, E l j * dtMul t (c α) j (k - l) (η - t • latticeToEuclidean l))
        = ∑ j : Fin d, E l j
            * (Nonlinear.dtSymbol t (k - l) (η - t • latticeToEuclidean l) j
              * c α (k - l) (η - t • latticeToEuclidean l)) := by
    intro l
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dtMul_apply]
  rw [tsum_congr hb1, ← h1.tsum_add h2]
  refine tsum_congr fun l => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dtMoment_apply]
  ring

end

end Limit

end LandauDamping
