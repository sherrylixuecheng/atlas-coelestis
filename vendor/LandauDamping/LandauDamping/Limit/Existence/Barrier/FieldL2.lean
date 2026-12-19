import LandauDamping.Limit.Existence.Barrier.L2Class

/-!
# P20 barrier, item 2 — `lem:P00-field-bound` with the field spent in the low norm

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 2, label `lem:P00-field-bound`
(`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`).

## The one structural difference from the landed estimate

`Limit.norm_fieldCoeff_le_of_envBound` (`Limit/Existence/Envelope.lean:367`) bounds the regularized
field coefficient by `C_W·S`, where `S` is the datum's **envelope** — the high norm. This module
proves the same bound with the datum's **`L²` norm** in place of its envelope:

    ‖𝓕_ε[c](t,ℓ)_j‖  ≤  C_fld(d,ε,C_W)·‖c‖_{L²} ,      C_fld = C_W·(8πε²)^{-d/4} ,

uniformly in the mode `ℓ`, the component `j` and — crucially — the time `t`, over all of `ℝ`.

**That one substitution is the entire content of the source's two-norm argument** (`:416`: *"the
linear forcing is bounded by the `L²` size of the field, not its `X_*` size"*). It is what turns
the landed closure table's constant, quadratic in the envelope, into an affine one
(`Limit.rhsEnvConstLin`), and hence what makes the eventual Grönwall close instead of blowing up in
finite time.

## What is cited rather than rebuilt

The blueprint's §7.1 lists `FieldTrace.densityTrace_bound` as already-landed and instructs that it
be cited. **It was read before this module was written, and it supplies the claimed bound with one
restriction that matters here:** its `t` is quantified as `t ∈ Set.Icc (0 : ℝ) T` with `T` a
parameter of the theorem, so it delivers a **forward-in-time**, `T`-indexed family of constants,
while the barrier of this packet is stated on the two-sided `Set.Icc (-σ) σ` and item 2's
signature quantifies `∀ t : ℝ`.

The fix costs nothing and stays inside the blueprint's own cite-don't-rebuild list: the engine of
`densityTrace_bound` is `FieldTrace.norm_Jeps_le` (`HeatConv.lean:176`), Cauchy–Schwarz in the
convolution variable against `‖Θ_ε‖_{L²} = (8πε²)^{-d/4}`, which is **uniform in the velocity
frequency `η` and therefore free of `t` altogether** — `densityTrace ε c t k` is by definition the
fibre `Ĵ_ε c_k` evaluated at the single point `η = t·k`. So this module calls `norm_Jeps_le`
directly. Nothing is re-derived: the two decorative factors `(1+|ℓ|)^{-q}` and `e^{-cε²|ℓ|²}` that
`densityTrace_bound` carries are simply not needed, because the potential's own decay is spent on
the `|ℓ|` prefactor by the landed `Limit.latticeNorm_mul_norm_W_le` and no lattice sum is taken
here.

## Interval and regime

Every `d`, every `0 < ε`, **every real `t`** (two-sided), every `W` with `C_W > 0` and `γ ≥ 1`,
every fibre-measurable `c` in `L²`. The constant is `t`-free and `ℓ`-free.

## Source

`lem:P00-field-bound` of `IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The constant -/

/-- **The low-norm field constant** `C_fld(d,ε,C_W) = C_W·(8πε²)^{-d/4}`.

The two factors are the two mechanisms: `C_W` is the potential's decay, spent once on the field's
own `|ℓ|` prefactor (`Limit.latticeNorm_mul_norm_W_le`), and `(8πε²)^{-d/4} = ‖Θ_ε‖_{L²}` is the
Cauchy–Schwarz constant of the heat regularization (`FieldTrace.norm_Jeps_le`). It is `t`-free,
`ℓ`-free and **blows up as `ε → 0`**, exactly like every other constant of this fixed-`ε` layer.

`gamma` is carried in the signature — the blueprint prints it — but does not occur in the value:
the potential's decay exponent is entirely consumed by `latticeNorm_mul_norm_W_le`, which returns
the `γ`-free bound `|ℓ|·‖Ŵ(ℓ)‖ ≤ C_W`.

**Named `regFieldL2Const`, not the blueprint's `fieldL2Const`.** That name is already taken, in the
same namespace, by P15a's `Limit.fieldL2Const` (`Limit/CauchyRepair/FieldXlow.lean:173`) — the
`ℓ²`-in-`k` constant `C_W·2^{γ/2}·C_sup·√#{α}` of `eq:P15a-aniso-Hq0`, a different constant of a
different estimate. The collision was found by the elaborator, not by reading. -/
def regFieldL2Const (d : ℕ) {ε : ℝ} (_hε : 0 < ε) (C_W _gamma : ℝ) : ℝ :=
  C_W * (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4)

theorem regFieldL2Const_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) {C_W : ℝ} (hCW : 0 < C_W) (gamma : ℝ) :
    0 < regFieldL2Const d hε C_W gamma := by
  have hbase : (0 : ℝ) < (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [regFieldL2Const]
  positivity

theorem regFieldL2Const_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {C_W : ℝ} (hCW : 0 ≤ C_W) (gamma : ℝ) :
    0 ≤ regFieldL2Const d hε C_W gamma := by
  have hbase : (0 : ℝ) < (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [regFieldL2Const]
  positivity

/-! ## The density trace in the low norm -/

/-- **The regularized density trace is bounded by the `L²` norm of the datum, uniformly in time.**

    ‖ρ̂_ε[c](t,ℓ)‖  ≤  (8πε²)^{-d/4}·‖c‖_{L²}   for every `t ∈ ℝ` and every mode `ℓ`.

`densityTrace ε c t k = Ĵ_ε c_k(t·k)` by definition, and `FieldTrace.norm_Jeps_le` is uniform in
the velocity frequency, so the bound is `t`-free — which is why it holds on the whole line and not
only on `[0,T]`. The two remaining factors of `FieldTrace.norm_Jeps_le` are discarded upwards:
`Π_ε(ℓ) ≤ 1`, and the fibre `L²` norm never exceeds the total (`FieldTrace.fiber_L2_le`, the same
step `FieldTrace.densityTrace_bound` takes at its line 216). -/
theorem norm_densityTrace_le_of_mixedL2 {ε : ℝ} (hε : 0 < ε) {c : MixedCoeffField d d}
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hc : MixedCoeffL2 c) (t : ℝ) (k : LatticeVec d) :
    ‖densityTrace ε c t k‖
      ≤ (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c := by
  have hbase : (0 : ℝ) < (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by positivity) _
  -- the fibre `L²` norm never exceeds the total (`M006`)
  have hAle : (eLpNorm (c k) 2 volume).toReal ≤ mixedL2Norm c := by
    have hA_eq : (eLpNorm (c k) 2 volume).toReal
        = Real.sqrt ((∫⁻ η, mixedCoeffSquareIntegrand c k η).toReal) := by
      rw [eLpNorm_fiber_eq c k (hmeas k), ← ENNReal.toReal_rpow]
      exact (Real.sqrt_eq_rpow _).symm
    rw [hA_eq]
    exact fiber_L2_le c hc k
  have hA0 : (0 : ℝ) ≤ (eLpNorm (c k) 2 volume).toReal := ENNReal.toReal_nonneg
  have hPi : Pieps ε k ≤ 1 := Pieps_le_one ε k
  have hPi0 : (0 : ℝ) ≤ Pieps ε k := Pieps_nonneg ε k
  rw [densityTrace_def]
  refine le_trans (norm_Jeps_le hε c hmeas hc k (t • latticeToEuclidean k)) ?_
  calc Pieps ε k * (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * (eLpNorm (c k) 2 volume).toReal
      ≤ 1 * (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hPi hbase.le) hAle hA0 ?_
        positivity
    _ = (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c := by rw [one_mul]

/-! ## The field coefficient in the low norm -/

/-- **Blueprint item 2 / `lem:P00-field-bound`: the regularized field coefficient is bounded by the
`L²` norm of the datum**, uniformly in the mode, the component and the time:

    ‖𝓕_ε[c](t,ℓ)_j‖  ≤  C_fld(d,ε,C_W)·‖c‖_{L²} .

The proof is `Limit.norm_fieldCoeff_le_of_envBound`'s, with the envelope's fibre bound `S` replaced
by `norm_densityTrace_le_of_mixedL2`'s `(8πε²)^{-d/4}·‖c‖_{L²}`: the `ℓ = 0` case is
`FieldTrace.fieldCoeff_zero`, and off it the potential's decay is spent on the `|ℓ|` prefactor by
`Limit.latticeNorm_mul_norm_W_le`.

Faithfulness: exact. -/
theorem norm_fieldCoeff_le_of_mixedL2 {ε C_W gamma : ℝ} (hε : 0 < ε) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d}
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hc : MixedCoeffL2 c) (t : ℝ) (l : LatticeVec d) (j : Fin d) :
    ‖fieldCoeff ε W c t l j‖ ≤ regFieldL2Const d hε C_W gamma * mixedL2Norm c := by
  have hbase : (0 : ℝ) < (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hN0 : (0 : ℝ) ≤ mixedL2Norm c := mixedL2Norm_nonneg c
  have hA0 : (0 : ℝ) ≤ (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c :=
    mul_nonneg hbase.le hN0
  have hconst : regFieldL2Const d hε C_W gamma * mixedL2Norm c
      = C_W * ((8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c) := by
    rw [regFieldL2Const]; ring
  rw [hconst]
  by_cases hl : l = 0
  · subst hl
    rw [fieldCoeff_zero]
    simpa using mul_nonneg hCW.le hA0
  · have hJ : ‖densityTrace ε c t l‖
        ≤ (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c :=
      norm_densityTrace_le_of_mixedL2 hε hmeas hc t l
    have hcoord : ‖((l j : ℤ) : ℂ)‖ ≤ latticeNorm l := by
      have h1 : ‖((l j : ℤ) : ℂ)‖ = |((l j : ℤ) : ℝ)| := by
        rw [show (((l j : ℤ) : ℂ)) = (((l j : ℤ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      exact abs_lattice_coord_le l j
    have hWl : latticeNorm l * ‖W l‖ ≤ C_W :=
      latticeNorm_mul_norm_W_le hCW hgam W hW hl
    rw [fieldCoeff_apply]
    have hnorm : ‖-Complex.I * ((l j : ℤ) : ℂ) * W l * densityTrace ε c t l‖
        = ‖((l j : ℤ) : ℂ)‖ * ‖W l‖ * ‖densityTrace ε c t l‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [hnorm]
    calc ‖((l j : ℤ) : ℂ)‖ * ‖W l‖ * ‖densityTrace ε c t l‖
        ≤ latticeNorm l * ‖W l‖
            * ((8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)) hJ
            (norm_nonneg _) ?_
          exact mul_nonneg (latticeNorm_nonneg l) (norm_nonneg _)
      _ ≤ C_W * ((8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm c) :=
          mul_le_mul_of_nonneg_right hWl hA0

end

end Limit

end LandauDamping
