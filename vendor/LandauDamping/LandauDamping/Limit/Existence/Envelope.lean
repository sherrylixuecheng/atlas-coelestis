import LandauDamping.Limit.Existence.FiniteMode

/-!
# P20 Layer D, part 1 — the pointwise envelope

`_formalization/p20_regularized_existence.blueprint.md` §0.5, first bullet: the endgame's sketch of
the hand-rolled Picard iteration says "the limit is a genuine function so `heqn`'s pointwise form is
reached directly", and that is true **only if the iteration converges pointwise in `(k, η)`**, which
an `xlowNorm` contraction does not give. `RegProfileSolution.heqn` is a pointwise `HasDerivAt`
in `(k, η)` and `RegProfileSolution.hvel` is about `η`-derivatives, so the iterate class
must carry a *pointwise weighted envelope* alongside any `L²`-type bound. This module is that
envelope and its calculus.

## The predicate

`Limit.EnvBound q0 S c` is blueprint item 19's `henv` field at one time and one multi-index:

    ⟨k, η⟩^{q0} · ‖c(k, η)‖ ≤ S    for every mode `k` and every velocity frequency `η`.

It is a `Prop` rather than a norm on purpose: the supremum need not be attained or even finite for a
general coefficient field, and `⨆` would take Mathlib's junk value. The Picard telescope is run
against explicit real bounds instead — `DEC-GB-xlow-space`'s branch **(B1)**, hand-rolled,
with no bundled space instance.

## What the envelope costs, and what it buys

The two mechanisms are the two the blueprint's §0.1/§0.3 identify, and **both are unavailable at
`ε = 0`**:

* `Π_ε`'s finite mode support (`Limit/Existence/FiniteMode.lean`) makes the field's mode sum
  a **finite** sum, so no lattice decay is needed anywhere in this module;
* the Gaussian symbol `σ_ε(k,η) = e^{−ε²⟨k,η⟩²}` beats one power of the bracket
  (`Limit.bracket_mul_sepsSymbol_le`, with the explicit constant `ε⁻¹`), which is what repays the
  order that `𝒟ₜ` spends. This is the pointwise counterpart of `Limit.sepsGainConst` at `N = 1`.

Consequently the envelope of the regularized field needs **no** measurability, no `L²` datum, no
`S3RegX` bundle and no `Jeps`-side regularity: `Limit.norm_fieldCoeff_le_of_envBound` consumes the
envelope alone. That is the point of the module.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `0 ≤ t`, every kernel symbol `W` obeying
`ass:P00-potential` with `C_W > 0` and `γ ≥ 1`. Nothing here mentions `LDParameters`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`); the envelope itself is a class construct, not a source statement, and carries no
label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The predicate and its algebra -/

/-- **Blueprint item 19's `henv` field**, at one time and one multi-index:

    ⟨k, η⟩^{q0} · ‖c(k, η)‖ ≤ S .

A `Prop`, not a norm — see the module docstring.

Faithfulness: exact (a definition; no source label). -/
def EnvBound (q0 S : ℝ) (c : MixedCoeffField d d) : Prop :=
  ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    mixedBracket k η ^ q0 * ‖c k η‖ ≤ S

namespace EnvBound

variable {q0 S S' : ℝ} {c c' : MixedCoeffField d d}

/-- An envelope bound is nonnegative: its left-hand side is a product of nonnegatives. -/
theorem nonneg (h : EnvBound q0 S c) : 0 ≤ S := by
  refine le_trans ?_ (h 0 0)
  exact mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _)

/-- The bracket weight is at least `1` at nonnegative order, so an envelope bounds the field
itself. -/
theorem norm_le (hq0 : 0 ≤ q0) (h : EnvBound q0 S c) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : ‖c k η‖ ≤ S := by
  refine le_trans ?_ (h k η)
  have hw : (1 : ℝ) ≤ mixedBracket k η ^ q0 := one_le_mixedBracket_rpow hq0 k η
  nlinarith [norm_nonneg (c k η)]

theorem mono (h : EnvBound q0 S c) (hSS : S ≤ S') : EnvBound q0 S' c :=
  fun k η => le_trans (h k η) hSS

theorem zero (q0 : ℝ) : EnvBound q0 0 (fun _ _ => (0 : ℂ) : MixedCoeffField d d) := by
  intro k η
  simp

/-- The envelope of a difference, with the sharp constant `1` on each summand. -/
theorem sub (h : EnvBound q0 S c) (h' : EnvBound q0 S' c') :
    EnvBound q0 (S + S') (c - c') := by
  intro k η
  have hsub : (c - c') k η = c k η - c' k η := rfl
  have hw : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  calc mixedBracket k η ^ q0 * ‖(c - c') k η‖
      = mixedBracket k η ^ q0 * ‖c k η - c' k η‖ := by rw [hsub]
    _ ≤ mixedBracket k η ^ q0 * (‖c k η‖ + ‖c' k η‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    _ = mixedBracket k η ^ q0 * ‖c k η‖ + mixedBracket k η ^ q0 * ‖c' k η‖ := by ring
    _ ≤ S + S' := add_le_add (h k η) (h' k η)

/-- The envelope of a sum, with the sharp constant `1` on each summand. -/
theorem add (h : EnvBound q0 S c) (h' : EnvBound q0 S' c') :
    EnvBound q0 (S + S') (fun k η => c k η + c' k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  calc mixedBracket k η ^ q0 * ‖c k η + c' k η‖
      ≤ mixedBracket k η ^ q0 * (‖c k η‖ + ‖c' k η‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ = mixedBracket k η ^ q0 * ‖c k η‖ + mixedBracket k η ^ q0 * ‖c' k η‖ := by ring
    _ ≤ S + S' := add_le_add (h k η) (h' k η)

/-- The envelope of a pointwise difference, in the `fun k η => … - …` spelling that the bilinear
telescopes produce. -/
theorem sub' (h : EnvBound q0 S c) (h' : EnvBound q0 S' c') :
    EnvBound q0 (S + S') (fun k η => c k η - c' k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  calc mixedBracket k η ^ q0 * ‖c k η - c' k η‖
      ≤ mixedBracket k η ^ q0 * (‖c k η‖ + ‖c' k η‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    _ = mixedBracket k η ^ q0 * ‖c k η‖ + mixedBracket k η ^ q0 * ‖c' k η‖ := by ring
    _ ≤ S + S' := add_le_add (h k η) (h' k η)

/-- A scalar multiple. -/
theorem const_mul (h : EnvBound q0 S c) (a : ℂ) :
    EnvBound q0 (‖a‖ * S) (fun k η => a * c k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  calc mixedBracket k η ^ q0 * ‖a * c k η‖
      = ‖a‖ * (mixedBracket k η ^ q0 * ‖c k η‖) := by rw [norm_mul]; ring
    _ ≤ ‖a‖ * S := mul_le_mul_of_nonneg_left (h k η) (norm_nonneg a)

/-- Descending the order: a bound at `q0` gives one at any smaller nonnegative order. -/
theorem mono_order {q1 : ℝ} (hle : q1 ≤ q0) (h : EnvBound q0 S c) :
    EnvBound q1 S c := by
  intro k η
  refine le_trans ?_ (h k η)
  have hmono : mixedBracket k η ^ q1 ≤ mixedBracket k η ^ q0 :=
    mixedBracket_rpow_le_rpow hle k η
  exact mul_le_mul_of_nonneg_right hmono (norm_nonneg _)

end EnvBound

/-! ## The Gaussian gain, pointwise

`Limit.sepsGainConst` is the sharp `L²`-side gain constant. The pointwise statement below is the
one the envelope needs, at the single order the streaming multiplier spends, and its constant is
the crude `ε⁻¹` rather than the sharp `(2eε²)^{-1/2}` — crude is fine here and the proof is three
lines instead of a `rpow` computation. -/

/-- **`x ≤ e^{x²}` for `0 ≤ x`**, hence `x·e^{−x²} ≤ 1`. The tangent bound `1 + y ≤ e^y` at
`y = x²` plus `x ≤ 1 + x²`. -/
theorem mul_exp_neg_sq_le_one (x : ℝ) : x * Real.exp (-(x ^ 2)) ≤ 1 := by
  have hexp : (1 : ℝ) + x ^ 2 ≤ Real.exp (x ^ 2) := by
    have h := Real.add_one_le_exp (x ^ 2)
    linarith
  have hlin : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hxe : x ≤ Real.exp (x ^ 2) := le_trans hlin hexp
  have hpos : (0 : ℝ) < Real.exp (x ^ 2) := Real.exp_pos _
  have hinv : Real.exp (-(x ^ 2)) = (Real.exp (x ^ 2))⁻¹ := by
    rw [Real.exp_neg]
  rw [hinv]
  rw [mul_inv_le_iff₀ hpos, one_mul]
  exact hxe

/-- **The pointwise Gaussian gain at one order:** `u · e^{−ε²u²} ≤ ε⁻¹` for `0 ≤ u`, `0 < ε`.

Substituting `x = εu` turns this into `x·e^{−x²} ≤ 1` (`mul_exp_neg_sq_le_one`). Crude by the
factor `(2e)^{-1/2}` against the sharp maximum, deliberately. -/
theorem mul_exp_neg_sq_le_inv {ε u : ℝ} (hε : 0 < ε) (_hu : 0 ≤ u) :
    u * Real.exp (-(ε ^ 2) * u ^ 2) ≤ ε⁻¹ := by
  have hkey := mul_exp_neg_sq_le_one (ε * u)
  have harg : -((ε * u) ^ 2) = -(ε ^ 2) * u ^ 2 := by ring
  rw [harg] at hkey
  rw [inv_eq_one_div, le_div_iff₀ hε]
  calc u * Real.exp (-(ε ^ 2) * u ^ 2) * ε
      = ε * u * Real.exp (-(ε ^ 2) * u ^ 2) := by ring
    _ ≤ 1 := hkey

/-- **`⟨k,η⟩ · σ_ε(k,η) ≤ ε⁻¹`.** The Gaussian symbol of `S_ε` pays for exactly one power of the
mixed bracket, with an explicit `O(1/ε)` constant. This is the pointwise mechanism that makes the
quadratic term's envelope close at the *same* order as the datum's, and it is unavailable at
`ε = 0`. -/
theorem bracket_mul_sepsSymbol_le {ε : ℝ} (hε : 0 < ε) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η * sepsSymbol ε k η ≤ ε⁻¹ := by
  rw [sepsSymbol_def]
  exact mul_exp_neg_sq_le_inv hε (mixedBracket_nonneg k η)

/-! ## `Π_ε`'s support as a `Finset`, and the mode weight

Proof irrelevance makes `regModes hε` independent of which proof of `0 < ε` is supplied, so the two
declarations below behave like plain constants. -/

/-- **The finite set of modes the regularized field lives on.** `Π_ε`'s support, as a `Finset`. -/
def regModes {ε : ℝ} (hε : 0 < ε) : Finset (LatticeVec d) :=
  (finite_support_Pieps (d := d) hε).toFinset

theorem mem_regModes_iff {ε : ℝ} (hε : 0 < ε) (l : LatticeVec d) :
    l ∈ regModes (d := d) hε ↔ Pieps ε l ≠ 0 :=
  Set.Finite.mem_toFinset _

/-- Off `regModes` the regularized field vanishes — item 1 of Layer A, in `Finset` form. -/
theorem fieldCoeff_eq_zero_of_not_mem_regModes {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (c : MixedCoeffField d d) (t : ℝ) {l : LatticeVec d} (hl : l ∉ regModes (d := d) hε)
    (j : Fin d) : fieldCoeff ε W c t l j = 0 := by
  have hz : Pieps ε l = 0 := by
    by_contra hne
    exact hl ((mem_regModes_iff hε l).mpr hne)
  exact fieldCoeff_eq_zero_of_Pieps ε W c t l hz j

/-- **The mode weight of the regularized field at horizon `t`:**

    Λ_ε(q0, t) = Σ_{ℓ ∈ supp Π_ε} ⟨ℓ, t·ℓ⟩^{q0} .

A finite sum, never evaluated. It is the constant the Peetre split leaves behind when the shear's
outer weight `⟨k,η⟩^{q0}` is distributed over the field leg and the datum leg — and it is finite
**only** because of `Π_ε`. -/
def regModeWeight {ε : ℝ} (hε : 0 < ε) (q0 t : ℝ) : ℝ :=
  ∑ l ∈ regModes (d := d) hε, mixedBracket l (t • latticeToEuclidean l) ^ q0

theorem regModeWeight_nonneg {ε : ℝ} (hε : 0 < ε) (q0 t : ℝ) :
    0 ≤ regModeWeight (d := d) hε q0 t :=
  Finset.sum_nonneg fun _l _ => Real.rpow_nonneg (mixedBracket_nonneg _ _) _

/-- The mode weight is nondecreasing in the horizon, at nonnegative order: the sum is finite and
each summand is `⟨ℓ, t·ℓ⟩^{q0}` with `‖t·ℓ‖ = |t|·‖ℓ‖` increasing in `|t|`. Stated at `|t| ≤ T` so
that one constant serves on the **two-sided** interval `[−T, T]` — which is what
`RegProfileSolution.heqn` needs, since it asks for a two-sided derivative at `t = 0`. -/
theorem regModeWeight_le_of_abs_le {ε : ℝ} (hε : 0 < ε) {q0 t T : ℝ} (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) :
    regModeWeight (d := d) hε q0 t ≤ regModeWeight (d := d) hε q0 T := by
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  refine Finset.sum_le_sum fun l _ => ?_
  have hmono : mixedBracket l (t • latticeToEuclidean l)
      ≤ mixedBracket l (T • latticeToEuclidean l) := by
    have hsq : mixedBracket l (t • latticeToEuclidean l) ^ 2
        ≤ mixedBracket l (T • latticeToEuclidean l) ^ 2 := by
      rw [mixedBracket_sq, mixedBracket_sq, norm_smul, norm_smul]
      have hnn : (0 : ℝ) ≤ ‖latticeToEuclidean l‖ := norm_nonneg _
      have habs : ‖t‖ ≤ ‖T‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0]
        exact htT
      nlinarith [mul_le_mul_of_nonneg_right habs hnn, mul_nonneg (norm_nonneg t) hnn]
    have h1 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
      mixedBracket_nonneg _ _
    have h2 : (0 : ℝ) ≤ mixedBracket l (T • latticeToEuclidean l) :=
      mixedBracket_nonneg _ _
    nlinarith [hsq, h1, h2]
  exact Real.rpow_le_rpow (mixedBracket_nonneg _ _) hmono hq0

/-! ## Two lattice facts the potential bound needs -/

/-- A single coordinate of a lattice vector is dominated by its norm. `PiLp.norm_apply_le` on the
`EuclideanSpace` realization; `latticeNorm` *is* that norm by definition. -/
theorem abs_lattice_coord_le (l : LatticeVec d) (j : Fin d) :
    |((l j : ℤ) : ℝ)| ≤ latticeNorm l := by
  have hcoord : latticeToEuclidean l j = ((l j : ℤ) : ℝ) := latticeToEuclidean_apply l j
  have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) (latticeToEuclidean l) j
  rw [hcoord, Real.norm_eq_abs] at h
  exact h

/-- `1 ≤ |ℓ|` off the zero mode. -/
theorem one_le_latticeNorm {l : LatticeVec d} (hl : l ≠ 0) : 1 ≤ latticeNorm l := by
  have hsq := one_le_latticeNorm_sq hl
  nlinarith [latticeNorm_nonneg l]

/-- **`ass:P00-potential` spends its whole decay on the field's `|ℓ|` prefactor.**

`fieldCoeff` carries `−i·ℓ_j·Ŵ(ℓ)`, and `‖Ŵ(ℓ)‖ ≤ C_W|ℓ|^{−(1+γ)}` with `γ ≥ 1`, so
`|ℓ|·‖Ŵ(ℓ)‖ ≤ C_W|ℓ|^{−γ} ≤ C_W`. **The bound is `ε`-free and `t`-free**, and it is the only place
the potential's decay is used in the envelope calculus. -/
theorem latticeNorm_mul_norm_W_le {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {l : LatticeVec d} (hl : l ≠ 0) : latticeNorm l * ‖W l‖ ≤ C_W := by
  have hL1 : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
  have hLpos : (0 : ℝ) < latticeNorm l := lt_of_lt_of_le zero_lt_one hL1
  have hstep : latticeNorm l * (C_W * latticeNorm l ^ (-(1 + gamma)))
      = C_W * latticeNorm l ^ (-gamma) := by
    have hexp : (-gamma : ℝ) = 1 + (-(1 + gamma)) := by ring
    rw [hexp, Real.rpow_add hLpos, Real.rpow_one]
    ring
  have hdecay : latticeNorm l ^ (-gamma) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  calc latticeNorm l * ‖W l‖
      ≤ latticeNorm l * (C_W * latticeNorm l ^ (-(1 + gamma))) :=
        mul_le_mul_of_nonneg_left (hW l hl) hLpos.le
    _ = C_W * latticeNorm l ^ (-gamma) := hstep
    _ ≤ C_W * 1 := mul_le_mul_of_nonneg_left hdecay hCW.le
    _ = C_W := mul_one C_W

/-! ## The heat kernel has unit mass after the shift -/

/-- `∫ Θ_ε(η − ξ) dξ = 1`: `FieldTrace.integral_thetaepsHeat` after
`MeasureTheory.integral_sub_left_eq_self`, legitimate because `volume` on `EuclideanSpace` is both
translation- and negation-invariant. -/
theorem integral_thetaepsHeat_shift {ε : ℝ} (hε : 0 < ε) (η : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), thetaepsHeat ε (η - ξ) = 1 := by
  rw [integral_sub_left_eq_self (thetaepsHeat ε : EuclideanSpace ℝ (Fin d) → ℝ) volume η]
  exact integral_thetaepsHeat hε

/-! ## The two envelope estimates for the regularized field -/

/-- **The regularized coefficient `Ĵ_ε` is bounded by the envelope, with constant `1`.**

`Jeps ε c k η = Π_ε(k)·∫ Θ_ε(η−ξ)·c(k,ξ) dξ`, with `Π_ε ≤ 1` and `Θ_ε` a **unit-mass**
nonnegative kernel, so the whole thing is bounded by `sup_ξ ‖c(k,ξ)‖ ≤ S`.

**No measurability, no `L²` hypothesis, no `MixedCoeffL2`**: `norm_integral_le_integral_norm` is
unconditional and `MeasureTheory.integral_mono_of_nonneg` needs integrability only on the
dominating side. That is what makes the envelope route to the field bound cheap. -/
theorem norm_Jeps_le_of_envBound {ε q0 S : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : ‖Jeps ε c k η‖ ≤ S := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hPi : ‖((Pieps ε k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pieps_nonneg ε k)]
    exact Pieps_le_one ε k
  have hdom : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ) * S) volume :=
    (((integrable_thetaepsHeat (n := d) hε).comp_sub_left η)).mul_const S
  have hle : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖(thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖ ≤ thetaepsHeat ε (η - ξ) * S := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (thetaepsHeat_nonneg hε _)]
    exact mul_le_mul_of_nonneg_left (h.norm_le hq0 k ξ) (thetaepsHeat_nonneg hε _)
  have hint : ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖ ≤ S := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ξ => norm_nonneg _) hdom
      (Filter.Eventually.of_forall hle)) ?_
    rw [integral_mul_const, integral_thetaepsHeat_shift hε, one_mul]
  rw [Jeps_apply, norm_mul]
  calc ‖((Pieps ε k : ℝ) : ℂ)‖
        * ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * c k ξ‖
      ≤ 1 * S := mul_le_mul hPi hint (norm_nonneg _) zero_le_one
    _ = S := one_mul S

/-- **The regularized field coefficient is bounded by the envelope**, uniformly in the mode, the
component and the time:

    ‖𝓕_ε[c](t,ℓ)_j‖ ≤ C_W · S .

`ε`-free and `t`-free. The `ℓ = 0` case is `FieldTrace.fieldCoeff_zero`; off it,
`latticeNorm_mul_norm_W_le` spends the potential's decay on the `|ℓ|` prefactor and
`norm_Jeps_le_of_envBound` handles the density trace.

This is the estimate that replaces the whole `Jeps`-regularity route to the field factor. -/
theorem norm_fieldCoeff_le_of_envBound {ε q0 S C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) (t : ℝ) (l : LatticeVec d) (j : Fin d) :
    ‖fieldCoeff ε W c t l j‖ ≤ C_W * S := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  by_cases hl : l = 0
  · subst hl
    rw [fieldCoeff_zero]
    simpa using mul_nonneg hCW.le hS0
  · have hJ : ‖densityTrace ε c t l‖ ≤ S := by
      rw [densityTrace_def]
      exact norm_Jeps_le_of_envBound hε hq0 h l _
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
        ≤ latticeNorm l * ‖W l‖ * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)) hJ
            (norm_nonneg _) ?_
          exact mul_nonneg (latticeNorm_nonneg l) (norm_nonneg _)
      _ ≤ C_W * S := mul_le_mul_of_nonneg_right hWl hS0

end

end Limit

end LandauDamping
