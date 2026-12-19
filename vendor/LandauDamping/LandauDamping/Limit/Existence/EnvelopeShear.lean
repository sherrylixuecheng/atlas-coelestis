import LandauDamping.Limit.Existence.Envelope

/-!
# P20 Layer D, part 2 — the envelope of `eq:reg-profile`'s vector field

The ball half of blueprint item 22's `henv` obligation: the right-hand side of `eq:reg-profile`
maps a pointwise weighted envelope to a pointwise weighted envelope, at the **same** order, with an
explicit constant.

Three mechanisms, and the first two are exactly the ones the blueprint's §0.1/§0.3 identify as
unavailable at `ε = 0`:

1. **`Π_ε`'s finite mode support** turns the shear's lattice sum into a `Finset` sum, so the Peetre
   split `⟨k,η⟩ ≤ √2·⟨ℓ,t·ℓ⟩·⟨k−ℓ,η−t·ℓ⟩` leaves behind a *finite* mode weight
   (`Limit.regModeWeight`) instead of requiring lattice decay.
2. **The Gaussian symbol pays for `𝒟ₜ`.** The streaming multiplier costs one power of the bracket
   (the landed `Limit.norm_dtSymbol_le`), and `Limit.bracket_mul_sepsSymbol_le` returns it at the
   price `ε⁻¹`.
   This is what makes `Limit.envBound_regQuad` close at the same order it consumes — the pointwise
   counterpart of the `N = 1` Gaussian gain that `Limit.xlowNorm_regQuadMoment_le` uses on the `L²`
   side.
3. **The potential's decay is spent once**, on the field's own `|ℓ|` prefactor
   (`Limit.latticeNorm_mul_norm_W_le`), and never again.

The resulting constants are `ε`-dependent and `t`-monotone, which is all a fixed-`ε` local existence
argument needs. Nothing in this module is measurable-set-theoretic: the estimates consume the
envelope and nothing else.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `0 ≤ t`, every `W` with `C_W > 0`, `γ ≥ 1`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`
(`:257–279`) — as a closure statement in the pointwise envelope, the analogue of
`Limit/ClosureTable.lean`'s statement in `X_low`. No item carries a source label of its own.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The shear as a `Finset` sum, for a general finitely supported field -/

/-- A shear product against a field supported in a `Finset` of modes is a `Finset` sum. The
`fieldCoeff` instance is `Limit.shearDot_reg_eq_finsetSum`; this is the shape the estimate below
runs on. -/
theorem shearDot_eq_finsetSum_of_support (t : ℝ) (s : Finset (LatticeVec d))
    (E : LatticeVec d → Fin d → ℂ) (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t E u k η
      = ∑ l ∈ s, ∑ j : Fin d, E l j * u j (k - l) (η - t • latticeToEuclidean l) := by
  classical
  rw [shearDot_apply]
  refine tsum_eq_sum ?_
  intro l hl
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hEsupp l hl j, zero_mul]

/-! ## The Peetre split at one summand -/

/-- **The Peetre split of the shear's outer weight**, at one mode and one component:

    ⟨k,η⟩^{q0}·‖E(ℓ)_j·u_j(k−ℓ, η−t·ℓ)‖ ≤ (√2)^{q0}·⟨ℓ,t·ℓ⟩^{q0}·M·S_u .

`CylinderFourier.mixedBracket_peetre` at `k = ℓ + (k−ℓ)`, `η = t·ℓ + (η−t·ℓ)`. The datum leg is
absorbed by its own envelope, and what remains on the field leg is a weight at the *field's* mode
only — which is why finiteness of the mode support is enough and no lattice decay is needed. -/
theorem envBound_shear_term_le {q0 M Su t : ℝ} (hq0 : 0 ≤ q0) (hM0 : 0 ≤ M)
    (E : LatticeVec d → Fin d → ℂ) (hM : ∀ (l : LatticeVec d) (j : Fin d), ‖E l j‖ ≤ M)
    (u : Fin d → MixedCoeffField d d) (hu : ∀ j : Fin d, EnvBound q0 Su (u j))
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    mixedBracket k η ^ q0 * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
      ≤ Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * (M * Su) := by
  have hbr0 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) := mixedBracket_nonneg _ _
  have hbr1 : (0 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    mixedBracket_nonneg _ _
  have hpeetre : mixedBracket k η
      ≤ Real.sqrt 2 * mixedBracket l (t • latticeToEuclidean l)
          * mixedBracket (k - l) (η - t • latticeToEuclidean l) := by
    have h := mixedBracket_peetre l (k - l) (t • latticeToEuclidean l)
      (η - t • latticeToEuclidean l)
    have hk : l + (k - l) = k := by abel
    have hη : t • latticeToEuclidean l + (η - t • latticeToEuclidean l) = η := by abel
    rwa [hk, hη] at h
  have hrpow : mixedBracket k η ^ q0
      ≤ Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0
          * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 := by
    have h1 := Real.rpow_le_rpow (mixedBracket_nonneg k η) hpeetre hq0
    rw [Real.mul_rpow (by positivity) hbr1, Real.mul_rpow (Real.sqrt_nonneg 2) hbr0] at h1
    exact h1
  have hSu : (0 : ℝ) ≤ Su := by
    refine le_trans ?_ (hu j (k - l) (η - t • latticeToEuclidean l))
    exact mul_nonneg (Real.rpow_nonneg hbr1 _) (norm_nonneg _)
  have hAB : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * M := by
    have h2 : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
    have h3 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ q0 :=
      Real.rpow_nonneg hbr0 _
    positivity
  calc mixedBracket k η ^ q0 * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
      = mixedBracket k η ^ q0
          * (‖E l j‖ * ‖u j (k - l) (η - t • latticeToEuclidean l)‖) := by rw [norm_mul]
    _ ≤ (Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0
          * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0)
          * (M * ‖u j (k - l) (η - t • latticeToEuclidean l)‖) := by
        refine mul_le_mul hrpow
          (mul_le_mul_of_nonneg_right (hM l j) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
        have h2 : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
        have h3 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ q0 :=
          Real.rpow_nonneg hbr0 _
        have h4 : (0 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 :=
          Real.rpow_nonneg hbr1 _
        positivity
    _ = (Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * M)
          * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0
              * ‖u j (k - l) (η - t • latticeToEuclidean l)‖) := by ring
    _ ≤ (Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * M) * Su :=
        mul_le_mul_of_nonneg_left (hu j (k - l) (η - t • latticeToEuclidean l)) hAB
    _ = Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * (M * Su) := by ring

/-! ## The shear envelope constant -/

/-- **The shear's envelope constant at horizon `t`:**

    Σ_ε(q0, t) = (√2)^{q0} · Λ_ε(q0, t) · d ,

where `Λ_ε` is `Limit.regModeWeight`. Finite because `Π_ε` has finite mode support; `t`-monotone at
nonnegative order, which is what lets one constant serve on all of `[0, T]`. -/
def shearEnvConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 t : ℝ) : ℝ :=
  Real.sqrt 2 ^ q0 * regModeWeight (d := d) hε q0 t * (d : ℝ)

theorem shearEnvConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 t : ℝ) :
    0 ≤ shearEnvConst d hε q0 t := by
  have h1 : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have h2 : (0 : ℝ) ≤ regModeWeight (d := d) hε q0 t := regModeWeight_nonneg hε q0 t
  have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [shearEnvConst]
  positivity

theorem shearEnvConst_le_of_abs_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 t T : ℝ} (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) :
    shearEnvConst d hε q0 t ≤ shearEnvConst d hε q0 T := by
  have h1 : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmono := regModeWeight_le_of_abs_le (d := d) hε hq0 htT
  rw [shearEnvConst, shearEnvConst]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono h1) h3

/-! ## The shear envelope -/

/-- **The shear of a finitely supported field against an envelope-bounded family is
envelope-bounded, at the same order:**

    ⟨k,η⟩^{q0}‖(E·u)(k,η)‖ ≤ Σ_ε(q0,t) · M · S_u ,

where `M` bounds the field's coefficients and `S_u` their sheared family's envelope. -/
theorem envBound_shearDot_of_support {ε : ℝ} (hε : 0 < ε) {q0 M Su t T : ℝ} (hq0 : 0 ≤ q0)
    (hM0 : 0 ≤ M) (hSu0 : 0 ≤ Su) (htT : |t| ≤ T) (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, E l j = 0)
    (hM : ∀ (l : LatticeVec d) (j : Fin d), ‖E l j‖ ≤ M)
    (u : Fin d → MixedCoeffField d d) (hu : ∀ j : Fin d, EnvBound q0 Su (u j)) :
    EnvBound q0 (shearEnvConst d hε q0 T * (M * Su)) (shearDot t E u) := by
  classical
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  rw [shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) E hEsupp u k η]
  have hstep1 : mixedBracket k η ^ q0
        * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          mixedBracket k η ^ q0 * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := by
    have hnorm : ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum fun l _ => norm_sum_le _ _
    calc mixedBracket k η ^ q0 * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
        ≤ mixedBracket k η ^ q0 * ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_left hnorm hw0
      _ = ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            mixedBracket k η ^ q0 * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
  refine le_trans hstep1 ?_
  have hstep2 : ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
        mixedBracket k η ^ q0 * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ l ∈ regModes (d := d) hε, ∑ _j : Fin d,
          Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * (M * Su) := by
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
    exact envBound_shear_term_le hq0 hM0 E hM u hu k l η j
  refine le_trans hstep2 ?_
  have hkey : ∑ l ∈ regModes (d := d) hε, ∑ _j : Fin d,
        Real.sqrt 2 ^ q0 * mixedBracket l (t • latticeToEuclidean l) ^ q0 * (M * Su)
      = shearEnvConst d hε q0 t * (M * Su) := by
    rw [shearEnvConst, regModeWeight]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hkey]
  exact mul_le_mul_of_nonneg_right (shearEnvConst_le_of_abs_le d hε hq0 htT)
    (mul_nonneg hM0 hSu0)

/-! ## `S_ε` and `𝒟ₜ S_ε` in the envelope -/

/-- **`S_ε` is an envelope contraction**: `0 < σ_ε ≤ 1`, so the constant is unchanged. -/
theorem envBound_Seps {ε q0 S : ℝ} {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    EnvBound q0 S (Seps ε c) := by
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hσ : ‖((sepsSymbol ε k η : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sepsSymbol_nonneg ε k η)]
    exact sepsSymbol_le_one ε k η
  rw [Seps_apply, norm_mul]
  calc mixedBracket k η ^ q0 * (‖((sepsSymbol ε k η : ℝ) : ℂ)‖ * ‖c k η‖)
      ≤ mixedBracket k η ^ q0 * (1 * ‖c k η‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hw0
        exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
    _ = mixedBracket k η ^ q0 * ‖c k η‖ := by rw [one_mul]
    _ ≤ S := h k η

/-- **`𝒟ₜ S_ε` is envelope-bounded at the same order, at the price `(1+t)·ε⁻¹`.**

The Gaussian symbol of `S_ε` returns exactly the power of the bracket that the streaming multiplier
spends (`Limit.bracket_mul_sepsSymbol_le`). **This is the pointwise form of the `N = 1` Gaussian
gain, and it is the step that has no `ε = 0` analogue.** -/
theorem envBound_dtMul_Seps {ε q0 S t T : ℝ} (hε : 0 < ε) (htT : |t| ≤ T)
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) (j : Fin d) :
    EnvBound q0 ((1 + T) * ε⁻¹ * S) (dtMul t (Seps ε c) j) := by
  intro k η
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hbr0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hσ0 : (0 : ℝ) ≤ sepsSymbol ε k η := sepsSymbol_nonneg ε k η
  have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
  have hgain : mixedBracket k η * sepsSymbol ε k η ≤ ε⁻¹ :=
    bracket_mul_sepsSymbol_le hε k η
  have hsym : ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + T) * mixedBracket k η := by
    refine le_trans (norm_dtSymbol_le t k η j) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hbr0
  have hnorm : ‖dtMul t (Seps ε c) j k η‖
      = ‖Nonlinear.dtSymbol t k η j‖ * (sepsSymbol ε k η * ‖c k η‖) := by
    rw [dtMul_apply, Seps_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hσ0]
  rw [hnorm]
  have hstep : mixedBracket k η ^ q0
        * (‖Nonlinear.dtSymbol t k η j‖ * (sepsSymbol ε k η * ‖c k η‖))
      ≤ mixedBracket k η ^ q0
        * (((1 + T) * mixedBracket k η) * (sepsSymbol ε k η * ‖c k η‖)) := by
    refine mul_le_mul_of_nonneg_left ?_ hw0
    exact mul_le_mul_of_nonneg_right hsym (mul_nonneg hσ0 (norm_nonneg _))
  refine le_trans hstep ?_
  have hrearr : mixedBracket k η ^ q0
        * (((1 + T) * mixedBracket k η) * (sepsSymbol ε k η * ‖c k η‖))
      = (1 + T) * (mixedBracket k η * sepsSymbol ε k η)
          * (mixedBracket k η ^ q0 * ‖c k η‖) := by ring
  rw [hrearr]
  have hA : (0 : ℝ) ≤ (1 + T) * (mixedBracket k η * sepsSymbol ε k η) :=
    mul_nonneg ht1 (mul_nonneg hbr0 hσ0)
  calc (1 + T) * (mixedBracket k η * sepsSymbol ε k η) * (mixedBracket k η ^ q0 * ‖c k η‖)
      ≤ (1 + T) * (mixedBracket k η * sepsSymbol ε k η) * S :=
        mul_le_mul_of_nonneg_left (h k η) hA
    _ ≤ (1 + T) * ε⁻¹ * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS0
        exact mul_le_mul_of_nonneg_left hgain ht1

/-! ## The two terms of `eq:reg-profile` in the envelope -/

/-- **The background term of `eq:reg-profile` is envelope-closed:**

    ⟨k,η⟩^{q0}‖(𝓕_ε[c]·g)(k,η)‖ ≤ Σ_ε(q0,t) · C_W · S · S_g .

`ε`-dependent only through `Σ_ε` (i.e. through the mode support), and **linear** in each of the two
factors. `g` is the equilibrium's velocity gradient in the intended application, and it is fixed
data. -/
theorem envBound_regBg {ε q0 S Sg C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hSg0 : 0 ≤ Sg)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c)
    (g : Fin d → MixedCoeffField d d) (hg : ∀ j : Fin d, EnvBound q0 Sg (g j)) :
    EnvBound q0 (shearEnvConst d hε q0 T * (C_W * S * Sg)) (regBg ε W t c g) := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hM0 : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  rw [regBg]
  exact envBound_shearDot_of_support hε hq0 hM0 hSg0 htT (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW h t l j) g hg

/-- **The quadratic term of `eq:reg-profile` is envelope-closed at the same order:**

    ⟨k,η⟩^{q0}‖S_ε(𝓕_ε[c]·𝒟ₜ S_ε c)(k,η)‖ ≤ Σ_ε(q0,t) · C_W · S · (1+t) · ε⁻¹ · S .

**Quadratic in `S`, at the order `q0` on both legs** — which is the pointwise counterpart of
`Limit.xlowNorm_regQuadMoment_le`'s two facts: the vector field is quadratic (so a contraction needs
a ball, not a global Lipschitz bound) and the order the streaming multiplier spends is returned by
the Gaussian symbol rather than borrowed from the datum. The `ε⁻¹` is the price, and it is what
makes this estimate false in the limit `ε → 0`. -/
theorem envBound_regQuad {ε q0 S C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    EnvBound q0 (shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * S)))
      (regQuad ε W t c) := by
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hM0 : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  have hSu0 : (0 : ℝ) ≤ (1 + T) * ε⁻¹ * S := by
    have hε' : (0 : ℝ) ≤ ε⁻¹ := by positivity
    have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
    positivity
  rw [regQuad]
  refine envBound_Seps (ε := ε) ?_
  exact envBound_shearDot_of_support hε hq0 hM0 hSu0 htT (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW h t l j)
    (dtMul t (Seps ε c)) (fun j => envBound_dtMul_Seps hε htT h j)

end

end Limit

end LandauDamping
