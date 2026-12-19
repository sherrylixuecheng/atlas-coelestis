import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum
import LandauDamping.Gevrey.Background.Multipliers
import LandauDamping.Gevrey.Background.Tensor

/-!
# P07 slice 3 — the density norm `‖Aρ_ε(t)‖_{ℓ²_k}` and absolute summability of the field

`eq:P07-l2k` and `lem:P07-field-l1` of
`IntakeTex/P07_energy_linear_background_pedantic.tex`.

* `streamNormA` — `eq:P07-l2k`, the fixed-time slice `‖Aρ_ε(t)‖_{ℓ²_k}` of `Rho_eps`'
  summand, with `streamNormA_nonneg`.
* `field_l1_le` — `lem:P07-field-l1` (`eq:P07-field-l1`): `S_ε(t) = ∑_ℓ‖Ê_ε(t,ℓ)‖` is finite,
  with the explicit bound `C_W · latticeBracketConst d σ · ‖Aρ_ε(t)‖_{ℓ²_k}`, under `d/2 < σ`.
* `fieldOfCoeff`, `continuous_fieldOfCoeff`, `norm_fieldOfCoeff_le` — the last sentence of
  `lem:P07-field-l1`: the series `eq:P07-Efield` converges absolutely and uniformly,
  `E_ε(t,·)` is continuous on the torus, and `‖E_ε(t,·)‖_{L^∞} ≤ S_ε(t)`.

## The `ℓ²_k` index set: `ℤ^d`, not `ℤ^d \ {0}`

`eq:P07-l2k` and `eq:P07-field-l1` both sum over the *punctured* lattice `ℤ^d_* = ℤ^d \ {0}`.
`streamNormA` and `latticeBracketConst` sum over **all** of `ℤ^d`, which is this repo's standing
convention (`Rho_eps`, `latticeBracketConst`). Both divergences are recorded on the module page
(register entry `LBL-P07-F4`); each enlarges the right-hand side, so every estimate that consumes
them is a fortiori true, and the `k = 0` term of the field is genuinely `0`
(`norm_fieldSymbol` at `latticeNorm 0 = 0`), so nothing is lost on the left.

## The summability hypothesis `hρ`

`lem:P07-field-l1` assumes `‖Aρ_ε(t)‖_{ℓ²_k} < ∞`. That hypothesis is **load-bearing and not
optional**: `streamNormA` is a `tsum`, hence `0` on a non-summable family, so without `hρ` the
conclusion would read `∑_ℓ‖Ê‖ ≤ 0` and be false. It appears below as `hρ`.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory

variable {d : ℕ}

/-! ## Item 8 — `eq:P07-l2k` -/

/-- **`eq:P07-l2k`.** The fixed-time density norm

`‖Aρ(t)‖_{ℓ²_k} = (∑_k |A(t,k,kt) ρ̂(t,k)|²)^{1/2}`,

with `A(t,k,kt) = W_{σ,λ,s}(k, t·k) = e^{λ⟨k,tk⟩^s}⟨k,tk⟩^σ` the base's mixed
Sobolev–Gevrey weight evaluated on the free-transport line `η = t·k`.

Regime: every `(σ, λ, s, t, ρ)`. A `tsum`, hence **junk (`0`) on a non-summable family** —
which is why `field_l1_le` carries the summability hypothesis `lem:P07-field-l1` states.

**Index set:** all of `ℤ^d`, where `eq:P07-l2k` writes `ℤ^d_*`; see the module docstring. -/
noncomputable def streamNormA (σ lam s t : ℝ) (ρ : (Fin d → ℤ) → ℂ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ,
    (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)

/-- `0 ≤ ‖Aρ(t)‖_{ℓ²_k}`: a square root. -/
theorem streamNormA_nonneg (σ lam s t : ℝ) (ρ : (Fin d → ℤ) → ℂ) :
    0 ≤ streamNormA σ lam s t ρ :=
  Real.sqrt_nonneg _

/-- The summand of `streamNormA`, named so the summability hypotheses below read cleanly. -/
theorem streamNormA_sq_summand_nonneg (σ lam s t : ℝ) (ρ : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    0 ≤ (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 :=
  sq_nonneg _

/-! ## Two elementary comparisons used by `lem:P07-field-l1` -/

/-- `⟨k⟩ ≤ ⟨k, η⟩`: adding velocity frequency can only increase the mixed bracket.
Regime: every `k`, `η`, every velocity dimension. -/
theorem latticeBracket_le_mixedBracket {n : ℕ} (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : latticeBracket k ≤ mixedBracket k η := by
  rw [latticeBracket_eq_sqrt, mixedBracket]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖η‖])

/-- `⟨ℓ⟩^σ ≤ A(t,ℓ,ℓt)`, the first step of `lem:P07-field-l1`'s proof: the Gevrey factor is
`≥ 1` (`0 ≤ λ`) and the bracket only grows along the free-transport line (`0 ≤ σ`).
Regime: `0 ≤ σ`, `0 ≤ λ`; every `s`, `t`, `ℓ`. -/
theorem latticeBracket_rpow_le_sobolevGevreyWeight_onLine {σ s lam : ℝ} (hσ : 0 ≤ σ)
    (hlam : 0 ≤ lam) (t : ℝ) (k : Fin d → ℤ) :
    latticeBracket k ^ σ ≤ sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) := by
  have hlb : 0 ≤ latticeBracket k := mixedBracket_nonneg k _
  have hmono : latticeBracket k ^ σ ≤ mixedBracket k (t • latticeToEuclidean k) ^ σ :=
    Real.rpow_le_rpow hlb (latticeBracket_le_mixedBracket k _) hσ
  have hexp : (1 : ℝ) ≤ Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) :=
    Real.one_le_exp
      (mul_nonneg hlam (Real.rpow_nonneg (mixedBracket_nonneg _ _) _))
  calc latticeBracket k ^ σ ≤ mixedBracket k (t • latticeToEuclidean k) ^ σ := hmono
    _ ≤ mixedBracket k (t • latticeToEuclidean k) ^ σ
          * Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) hexp
    _ = sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) := rfl

/-- `‖Ê(k)‖ ≤ C_W‖ρ̂(k)‖` **for every `k`, including `k = 0`**: for `k ≠ 0` this is
`ass:P07-W` together with `γ_W ≥ 1` and `|k| ≥ 1`, and at `k = 0` the left side vanishes
because `Ê = -ikŴρ̂` carries the factor `|k| = 0`.

Regime: `0 < C_W`, `1 ≤ γ_W`, `ass:P07-W` on the punctured lattice. -/
theorem norm_fieldSymbol_le_mul_norm {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 1 ≤ γW)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (k : Fin d → ℤ) : ‖fieldSymbol W ρ k‖ ≤ C_W * ‖ρ k‖ := by
  rw [norm_fieldSymbol]
  by_cases hk : k = 0
  · subst hk
    rw [latticeNorm_zero, zero_mul, zero_mul]
    positivity
  · have hknorm_sq : (1 : ℝ) ≤ latticeNorm k ^ 2 := one_le_latticeNorm_sq hk
    have hknn : 0 ≤ latticeNorm k := latticeNorm_nonneg k
    have hk1 : (1 : ℝ) ≤ latticeNorm k := by nlinarith
    have hkpos : 0 < latticeNorm k := lt_of_lt_of_le zero_lt_one hk1
    -- `|k| · |k|^{-(1+γ_W)} = |k|^{-γ_W} ≤ 1`
    have hmul : latticeNorm k * latticeNorm k ^ (-(1 + γW)) = latticeNorm k ^ (-γW) := by
      have hsplit := Real.rpow_add hkpos 1 (-(1 + γW))
      rw [Real.rpow_one] at hsplit
      rw [← hsplit]
      congr 1
      ring
    have hle_one : latticeNorm k ^ (-γW) ≤ 1 := by
      have : latticeNorm k ^ (-γW) ≤ latticeNorm k ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      simpa using this
    calc latticeNorm k * ‖W k‖ * ‖ρ k‖
        ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + γW))) * ‖ρ k‖ := by
          have := hW k hk
          have hstep : latticeNorm k * ‖W k‖
              ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + γW))) :=
            mul_le_mul_of_nonneg_left this hknn
          exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
      _ = C_W * latticeNorm k ^ (-γW) * ‖ρ k‖ := by rw [← hmul]; ring
      _ ≤ C_W * 1 * ‖ρ k‖ := by
          have hstep : C_W * latticeNorm k ^ (-γW) ≤ C_W * 1 :=
            mul_le_mul_of_nonneg_left hle_one hC_W.le
          exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
      _ = C_W * ‖ρ k‖ := by ring

/-! ## Item 9 — `lem:P07-field-l1` (`eq:P07-field-l1`) -/

/-- **`lem:P07-field-l1` / `eq:P07-field-l1`.** Absolute summability of the field, with the
explicit constant:

`S_ε(t) = ∑_ℓ ‖Ê_ε(t,ℓ)‖ ≤ C_W · (∑_ℓ ⟨ℓ⟩^{-2σ})^{1/2} · ‖Aρ_ε(t)‖_{ℓ²_k} < ∞`.

Regime: `d/2 < σ` (this is `2σ > d`, and it is the **only** place P07 needs it — see
`rem:P07-unused-params`), `0 ≤ λ`, `0 < C_W`, `1 ≤ γ_W`, `ass:P07-W`, and the source's own
`‖Aρ_ε(t)‖_{ℓ²_k} < ∞` in the form `hρ`. Every `s`, `t`, `ρ`.

Proof, as in the tex: `‖Ê(ℓ)‖ ≤ C_W‖ρ̂(ℓ)‖` (`norm_fieldSymbol_le_mul_norm`), then
`⟨ℓ⟩^σ ≤ A(t,ℓ,ℓt)` (`latticeBracket_rpow_le_sobolevGevreyWeight_onLine`), then the base's
weighted `ℓ¹ ⊆ ℓ²` embedding `weighted_l1_le_latticeBracketConst_mul_l2` at `q = σ`.

**The constant is `C_W · latticeBracketConst d σ`**, i.e. the weight sum runs over the full
lattice rather than the source's punctured `∑_{ℓ≠0}⟨ℓ⟩^{-2σ}`, so it is larger by the single
term `⟨0⟩^{-2σ} = 1`. Nothing downstream depends on it; in particular `C_⋆` does not. -/
theorem field_l1_le {σ s lam C_W γW : ℝ} (hσd : (d : ℝ) / 2 < σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2) :
    Summable (fun k : Fin d → ℤ => ‖fieldSymbol W ρ k‖) ∧
      ∑' k : Fin d → ℤ, ‖fieldSymbol W ρ k‖
        ≤ C_W * latticeBracketConst d σ * streamNormA σ lam s t ρ := by
  have hσ : 0 ≤ σ := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  -- the ℂ-valued carrier of the real family `‖Ê(·)‖`, so the base's `ℓ¹ ⊆ ℓ²` lemma applies
  set H : (Fin d → ℤ) → ℂ := fun k => ((‖fieldSymbol W ρ k‖ : ℝ) : ℂ) with hHdef
  have hHnorm : ∀ k, ‖H k‖ = ‖fieldSymbol W ρ k‖ := by
    intro k
    rw [hHdef]
    simp [Complex.norm_real]
  -- pointwise domination of the weighted `ℓ²` summand by `C_W² ·` the `Aρ` summand
  have hdom : ∀ k : Fin d → ℤ, (latticeBracket k ^ σ * ‖H k‖) ^ 2
      ≤ C_W ^ 2 * (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 := by
    intro k
    have h1 : latticeBracket k ^ σ * ‖H k‖
        ≤ sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * (C_W * ‖ρ k‖) := by
      rw [hHnorm]
      refine mul_le_mul (latticeBracket_rpow_le_sobolevGevreyWeight_onLine hσ hlam t k)
        (norm_fieldSymbol_le_mul_norm hC_W hγW W ρ hW k) (norm_nonneg _)
        (sobolevGevreyWeight_nonneg _ _ _ _ _)
    have h0 : 0 ≤ latticeBracket k ^ σ * ‖H k‖ :=
      mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _)
    calc (latticeBracket k ^ σ * ‖H k‖) ^ 2
        ≤ (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * (C_W * ‖ρ k‖)) ^ 2 := by
          nlinarith [h0, h1]
      _ = C_W ^ 2 * (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 := by
          ring
  have hHsum : Summable fun k : Fin d → ℤ => (latticeBracket k ^ σ * ‖H k‖) ^ 2 :=
    (hρ.mul_left (C_W ^ 2)).of_nonneg_of_le (fun k => sq_nonneg _) hdom
  obtain ⟨hsummable, hbound⟩ := weighted_l1_le_latticeBracketConst_mul_l2 hσd H hHsum
  -- transport back from `H` to `‖Ê(·)‖`
  have hEsummable : Summable fun k : Fin d → ℤ => ‖fieldSymbol W ρ k‖ := by
    simpa [hHnorm] using hsummable
  refine ⟨hEsummable, ?_⟩
  -- `√(∑ (⟨k⟩^σ‖H k‖)²) ≤ C_W · streamNormA`
  have hsq : Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ σ * ‖H k‖) ^ 2)
      ≤ C_W * streamNormA σ lam s t ρ := by
    have hle : (∑' k : Fin d → ℤ, (latticeBracket k ^ σ * ‖H k‖) ^ 2)
        ≤ C_W ^ 2 * ∑' k : Fin d → ℤ,
            (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 := by
      rw [← tsum_mul_left]
      exact hHsum.tsum_le_tsum hdom (hρ.mul_left (C_W ^ 2))
    calc Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ σ * ‖H k‖) ^ 2)
        ≤ Real.sqrt (C_W ^ 2 * ∑' k : Fin d → ℤ,
            (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = C_W * streamNormA σ lam s t ρ := by
          rw [Real.sqrt_mul (sq_nonneg C_W), Real.sqrt_sq hC_W.le, streamNormA]
  calc ∑' k : Fin d → ℤ, ‖fieldSymbol W ρ k‖
      = ∑' k : Fin d → ℤ, ‖H k‖ := by simp [hHnorm]
    _ ≤ latticeBracketConst d σ
          * Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ σ * ‖H k‖) ^ 2) := hbound
    _ ≤ latticeBracketConst d σ * (C_W * streamNormA σ lam s t ρ) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ = C_W * latticeBracketConst d σ * streamNormA σ lam s t ρ := by ring

/-! ## Item 10 — the last sentence of `lem:P07-field-l1` -/

/-- **`eq:P07-Efield`.** The field synthesized from its Fourier coefficients,
`E(x) = ∑_ℓ e^{2πi ℓ·x} Ê(ℓ)`, `ℂ^d`-valued on the unit torus.

Convention: `UnitAddTorus.mFourier` is the character `∏_j e^{2πi ℓ_j x_j}` on `(ℝ/ℤ)^d`. This
is the **same** position-side convention as `UnitAddTorus.mFourierCoeff`, hence as the base's
`srcCoeffIntegral` and therefore as `def:P07-fourier`; the tex's `e^{iℓ·z}` on `(ℝ/2πℤ)^d` is
the same character in the tex's coordinates.

Regime: every `Ê`. A `tsum`, hence **junk (`0`) where `Ê` is not summable**; absolute
convergence is `norm_fieldOfCoeff_le`'s hypothesis. -/
noncomputable def fieldOfCoeff (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  ∑' l : Fin d → ℤ, UnitAddTorus.mFourier l x • Eh l

/-- Each term of `eq:P07-Efield` has norm `‖Ê(ℓ)‖`, so absolute summability of the
coefficients is absolute summability of the series, uniformly in `x`. -/
theorem norm_mFourier_smul (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (l : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) : ‖UnitAddTorus.mFourier l x • Eh l‖ = ‖Eh l‖ := by
  rw [norm_smul, norm_mFourier_apply, one_mul]

/-- **`lem:P07-field-l1`, last sentence (continuity).** If `∑_ℓ‖Ê(ℓ)‖ < ∞` then the series
`eq:P07-Efield` converges absolutely and uniformly and `E` is continuous on the torus.

Regime: `Summable (‖Ê(·)‖)` — exactly what `field_l1_le` supplies under `d/2 < σ`. -/
theorem continuous_fieldOfCoeff {Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)}
    (hEh : Summable fun l => ‖Eh l‖) : Continuous (fieldOfCoeff Eh) := by
  refine continuous_tsum (fun l => ?_) hEh (fun l x => ?_)
  · exact ((UnitAddTorus.mFourier l).continuous).smul continuous_const
  · exact le_of_eq (norm_mFourier_smul Eh l x)

/-- **`lem:P07-field-l1`, last sentence (sup bound).** `‖E(·)‖_{L^∞} ≤ S_ε(t) = ∑_ℓ‖Ê(ℓ)‖`.

Regime: `Summable (‖Ê(·)‖)`; every `x`. This is the Weierstrass criterion: every term has
norm exactly `‖Ê(ℓ)‖`. -/
theorem norm_fieldOfCoeff_le {Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)}
    (hEh : Summable fun l => ‖Eh l‖) (x : UnitAddTorus (Fin d)) :
    ‖fieldOfCoeff Eh x‖ ≤ ∑' l : Fin d → ℤ, ‖Eh l‖ := by
  have hsummable : Summable fun l : Fin d → ℤ => ‖UnitAddTorus.mFourier l x • Eh l‖ := by
    simpa [norm_mFourier_smul] using hEh
  calc ‖fieldOfCoeff Eh x‖ ≤ ∑' l : Fin d → ℤ, ‖UnitAddTorus.mFourier l x • Eh l‖ :=
        norm_tsum_le_tsum_norm hsummable
    _ = ∑' l : Fin d → ℤ, ‖Eh l‖ := by simp [norm_mFourier_smul]

end LandauDamping.Background
