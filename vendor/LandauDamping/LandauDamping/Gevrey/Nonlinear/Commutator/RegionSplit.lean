import Mathlib
import LandauDamping.Gevrey.Nonlinear.Commutator.Pairing

/-!
# P08 slice 9, item 66 (second half) — the region split of `eq:P08-maincomm`

`cor:P08-maincomm`'s proof, after the isometry step: *"Split the domain into Region I and Region II.
On Region I use `|B(t,X) − B(t,Y)| ≤ B(t,X) + B(t,Y)` (both are positive) and apply `lem:P08-T2` to
the `B(t,X)` part and `lem:P08-T3` to the `B(t,Y)` part, in both cases with `h₁ = h₂ = w`. On
Region II apply `lem:P08-T4` with `h₁ = h₂ = w`."* This module is that paragraph, and nothing else.

## Correction C6, inherited rather than re-decided

The variant of `lem:P08-P05` is fixed per region inside `Nonlinear/Estimates.lean` and **is not
re-chosen here**: this module calls `trilinear_T2`, `trilinear_T3` and `trilinear_T4` by name, once
each, and never touches the trilinear cores. The three `have`s below are therefore the two named
Region-I estimates and the one named Region-II estimate of the source, in that order — the shape
correction C6 asks for, one level up.

## Why the split needs measurability, where `lem:P08-T0` did not

`lem:P08-T0`'s proof compares integrands pointwise and never adds two integrals, so it gets away
with `lintegral_mono` alone. Here the majorant is a **sum** of three region terms and the bound is
the sum of the three estimates, so `∫⁻` has to be split across `+` — and `∫⁻` is *not* subadditive
without measurability (take complementary non-measurable indicators). Hence
`measurableSet_regionI`, and hence the two `Measurable` side goals of
`tsum_tsum_lintegral_le_add_three`. Only the two Region-I terms need it; the Region-II term rides
along on the right of the split.

## What collects `M₁`

`eq:P08-T2lem` carries `⟨t⟩²` while `eq:P08-T3lem` and `eq:P08-T4lem` carry `⟨t⟩^{2−κ}`, and
`κ = σ − q ≥ 0` with `⟨t⟩ ≥ 1`, so `⟨t⟩^{2−κ} ≤ ⟨t⟩²`. That single comparison is what lets the three
first-bracket constants be added into `9^{σ+1} + 8 + C_{s,σ}`, i.e. into `M₁` — the source's own
last step. The `λ`-carrying summand of `eq:P08-T4lem` keeps its sharp `⟨t⟩^{2−κ}` and becomes `M₂`
exactly, with no inequality spent: `M₂ = (8√2/7)S_qC_WC_{s,σ}` **is** `√2S_qC_WC_{s,σ}·(8/7)`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `cor:P08-maincomm`'s proof (the region
split and the constant collection), `lem:P08-T2`, `lem:P08-T3`, `lem:P08-T4`, `eq:P08-M`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier LandauDamping LandauDamping.Background MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## Region I as a measurable set -/

/-- **Region I of `eq:P08-regions` is measurable** in the velocity frequency: `⟨Y⟩ ≤ 8⟨Z⟩` is a
closed condition, `⟨·⟩` being continuous in `η` (`continuous_mixedBracket`) and the shift
`η ↦ η − t·ℓ` continuous.

This is what `lem:P08-T0`'s proof did not need and this module does: see the module docstring. -/
theorem measurableSet_regionI (t : ℝ) (k l : Fin d → ℤ) :
    MeasurableSet {η : EuclideanSpace ℝ (Fin d) |
      mixedBracket (k - l) (η - t • latticeToEuclidean l)
        ≤ 8 * mixedBracket l (t • latticeToEuclidean l)} := by
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    (continuous_mixedBracket (k - l)).comp (continuous_id.sub continuous_const)
  exact measurableSet_le hc.measurable measurable_const

/-! ## Splitting a lattice sum–integral across three majorants -/

/-- **`∫⁻` across a three-term majorant, summed over the lattice twice.** If `f` is dominated
pointwise by `g₁ + g₂ + g₃` and the first two are measurable, the double sum–integral of `f` is at
most the sum of the three double sum–integrals.

The measurability of `g₁` and `g₂` is **not** decoration: `∫⁻` is not subadditive for arbitrary
nonnegative functions (complementary indicators of a non-measurable set), so without it the middle
step is false. `g₃` needs nothing, being the last summand.

Regime: every `d`, every `ℝ≥0∞`-valued families. No summability. -/
theorem tsum_tsum_lintegral_le_add_three
    {f g₁ g₂ g₃ : (Fin d → ℤ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg₁ : ∀ k l : Fin d → ℤ, Measurable (g₁ k l))
    (hg₂ : ∀ k l : Fin d → ℤ, Measurable (g₂ k l))
    (h : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      f k l η ≤ g₁ k l η + g₂ k l η + g₃ k l η) :
    (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, f k l η)
      ≤ (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, g₁ k l η)
        + (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, g₂ k l η)
        + ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, g₃ k l η := by
  have hmode : ∀ k l : Fin d → ℤ, (∫⁻ η, f k l η)
      ≤ (∫⁻ η, g₁ k l η) + (∫⁻ η, g₂ k l η) + ∫⁻ η, g₃ k l η := by
    intro k l
    calc (∫⁻ η, f k l η) ≤ ∫⁻ η, (g₁ k l η + g₂ k l η + g₃ k l η) :=
          lintegral_mono (h k l)
      _ = (∫⁻ η, g₁ k l η) + (∫⁻ η, g₂ k l η) + ∫⁻ η, g₃ k l η := by
          have hg₁₂ : Measurable (fun η => g₁ k l η + g₂ k l η) := (hg₁ k l).add (hg₂ k l)
          rw [lintegral_add_left hg₁₂ (g₃ k l), lintegral_add_left (hg₁ k l) (g₂ k l)]
  have hinner : ∀ k : Fin d → ℤ, (∑' l : Fin d → ℤ,
        ((∫⁻ η, g₁ k l η) + (∫⁻ η, g₂ k l η) + ∫⁻ η, g₃ k l η))
      = (∑' l : Fin d → ℤ, ∫⁻ η, g₁ k l η) + (∑' l : Fin d → ℤ, ∫⁻ η, g₂ k l η)
        + ∑' l : Fin d → ℤ, ∫⁻ η, g₃ k l η := by
    intro k
    rw [ENNReal.tsum_add, ENNReal.tsum_add]
  calc (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, f k l η)
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ,
          ((∫⁻ η, g₁ k l η) + (∫⁻ η, g₂ k l η) + ∫⁻ η, g₃ k l η) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => hmode k l
    _ = ∑' k : Fin d → ℤ, ((∑' l : Fin d → ℤ, ∫⁻ η, g₁ k l η)
          + (∑' l : Fin d → ℤ, ∫⁻ η, g₂ k l η) + ∑' l : Fin d → ℤ, ∫⁻ η, g₃ k l η) :=
        tsum_congr hinner
    _ = (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, g₁ k l η)
          + (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, g₂ k l η)
          + ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, g₃ k l η := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add]

/-! ## The pointwise region split -/

/-- **The region split of `cor:P08-maincomm`'s proof, pointwise.** Everywhere in `(k, ℓ, η)`,

`commutatorMajorant ≤ 𝟙_I·(T2 integrand) + 𝟙_I·(T3 integrand) + 𝟙_{II}·(T4 integrand)`,

the three right-hand terms being *verbatim* the left-hand sides of `eq:P08-T2lem`, `eq:P08-T3lem`
and `eq:P08-T4lem` at `h₁ = h₂ = h`.

On Region I the source's `|B(X) − B(Y)| ≤ B(X) + B(Y)` — both weights positive — splits the majorant
into the `B(X)`-weighted integrand of `lem:P08-T2` and the `B(Y)`-weighted one of `lem:P08-T3`,
while the Region-II indicator vanishes. On Region II the two Region-I indicators vanish and the
majorant **is** `lem:P08-T4`'s integrand, with no inequality spent — which is why the difference of
weights survives to be estimated by `lem:P08-core` there rather than being thrown away.

Regime: every `(σ, λ, s, t)`, every field data, every coefficient family, every `(k, ℓ, η)`. -/
theorem commutatorMajorant_le_regionSplit (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k l : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    commutatorMajorant σ lam s t W ρ h k l η
      ≤ Set.indicator {η : EuclideanSpace ℝ (Fin d) |
              mixedBracket (k - l) (η - t • latticeToEuclidean l)
                ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
            (fun η => ennGevreyMajorant (σ + 1) lam s h k η
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
              * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
          + Set.indicator {η : EuclideanSpace ℝ (Fin d) |
              mixedBracket (k - l) (η - t • latticeToEuclidean l)
                ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
            (fun η => ennGevreyMajorant (σ + 1) lam s h k η
              * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
              * ennGevreyMajorant (σ + 1) lam s h (k - l) (η - t • latticeToEuclidean l)) η
          + Set.indicator {η : EuclideanSpace ℝ (Fin d) |
              8 * mixedBracket l (t • latticeToEuclidean l)
                < mixedBracket (k - l) (η - t • latticeToEuclidean l)}
            (fun η => ennGevreyMajorant (σ + 1) lam s h k η
              * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
                  * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                      - sobolevGevreyWeight (σ + 1) lam s (k - l)
                          (η - t • latticeToEuclidean l)|)
              * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ) η := by
  by_cases hη : mixedBracket (k - l) (η - t • latticeToEuclidean l)
      ≤ 8 * mixedBracket l (t • latticeToEuclidean l)
  · -- ▸ Region I: `|B(X) − B(Y)| ≤ B(X) + B(Y)`, the two Region-I integrands
    have hI : η ∈ {η : EuclideanSpace ℝ (Fin d) |
        mixedBracket (k - l) (η - t • latticeToEuclidean l)
          ≤ 8 * mixedBracket l (t • latticeToEuclidean l)} := hη
    have hII : η ∉ {η : EuclideanSpace ℝ (Fin d) |
        8 * mixedBracket l (t • latticeToEuclidean l)
          < mixedBracket (k - l) (η - t • latticeToEuclidean l)} := not_lt.mpr hη
    rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI, Set.indicator_of_notMem hII, add_zero]
    have hBX : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s k η :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hBY : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s (k - l)
        (η - t • latticeToEuclidean l) := sobolevGevreyWeight_nonneg _ _ _ _ _
    have hb : ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
          - sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)|
        ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          + ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
              (η - t • latticeToEuclidean l)) := by
      rw [← ENNReal.ofReal_add hBX hBY]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    calc commutatorMajorant σ lam s t W ρ h k l η
        = ennGevreyMajorant (σ + 1) lam s h k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
                * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                    - sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l)|)
            * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ := rfl
      _ ≤ ennGevreyMajorant (σ + 1) lam s h k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
                * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                    + ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l))))
            * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ :=
          mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)) le_rfl
      _ = ennGevreyMajorant (σ + 1) lam s h k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                * ‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
            * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ
          + ennGevreyMajorant (σ + 1) lam s h k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
            * ennGevreyMajorant (σ + 1) lam s h (k - l) (η - t • latticeToEuclidean l) := by
          rw [ennGevreyMajorant_symbolB σ lam s h (k - l) (η - t • latticeToEuclidean l)]
          ring
  · -- ▸ Region II: the majorant **is** `eq:P08-T4lem`'s integrand
    have hI : η ∉ {η : EuclideanSpace ℝ (Fin d) |
        mixedBracket (k - l) (η - t • latticeToEuclidean l)
          ≤ 8 * mixedBracket l (t • latticeToEuclidean l)} := hη
    have hII : η ∈ {η : EuclideanSpace ℝ (Fin d) |
        8 * mixedBracket l (t • latticeToEuclidean l)
          < mixedBracket (k - l) (η - t • latticeToEuclidean l)} := not_le.mp hη
    rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI, Set.indicator_of_mem hII,
      zero_add, zero_add]
    exact le_rfl

/-! ## The three estimates, added -/

/-- **The `ℝ≥0∞` heart of item 66.** The double sum–integral of `eq:P08-maincomm`'s majorant is
bounded by the source's own right-hand side, constants and all:

`∑'_k ∑'_ℓ ∫⁻ commutatorMajorant
    ≤ M₁·⟨t⟩²·‖Aρ_ε(t)‖·‖Bĥ‖² + M₂·λ·⟨t⟩^{2−κ}·‖Aρ_ε(t)‖·‖⟨·⟩^{s/2}Bĥ‖²`,

with `M₁ = √2S_qC_W(9^{σ+1}+8+C_{s,σ})` and `M₂ = (8√2/7)S_qC_WC_{s,σ}` of `eq:P08-M` — no
existential, no absorbed factor, and no dependence on `ε`, `t`, `α`, `λ` or the profile in either
constant.

Everything is in `[0,∞]`: `⊤` is a legitimate value of all three norms, so no finiteness hypothesis
appears. Item 66 is where finiteness enters, and it enters in conclusion position.

Regime: `ass:P08-params` (`q ≤ σ`, `0 < s < 1`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the
mode bound off the zero mode), `0 ≤ t`, and the source's own measurability of the family. -/
theorem tsum_lintegral_commutatorMajorant_le {σ s lam C_W γW : ℝ}
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (hh : ∀ k, Measurable (h k)) :
    (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        commutatorMajorant σ lam s t W ρ h k l η)
      ≤ ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2) * ennStreamNormA σ lam s t ρ
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h) ^ 2
          + ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
            * ennStreamNormA σ lam s t ρ
            * ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h) ^ 2 := by
  have hσ : (0 : ℝ) ≤ σ := le_trans (qOrder_nonneg d) hσq
  -- ▸ the three named estimates, at `h₁ = h₂ = h`
  have hT2 := trilinear_T2 hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW h h hh hh
  have hT3 := trilinear_T3 hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW h h hh hh
  have hT4 := trilinear_T4 hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW h h hh hh
  refine le_trans (le_trans (tsum_tsum_lintegral_le_add_three
    (h := commutatorMajorant_le_regionSplit σ lam s t W ρ h) ?_ ?_)
    (add_le_add (add_le_add hT2 hT3) hT4)) ?_
  · -- measurability of the Region-I `B(X)` integrand
    intro k l
    refine Measurable.indicator ?_ (measurableSet_regionI t k l)
    exact ((measurable_ennGevreyMajorant _ _ _ (hh k)).mul
      ((((measurable_sobolevGevreyWeight (σ + 1) lam s k).ennreal_ofReal).mul
        measurable_const).mul ((measurable_id.sub_const _).enorm))).mul
      (((hh (k - l)).comp (measurable_id.sub_const _)).enorm)
  · -- measurability of the Region-I `B(Y)` integrand
    intro k l
    refine Measurable.indicator ?_ (measurableSet_regionI t k l)
    exact ((measurable_ennGevreyMajorant _ _ _ (hh k)).mul
      (measurable_const.mul ((measurable_id.sub_const _).enorm))).mul
      ((measurable_ennGevreyMajorant _ _ _ (hh (k - l))).comp
        (measurable_id.sub_const _))
  -- ▸ the constant collection: `⟨t⟩^{2−κ} ≤ ⟨t⟩²` gathers `M₁`, and `M₂` is exact
  have hSq0 : (0 : ℝ) ≤ Sq d := (Sq_pos d).le
  have hCs0 : (0 : ℝ) ≤ profileDerivConst s σ := (profileDerivConst_pos hs0 hσ).le
  have h9 : (0 : ℝ) ≤ (9 : ℝ) ^ (σ + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h2r : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hjb : (0 : ℝ) < jbr t := jbr_pos t
  have hpow : (0 : ℝ) ≤ jbr t ^ (2 - (σ - (qOrder d : ℝ))) := Real.rpow_nonneg hjb.le _
  have h32 : jbr t ^ (2 - (σ - (qOrder d : ℝ))) ≤ jbr t ^ 2 := by
    have hle : 2 - (σ - (qOrder d : ℝ)) ≤ (2 : ℝ) := by linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (one_le_jbr t) hle
    rwa [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr
  have hc2 : (0 : ℝ) ≤ (9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h9 h2r) hSq0) hC_W.le) (pow_nonneg hjb.le 2)
  have hc3 : (0 : ℝ) ≤ 8 * Real.sqrt 2 * Sq d * C_W * jbr t ^ (2 - (σ - (qOrder d : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2r) hSq0) hC_W.le) hpow
  have hc4 : (0 : ℝ) ≤ Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
      * jbr t ^ (2 - (σ - (qOrder d : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2r hSq0) hC_W.le) hCs0) hpow
  have hcoll : ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2)
        + ENNReal.ofReal (8 * Real.sqrt 2 * Sq d * C_W * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
        + ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
            * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
      ≤ ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2) := by
    rw [← ENNReal.ofReal_add hc2 hc3, ← ENNReal.ofReal_add (by linarith) hc4]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : 8 * Real.sqrt 2 * Sq d * C_W * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
        ≤ 8 * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2 :=
      mul_le_mul_of_nonneg_left h32
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2r) hSq0) hC_W.le)
    have e4 : Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
          * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
        ≤ Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ * jbr t ^ 2 :=
      mul_le_mul_of_nonneg_left h32
        (mul_nonneg (mul_nonneg (mul_nonneg h2r hSq0) hC_W.le) hCs0)
    have ering : (9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2
          + 8 * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2
          + Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ * jbr t ^ 2
        = M1 d s σ C_W * jbr t ^ 2 := by
      rw [M1]; ring
    linarith
  have hflat : ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
          * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) * ENNReal.ofReal (8 / 7 * lam)
      = ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) := by
    rw [← ENNReal.ofReal_mul hc4]
    congr 1
    rw [M2]; ring
  set A : ℝ≥0∞ := ennStreamNormA σ lam s t ρ with hA
  set m : ℝ≥0∞ := ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h) with hm
  set m' : ℝ≥0∞ := ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h) with hm'
  calc ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2) * A * m * m
        + ENNReal.ofReal (8 * Real.sqrt 2 * Sq d * C_W
            * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) * A * m * m
        + ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
            * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) * A
          * (m * m + ENNReal.ofReal (8 / 7 * lam) * (m' * m'))
      = (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2)
            + ENNReal.ofReal (8 * Real.sqrt 2 * Sq d * C_W
                * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
            + ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
                * jbr t ^ (2 - (σ - (qOrder d : ℝ))))) * (A * (m * m))
          + ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
              * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) * ENNReal.ofReal (8 / 7 * lam)
            * (A * (m' * m')) := by ring
    _ ≤ ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2) * (A * (m * m))
          + ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
            * (A * (m' * m')) := by
        rw [hflat]
        exact add_le_add (mul_le_mul' hcoll le_rfl) le_rfl
    _ = ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2) * A * m ^ 2
          + ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) * A
            * m' ^ 2 := by
        rw [pow_two m, pow_two m']
        ring

end LandauDamping.Nonlinear
