import Mathlib
import BosonicLean.Fock.Ladder

/-!
# QF-01 · Unbounded scalar oscillator field on its Hilbert core

Realize a single bosonic mode on the Hilbert space of square-summable
occupation amplitudes. Embed finite particle vectors into this space,
prove the embedding has dense range, and act on that core with the sum
of the weighted creation and annihilation shifts. The matrix coefficient
to the next occupation grows as sqrt(n+1), which rules out a bounded
extension to the Hilbert space. Multimode fields and identification of
the causal distribution remain separate.
-/

set_option autoImplicit false

open BosonicLean.Fock
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Hilbert space of normalized occupation amplitudes for one scalar mode. -/
noncomputable abbrev SingleModeHilbert := lp (fun _ : ℕ => ℂ) 2

/-- Canonical map from the finite-particle core to occupation amplitudes. -/
noncomputable def singleModeEmbed : (ℕ →₀ ℂ) →ₗ[ℂ] SingleModeHilbert :=
  Finsupp.lsum ℂ (fun n => (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n).toLinearMap)

/-- The embedding preserves all normalized occupation coordinates. -/
theorem single_mode_embed_coordinate (v : ℕ →₀ ℂ) (n : ℕ) :
    singleModeEmbed v n = v n := by
  let L : SingleModeHilbert →ₗ[ℂ] ℂ :=
    lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ => ℂ) 2 n
  have hComp : L.comp singleModeEmbed = Finsupp.lapply n := by
    apply Finsupp.lhom_ext
    intro i z
    simp only [LinearMap.comp_apply, singleModeEmbed, Finsupp.lsum_single,
      ContinuousLinearMap.coe_coe, lp.singleContinuousLinearMap_apply]
    simp [L, lp.evalₗ_apply, lp.single_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
  simpa only [LinearMap.comp_apply, L, lp.evalₗ_apply, Finsupp.lapply_apply] using
    LinearMap.congr_fun hComp v

/-- The finite-particle vectors embed faithfully into the Hilbert space. -/
theorem single_mode_embed_injective : Function.Injective singleModeEmbed := by
  intro v w h
  apply Finsupp.ext
  intro n
  simpa only [single_mode_embed_coordinate] using congrArg (fun x : SingleModeHilbert => x n) h

/-- The core of finitely supported occupation amplitudes is dense. -/
theorem single_mode_embed_dense : DenseRange singleModeEmbed := by
  intro v
  have hT : HasSum (fun n : ℕ => lp.single 2 n (v n)) v :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v
  refine mem_closure_of_tendsto hT ?_
  filter_upwards with s
  exact ⟨∑ n ∈ s, Finsupp.single n (v n), by
    simp [singleModeEmbed, Finsupp.lsum_single]⟩

/-- Column of the field a+a† in the normalized occupation basis. -/
noncomputable def singleModeFieldColumn (n : ℕ) : ℕ →₀ ℂ :=
  Finsupp.single (n + 1) (sqrtC (n + 1)) + Finsupp.single (n - 1) (sqrtC n)

/-- The oscillator field on finitely supported occupation sequences. -/
noncomputable def singleModeField : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ (fun n => LinearMap.toSpanSingleton ℂ _ (singleModeFieldColumn n))

/-- Hilbert-valued field map on the dense embedded core. -/
noncomputable def singleModeHilbertField : singleModeEmbed.range →ₗ[ℂ] SingleModeHilbert :=
  (singleModeEmbed.comp singleModeField).comp
    (LinearEquiv.ofInjective singleModeEmbed single_mode_embed_injective).symm.toLinearMap

/-- The field on the dense core has no global bound in the Hilbert norm. -/
theorem single_mode_hilbert_field_unbounded :
    ¬ ∃ C : ℝ, ∀ v : ℕ →₀ ℂ, ‖singleModeEmbed (singleModeField v)‖ ≤
      C * ‖singleModeEmbed v‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C^2)
  let v : ℕ →₀ ℂ := Finsupp.single n 1
  have hNorm : ‖singleModeEmbed v‖ = 1 := by
    simp [v, singleModeEmbed, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hNext : singleModeEmbed (singleModeField v) (n + 1) = sqrtC (n + 1) := by
    have hne : n + 1 ≠ n - 1 := by omega
    simp [v, single_mode_embed_coordinate, singleModeField, singleModeFieldColumn,
      Finsupp.single_apply, hne, Ne.symm hne]
  have hBelow := lp.norm_apply_le_norm (p := 2) (by norm_num)
    (singleModeEmbed (singleModeField v)) (n + 1)
  rw [hNext] at hBelow
  have hSqrt : Real.sqrt ((n : ℝ) + 1) ≤ C := by
    simpa [sqrtC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hNorm] using hBelow.trans (hC v)
  have hPos : 0 ≤ C := (Real.sqrt_nonneg _).trans hSqrt
  have hSq := (sq_le_sq₀ (Real.sqrt_nonneg ((n : ℝ) + 1)) hPos).mpr hSqrt
  rw [Real.sq_sqrt (by positivity)] at hSq
  linarith

/-- The field column has no vacuum contribution below occupation zero. -/
theorem single_mode_field_column_zero_below (n : ℕ) :
    singleModeFieldColumn 0 0 = 0 := by
  simp [singleModeFieldColumn, Finsupp.single_apply, sqrtC]

end Coelestis.QuantumFieldTheory
