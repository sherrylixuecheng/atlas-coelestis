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
  sorry

/-- The finite-particle vectors embed faithfully into the Hilbert space. -/
theorem single_mode_embed_injective : Function.Injective singleModeEmbed := by
  sorry

/-- The core of finitely supported occupation amplitudes is dense. -/
theorem single_mode_embed_dense : DenseRange singleModeEmbed := by
  sorry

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
  sorry

/-- The field column has no vacuum contribution below occupation zero. -/
theorem single_mode_field_column_zero_below (n : ℕ) :
    singleModeFieldColumn 0 0 = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
