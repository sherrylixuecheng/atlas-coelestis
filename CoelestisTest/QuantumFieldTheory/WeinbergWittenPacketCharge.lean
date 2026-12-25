import Coelestis.QuantumFieldTheory.WeinbergWittenPacketCharge

/-!
# Tests for QF-22 · recovering a forward charge by localized packets

Packets are Dirac masses at the forward momentum `p = 0 ∈ ℝ` with radii `1/(n+1) → 0`; the
reduced current is the non-constant kernel `J(x) = 3 + x`, so every packet carries charge
`q = 3 ≠ 0`.

**Known answer.** `forward_value_of_localized_charge_packets` recovers `J 0 = 3`, i.e. the
packet charge fixes the forward value `3 + 0`.

**Witness.** Rank `r = 1`, helicity `m = 1`: the off-diagonal amplitude `A` is supported on the
positive circular component `a = (2)` (weight `+1 = m`), so axial covariance holds;
`component` reads that entry, which equals `J(p'ₙ) = 3 + 1/(n+1)` along `p'ₙ = 1/(n+1) → 0`. The theorem
gives `|1| ≤ 1`.

**Obstruction.** For helicity `m = 2` at rank `1`, no covariant amplitude family can carry the
nonzero charge.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory.WeinbergWittenPacketChargeTest

open Coelestis.QuantumFieldTheory

private lemma radii : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private lemma support (n : ℕ) :
    ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), dist x 0 < ((n : ℝ) + 1)⁻¹ := by
  rw [ae_iff, Measure.dirac_apply]
  simp; positivity

/-- The reduced current kernel `J(x) = 3 + x`. -/
private noncomputable def Jk (x : ℝ) : ℂ := 3 + x

private lemma Jk_cont : ContinuousAt Jk 0 :=
  (continuous_const.add Complex.continuous_ofReal).continuousAt

private lemma Jk_int (_n : ℕ) : Integrable Jk (Measure.dirac (0 : ℝ)) :=
  integrable_dirac (by simp)

private lemma charge (_n : ℕ) : ∫ x, Jk x ∂(Measure.dirac (0 : ℝ)) = 3 := by
  rw [integral_dirac]; simp [Jk]

/-- **Known answer.** The packet charge fixes the forward value: `J 0 = 3`. -/
example : Jk 0 = 3 :=
  forward_value_of_localized_charge_packets (fun _ => Measure.dirac (0 : ℝ))
    (fun _ => inferInstance) 0 (fun n => ((n : ℝ) + 1)⁻¹) radii support
    Jk Jk_cont Jk_int 3 charge

/-- The positive circular index of a rank-one tensor. -/
private def plusIdx : Fin 1 → Fin 4 := fun _ => 2

private lemma weight_plus : axialTensorWeight plusIdx = 1 := by
  simp [axialTensorWeight, plusIdx]

/-- Off-diagonal amplitude supported on the helicity-`+1` component. -/
private noncomputable def amp (n : ℕ) : (Fin 1 → Fin 4) → ℂ :=
  fun a => if a = plusIdx then Jk ((n : ℝ) + 1)⁻¹ else 0

private lemma amp_cov (n : ℕ) (θ : ℝ) (a : Fin 1 → Fin 4) :
    axialRotationPhase 1 θ * amp n a =
      axialRotationPhase (axialTensorWeight a) θ * amp n a := by
  by_cases ha : a = plusIdx
  · subst ha; rw [weight_plus]
  · simp [amp, ha]

/-- **Witness.** All hypotheses of `weinberg_witten_localized_packet_bound` hold at rank `1` and
helicity `1`. -/
example : |(1 : ℤ)| ≤ ((1 : ℕ) : ℤ) :=
  weinberg_witten_localized_packet_bound (r := 1) 1 (fun _ => Measure.dirac (0 : ℝ))
    (fun _ => inferInstance) 0 (fun n => ((n : ℝ) + 1)⁻¹) radii support
    Jk Jk_cont Jk_int 3 (by norm_num) charge (fun n => ((n : ℝ) + 1)⁻¹) radii amp
    (fun _ => LinearMap.proj plusIdx) amp_cov (fun _ => by simp [amp])

/-- **Obstruction.** A helicity-`2` amplitude cannot carry the nonzero packet charge at rank `1`. -/
example : ¬ ∃ (A : ℕ → (Fin 1 → Fin 4) → ℂ)
      (component : ℕ → (((Fin 1 → Fin 4) → ℂ) →ₗ[ℂ] ℂ)),
      (∀ n θ a, axialRotationPhase 2 θ * A n a =
        axialRotationPhase (axialTensorWeight a) θ * A n a) ∧
      (∀ n, component n (A n) = Jk ((n : ℝ) + 1)⁻¹) := by
  rintro ⟨A, component, hCov, hOff⟩
  have h := weinberg_witten_localized_packet_bound (r := 1) 2 (fun _ => Measure.dirac (0 : ℝ))
    (fun _ => inferInstance) 0 (fun n => ((n : ℝ) + 1)⁻¹) radii support
    Jk Jk_cont Jk_int 3 (by norm_num) charge (fun n => ((n : ℝ) + 1)⁻¹) radii A component
    hCov hOff
  norm_num at h

end Coelestis.QuantumFieldTheory.WeinbergWittenPacketChargeTest

/-! # QF-98 tests for the operator-covariance derivation

Non-vacuity: the trivial representation on `ℂ` (identity rotation, identity rank-0 current,
helicity zero) satisfies the operator law and both helicity-phase hypotheses together, and the
derived covariance applies. Known answer: a single negative circular slot has weight `-1`, so a
rank-1 component of weight `-1` couples only to `m = -1`.
-/

namespace Coelestis.QuantumFieldTheory.Test

open Coelestis.QuantumFieldTheory
open scoped InnerProductSpace

example (θ : ℝ) (a : Fin 0 → Fin 4) :
    axialRotationPhase 0 θ * ⟪(1 : ℂ), (ContinuousLinearMap.id ℂ ℂ) 1⟫_ℂ =
      axialRotationPhase (axialTensorWeight a) θ *
        ⟪(1 : ℂ), (ContinuousLinearMap.id ℂ ℂ) 1⟫_ℂ :=
  axial_amplitude_covariance_of_operator 0 (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => ContinuousLinearMap.id ℂ ℂ) 1 1
    (fun _ _ _ => by simp [axialRotationPhase, axialTensorWeight]; rfl)
    (fun _ => by simp [axialRotationPhase])
    (fun _ => by simp [axialRotationPhase]) θ a

example : axialTensorWeight (fun _ : Fin 1 => (3 : Fin 4)) = -1 := by
  simp [axialTensorWeight]

end Coelestis.QuantumFieldTheory.Test
