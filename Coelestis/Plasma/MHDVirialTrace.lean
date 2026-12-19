import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Nonconfinement from the scalar MHD virial identity (PL-32)

In three spatial dimensions the trace of the magnetostatic stress
(p + |B|²/(2μ))Id − B⊗B/μ is 3p + |B|²/(2μ). Given zero integrated trace,
as follows from a vanishing boundary virial for solenoidal stress, the
nonnegative pressure and magnetic terms vanish almost everywhere. The
boundary virial identity and its passage to an unbounded domain are
assumptions of this implication.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace Coelestis.Plasma

/-- The isotropic magnetostatic stress in Cartesian coordinates. -/
noncomputable def mhdStress (μ p : ℝ) (B : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then p + (∑ k, B k ^ 2) / (2 * μ) else 0) - B i * B j / μ

/-- The trace of the three-dimensional stress. -/
theorem mhdStress_trace (μ p : ℝ) (B : Fin 3 → ℝ) (hμ : 0 < μ) :
    (∑ i, mhdStress μ p B i i) = 3 * p + (∑ i, B i ^ 2) / (2 * μ) := by
  simp only [mhdStress, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← pow_two, ← Finset.sum_div]
  field_simp [hμ.ne']
  ring

/-- A zero virial boundary term rules out nonzero nonnegative pressure and
magnetic field, provided the integrated trace identity holds. -/
theorem mhd_ae_zero_of_zero_virial {X : Type*} [MeasurableSpace X]
    (volume : Measure X) (μ : ℝ) (p : X → ℝ) (B : X → Fin 3 → ℝ)
    (hμ : 0 < μ) (hp : 0 ≤ᵐ[volume] p)
    (hIntegrable : Integrable (fun x ↦ ∑ i, mhdStress μ (p x) (B x) i i) volume)
    (hVirial : (∫ x, ∑ i, mhdStress μ (p x) (B x) i i ∂volume) = 0) :
    ∀ᵐ x ∂volume, p x = 0 ∧ ∀ i, B x i = 0 := by
  have hPos : 0 ≤ᵐ[volume] (fun x ↦ ∑ i, mhdStress μ (p x) (B x) i i) := by
    filter_upwards [hp] with x hx
    change 0 ≤ ∑ i, mhdStress μ (p x) (B x) i i
    rw [mhdStress_trace μ (p x) (B x) hμ]
    exact add_nonneg (mul_nonneg (by norm_num) hx)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have hZero := (integral_eq_zero_iff_of_nonneg_ae hPos hIntegrable).mp hVirial
  filter_upwards [hp, hZero] with x hx ht
  change (∑ i, mhdStress μ (p x) (B x) i i) = 0 at ht
  rw [mhdStress_trace μ (p x) (B x) hμ] at ht
  have hMagNonneg : 0 ≤ ∑ i, B x i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMagTermNonneg : 0 ≤ (∑ i, B x i ^ 2) / (2 * μ) :=
    div_nonneg hMagNonneg (by positivity)
  change 0 ≤ p x at hx
  have hpZero : p x = 0 := by linarith
  have hsum : (∑ i, B x i ^ 2) = 0 := by
    rw [hpZero, mul_zero, zero_add] at ht
    exact (div_eq_zero_iff.mp ht).resolve_right (by positivity)
  exact ⟨hpZero, fun i ↦ (sq_eq_zero_iff).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i))⟩

end Coelestis.Plasma
