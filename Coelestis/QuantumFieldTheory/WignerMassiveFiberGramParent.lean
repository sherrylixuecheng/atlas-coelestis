import Coelestis.QuantumFieldTheory.WignerMassiveEquivalenceParent

/-!
# QF-02 · Pointwise Gram equality for massive translation intertwiners

The spatial characters separate integrable densities of pairs of shell
vectors. A unitary intertwiner at a common mass therefore preserves the
pointwise Gram pairing almost everywhere.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3

set_option maxHeartbeats 2400000 in
/-- Intertwining the pure translations at one mass forces equality of the
pointwise inner products of every pair of shell vectors and their images. -/
theorem wigner_massive_translation_intertwiner_ae_inner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (m : ℝ)
    (T : A → (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : A → (Lp W 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m)))
    (hT : ∀ a f, ⇑(T a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (hS : ∀ a f, ⇑(S a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m))
    (hU : ∀ a f, U (T a f) = S a (U f))
    (f g : Lp V 2 (wignerMassiveMeasure m)) :
    ∀ᵐ p ∂wignerMassiveMeasure m, ⟪U f p, U g p⟫_ℂ = ⟪f p, g p⟫_ℂ := by
  let μ := wignerMassiveMeasure m
  let _ : SigmaFinite μ := by unfold μ wignerMassiveMeasure; infer_instance
  let F (p : V3) := ⟪U f p, U g p⟫_ℂ - ⟪f p, g p⟫_ℂ
  have hF : Integrable F μ := (L2.integrable_inner (U f) (U g)).sub (L2.integrable_inner f g)
  have hZero : F =ᵐ[μ] 0 := wigner_fourier_density_unique hF fun t => by
    let a : A := ⟨Sum.elim (fun _ => 0) ![-t 1, -t 2, -t 0]⟩
    let χ (p : V3) := Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I)
    have hPhase (p : V3) : wignerTranslationPhase (wignerMassivePhasePairing m) a p = χ p := by
      have hPair : wignerMassivePhasePairing m a p = ⟪p, t⟫_ℝ := by
        rw [wignerMassivePhasePairing, minkowskiProduct_toCoord]
        simp [a, wignerMassiveMomentum, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
        ring
      simp only [wignerTranslationPhase, hPair, χ]
    have hProd₁ : (fun p => ⟪U f p, S a (U g) p⟫_ℂ) =ᵐ[μ] fun p => ⟪U f p, U g p⟫_ℂ * χ p := by
      filter_upwards [hS a (U g)] with p hp
      rw [hp, hPhase, inner_smul_right, mul_comm]
    have hProd₂ : (fun p => ⟪f p, T a g p⟫_ℂ) =ᵐ[μ] fun p => ⟪f p, g p⟫_ℂ * χ p := by
      filter_upwards [hT a g] with p hp
      rw [hp, hPhase, inner_smul_right, mul_comm]
    change (∫ p, F p * χ p ∂μ) = 0
    have hDiff : (fun p => F p * χ p) =ᵐ[μ]
        fun p => ⟪U f p, S a (U g) p⟫_ℂ - ⟪f p, T a g p⟫_ℂ := by
      filter_upwards [hProd₁, hProd₂] with p hp₁ hp₂
      change (⟪U f p, U g p⟫_ℂ - ⟪f p, g p⟫_ℂ) * χ p = _
      rw [sub_mul, ← hp₁, ← hp₂]
    rw [integral_congr_ae hDiff]
    rw [integral_sub (L2.integrable_inner (U f) (S a (U g))) (L2.integrable_inner f (T a g))]
    have hMatrix : ⟪U f, S a (U g)⟫_ℂ = ⟪f, T a g⟫_ℂ := by
      rw [← hU a g, U.inner_map_map]
    exact sub_eq_zero.mpr ((L2.inner_def (U f) (S a (U g))).symm.trans
      (hMatrix.trans (L2.inner_def f (T a g))))
  filter_upwards [hZero] with p hp
  change ⟪U f p, U g p⟫_ℂ - ⟪f p, g p⟫_ℂ = 0 at hp
  exact sub_eq_zero.mp hp

end Coelestis.QuantumFieldTheory
