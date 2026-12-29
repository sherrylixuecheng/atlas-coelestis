import Coelestis.QuantumFieldTheory.WignerMassiveFiberGramParent
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# QF-02 · Local finite-dimensional fields for Gram-preserving unitaries

On a measurable set of finite measure, the truncated constant basis vectors
are L² sections. Their images determine a measurable field of linear maps.
Pointwise Gram identities make the field unitary almost everywhere.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

set_option maxHeartbeats 1000000 in
/-- A unitary of L² spaces that preserves pointwise Gram pairings acts
on a set of finite measure via a jointly measurable field of fiber unitaries. -/
theorem wigner_finite_fiber_field_of_ae_inner {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (hFin : μ s ≠ ∞)
    (U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 μ)
    (hGram : ∀ f g : Lp V 2 μ, ∀ᵐ p ∂μ, ⟪U f p, U g p⟫_ℂ = ⟪f p, g p⟫_ℂ) :
    ∃ D : X → V →ₗ[ℂ] W,
      Measurable (fun pv : X × V => D pv.1 pv.2) ∧
      (∀ᵐ p ∂μ, p ∈ s → ∃ u : V ≃ₗᵢ[ℂ] W, u.toLinearMap = D p) ∧
      ∀ f : Lp V 2 μ, ∀ᵐ p ∂μ, p ∈ s → U f p = D p (f p) := by
  classical
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let F (i : Fin (Module.finrank ℂ V)) : Lp V 2 μ :=
    (memLp_indicator_const 2 hs.nullMeasurableSet (b i) (Or.inr hFin)).toLp
      (s.indicator fun _ => b i)
  let G (j : Fin (Module.finrank ℂ W)) : Lp W 2 μ :=
    (memLp_indicator_const 2 hs.nullMeasurableSet (c j) (Or.inr hFin)).toLp
      (s.indicator fun _ => c j)
  have hF : ∀ᵐ p ∂μ, ∀ i, p ∈ s → F i p = b i := ae_all_iff.mpr fun i => by
    have h := (memLp_indicator_const 2 hs.nullMeasurableSet (b i) (Or.inr hFin)).coeFn_toLp
    exact h.mono fun p hp hps => hp.trans (indicator_of_mem hps _)
  have hG : ∀ᵐ p ∂μ, ∀ j, p ∈ s → G j p = c j := ae_all_iff.mpr fun j => by
    have h := (memLp_indicator_const 2 hs.nullMeasurableSet (c j) (Or.inr hFin)).coeFn_toLp
    exact h.mono fun p hp hps => hp.trans (indicator_of_mem hps _)
  let D (p : X) : V →ₗ[ℂ] W := b.constr ℂ fun i => U (F i) p
  have hBasis (p : X) (i : Fin (Module.finrank ℂ V)) : D p (b i) = U (F i) p :=
    b.constr_basis ℂ _ i
  have hSum (p : X) (v : V) : D p v = ∑ i, b.repr v i • U (F i) p := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul, hBasis]
  have hMeas : Measurable (fun pv : X × V => D pv.1 pv.2) := by
    simp only [hSum]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((continuous_apply i).comp b.continuous_coe_repr).measurable.comp measurable_snd).smul
      ((Lp.stronglyMeasurable (U (F i))).measurable.comp measurable_fst)
  have hDD : ∀ᵐ p ∂μ, p ∈ s → ∀ v w : V, ⟪D p v, D p w⟫_ℂ = ⟪v, w⟫_ℂ := by
    have hPair : ∀ᵐ p ∂μ, ∀ i j, ⟪U (F i) p, U (F j) p⟫_ℂ = ⟪F i p, F j p⟫_ℂ :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hGram (F i) (F j)
    filter_upwards [hPair, hF] with p hPair hpF hp v w
    have hBase (i j : Fin (Module.finrank ℂ V)) :
        ⟪U (F i) p, U (F j) p⟫_ℂ = ⟪b i, b j⟫_ℂ := by rw [hPair, hpF i hp, hpF j hp]
    rw [hSum, hSum]
    conv_rhs => rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hBase]
  have hEval (f : Lp V 2 μ) : ∀ᵐ p ∂μ, p ∈ s → U f p = D p (f p) := by
    have hPair : ∀ᵐ p ∂μ, ∀ i, ⟪U (F i) p, U f p⟫_ℂ = ⟪F i p, f p⟫_ℂ :=
      ae_all_iff.mpr fun i => hGram (F i) f
    filter_upwards [hF, hDD, hPair, hGram f f] with p hpF hpD hpPair hpSelf hp
    have hCross : ⟪D p (f p), U f p⟫_ℂ = ⟪f p, f p⟫_ℂ := by
      calc
        _ = ⟪∑ i, b.repr (f p) i • b i, f p⟫_ℂ := by
          rw [hSum]
          simp only [sum_inner, inner_smul_left, hpPair, fun i => hpF i hp]
        _ = _ := by rw [b.sum_repr]
    have hCross' : ⟪U f p, D p (f p)⟫_ℂ = ⟪f p, f p⟫_ℂ := by
      rw [← inner_conj_symm, hCross, inner_conj_symm]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simp only [inner_sub_left, inner_sub_right, hpSelf, hCross', hCross, hpD hp, sub_self]
  refine ⟨D, hMeas, ?_, hEval⟩
  have hPre : ∀ᵐ p ∂μ, ∀ j, p ∈ s → G j p = D p (U.symm (G j) p) :=
    ae_all_iff.mpr fun j => by simpa only [U.apply_symm_apply] using hEval (U.symm (G j))
  filter_upwards [hG, hDD, hPre] with p hpG hpD hpPre hp
  have hSurj : Function.Surjective (D p) := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    intro w _
    have hW : (∑ j, c.repr w j • c j) ∈ (D p).range :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨U.symm (G j) p,
        (hpPre j hp).symm.trans (hpG j hp)⟩
    simpa only [c.sum_repr] using hW
  exact ⟨LinearIsometryEquiv.ofSurjective ((D p).isometryOfInner (hpD hp)) hSurj, rfl⟩

end Coelestis.QuantumFieldTheory
