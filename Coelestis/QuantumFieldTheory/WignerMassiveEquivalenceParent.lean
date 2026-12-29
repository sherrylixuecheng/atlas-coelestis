import Coelestis.QuantumFieldTheory.WignerMassiveMassEquivalenceParent

/-!
# QF-02 · Unitary equivalence of future massive induced representations

Genuinely different positive masses already give inequivalent representations
on the translation subgroup. At one positive mass, an intertwiner of the
rest fiber actions lifts pointwise to a unitary intertwiner of the
inhomogeneous Wigner actions constructed with the same orbit section.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory MatrixGroups Lorentz
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)

/-- Distinct positive masses give inequivalent Wigner representations.
The two spatial chart actions and little-group fibers may differ. -/
theorem wigner_massive_representations_inequivalent_of_mass_ne {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [DistribMulAction Spin A] {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n)
    [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure n) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n)))
    (hT : ∃ orbit : MulAction Spin V3,
      letI := orbit
      ∃ (b : V3 → Spin) (hb : ∀ p : V3, b p • (0 : V3) = p)
        (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V)),
        ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
          ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
            (wignerMassivePhasePairing m) (0 : V3) b hb ρ k.left.toAdd k.right (⇑f))
    (hS : ∃ orbit : MulAction Spin V3,
      letI := orbit
      ∃ (b : V3 → Spin) (hb : ∀ p : V3, b p • (0 : V3) = p)
        (ρ : MulAction.stabilizer Spin (0 : V3) →* (W ≃ₗᵢ[ℂ] W)),
        ∀ k (f : Lp W 2 (wignerMassiveMeasure n)),
          ⇑(S k f) =ᵐ[wignerMassiveMeasure n] wignerPoincareMap
            (wignerMassivePhasePairing n) (0 : V3) b hb ρ k.left.toAdd k.right (⇑f)) :
    ¬ ∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n),
      ∀ k f, U (T k f) = S k (U f) := by
  rintro ⟨U, hU⟩
  let pure (a : A) : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
    SemidirectProduct.inl (Multiplicative.ofAdd a)
  have hT' : ∀ a f, ⇑(T (pure a) f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p := by
    obtain ⟨orbit, b, hb, ρ, hFormula⟩ := hT
    let _ : MulAction Spin V3 := orbit
    exact wigner_massive_pure_translation_phase m b hb ρ T hFormula
  have hS' : ∀ a f, ⇑(S (pure a) f) =ᵐ[wignerMassiveMeasure n]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing n) a p • f p := by
    obtain ⟨orbit, b, hb, ρ, hFormula⟩ := hS
    let _ : MulAction Spin V3 := orbit
    exact wigner_massive_pure_translation_phase n b hb ρ S hFormula
  exact hmn (wigner_massive_mass_eq_of_translation_intertwiner hm hn
    (fun a => T (pure a)) (fun a => S (pure a)) hT' hS' U (fun a => hU (pure a)))

private theorem exists_fiberwise_lp_unitary {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (μ : Measure X) (u : V ≃ₗᵢ[ℂ] W) :
    ∃ U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 μ, ∀ f : Lp V 2 μ, ⇑(U f) =ᵐ[μ] fun p => u (f p) := by
  let L : V →L[ℂ] W := u.toContinuousLinearEquiv.toContinuousLinearMap
  let R : W →L[ℂ] V := u.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F : Lp V 2 μ →ₗ[ℂ] Lp W 2 μ := L.compLpₗ 2 μ
  have hF (f : Lp V 2 μ) : ⇑(F f) =ᵐ[μ] fun p => u (f p) := L.coeFn_compLp' f
  have hR (f : Lp W 2 μ) : ⇑(R.compLp f) =ᵐ[μ] fun p => u.symm (f p) := R.coeFn_compLp' f
  have hNorm (f : Lp V 2 μ) : ‖F f‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (F f)) (Lp.aestronglyMeasurable f)
    exact (hF f).mono fun p hp => by rw [hp, u.norm_map]
  let J : Lp V 2 μ →ₗᵢ[ℂ] Lp W 2 μ := ⟨F, hNorm⟩
  have hSurj : Function.Surjective J := by
    intro f
    refine ⟨R.compLp f, Lp.ext ?_⟩
    filter_upwards [hF (R.compLp f), hR f] with p hp hRp
    change F (R.compLp f) p = f p
    rw [hp, hRp, u.apply_symm_apply]
  exact ⟨LinearIsometryEquiv.ofSurjective J hSurj, hF⟩

set_option maxHeartbeats 800000 in
/-- An equivalence of the two rest little-group actions, at one positive mass
and a common orbit section, induces a unitary equivalence of the corresponding
spin Poincaré representations. -/
theorem wigner_same_mass_of_fiber_equivalence {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [DistribMulAction Spin A] [MulAction Spin V3] {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : ∀ p : V3, b p • (0 : V3) = p)
    (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V))
    (σ : MulAction.stabilizer Spin (0 : V3) →* (W ≃ₗᵢ[ℂ] W))
    (u : V ≃ₗᵢ[ℂ] W)
    (hu : ∀ (k : MulAction.stabilizer Spin (0 : V3)) (v : V), u (ρ k v) = σ k (u v))
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m)))
    (hT : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hb ρ k.left.toAdd k.right (⇑f))
    (hS : ∀ k (f : Lp W 2 (wignerMassiveMeasure m)),
      ⇑(S k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hb σ k.left.toAdd k.right (⇑f)) :
    ∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m),
      (∀ f : Lp V 2 (wignerMassiveMeasure m), ⇑(U f) =ᵐ[wignerMassiveMeasure m] fun p => u (f p)) ∧
      ∀ k f, U (T k f) = S k (U f) := by
  let μ := wignerMassiveMeasure m
  obtain ⟨U, hU⟩ := exists_fiberwise_lp_unitary μ u
  refine ⟨U, hU, fun k f => Lp.ext ?_⟩
  have hShift : MeasurePreserving (fun p : V3 => k.right⁻¹ • p) μ μ :=
    Eq.mpr (congrArg (fun q : V3 → V3 => MeasurePreserving q μ μ)
        (funext (hOrbit k.right⁻¹))) (wigner_massive_measure_preserved hm k.right⁻¹)
  have hPull := hShift.quasiMeasurePreserving.ae_eq_comp (hU f)
  filter_upwards [hU (T k f), hT k f, hS k (U f), hPull] with p hUp hTp hSp hPhi
  rw [hUp, hTp, hSp]
  change u (wignerTranslationPhase (wignerMassivePhasePairing m) k.left.toAdd p •
    ρ (wignerOrbitCocycle (0 : V3) b hb k.right (k.right⁻¹ • p)) (f (k.right⁻¹ • p))) =
      wignerTranslationPhase (wignerMassivePhasePairing m) k.left.toAdd p •
        σ (wignerOrbitCocycle (0 : V3) b hb k.right (k.right⁻¹ • p)) (U f (k.right⁻¹ • p))
  change U f (k.right⁻¹ • p) = u (f (k.right⁻¹ • p)) at hPhi
  rw [map_smul, hu, ← hPhi]

end Coelestis.QuantumFieldTheory
