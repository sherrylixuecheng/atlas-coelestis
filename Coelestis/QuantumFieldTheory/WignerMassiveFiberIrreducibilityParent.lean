import Coelestis.QuantumFieldTheory.WignerLittleGroupHaarParent
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# QF-02 · Irreducibility on the future massive shell with an SU(2) fiber

The stabilizer of a fixed chart point is the conjugate by its standard
boost of the rest copy of SU(2). Its left action changes the output fiber
without moving the inverse-displaced momentum argument. The spectral
projection result, two Haar–Fubini arguments and irreducibility of the
rest fiber then exclude nontrivial closed invariant subspaces.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Matrix MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

open private massiveMomentum_zero massiveMomentum_chart
  from Coelestis.QuantumFieldTheory.WignerMassiveShellParent

private theorem littleSpin_closed :
    IsClosed ((specialUnitaryGroup (Fin 2) ℂ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) :
      Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hSet : (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      (unitary (Matrix (Fin 2) (Fin 2) ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
        {u : Matrix (Fin 2) (Fin 2) ℂ | u.det = 1} := by
    ext u
    exact mem_specialUnitaryGroup_iff
  rw [hSet]
  exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)

private theorem littleSpin_topologicalGroup : IsTopologicalGroup SU2 where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    exact (continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact continuous_subtypeVal.star

private theorem littleSpin_secondCountable : SecondCountableTopology SU2 := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Topology.IsEmbedding.subtypeVal (p := fun u : Matrix (Fin 2) (Fin 2) ℂ =>
    u ∈ specialUnitaryGroup (Fin 2) ℂ)).secondCountableTopology

set_option maxHeartbeats 1300000 in
private theorem massive_fiber_one_orbit_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [SecondCountableTopology Spin]
    [MeasurableSpace SU2] [BorelSpace SU2] [SecondCountableTopology SU2]
    [MulAction Spin V3] {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
    (hInclude : ∀ h : MulAction.stabilizer Spin (0 : V3), (includeSpin h).val = h.val.val)
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (hIrred : wignerFiberIrreducible ρ)
    (ν : Measure Spin) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (η : Measure SU2) [SigmaFinite η] [η.IsOpenPosMeasure]
    (p₀ : V3) (q : V3 → V)
    (hFG : Measurable (fun g : Spin =>
      wignerInducedMap (0 : V3) b hBoost (ρ.comp includeSpin) g q p₀))
    (u : V) (hu : u ≠ 0)
    (hAt : ∀ᵐ g ∂ν, ⟪u, wignerInducedMap (0 : V3) b hBoost (ρ.comp includeSpin) g q p₀⟫_ℂ = 0) :
    ∀ᵐ g ∂ν, q (g • p₀) = 0 := by
  let fiber := ρ.comp includeSpin
  let F (g : Spin) (p : V3) := wignerInducedMap (0 : V3) b hBoost fiber g q p
  let lift (k : SU2) : Spin := ⟨k.val, (mem_specialUnitaryGroup_iff.mp k.property).2⟩
  let j (k : SU2) : Spin := b p₀ * lift k * (b p₀)⁻¹
  have hLift : Continuous lift := continuous_subtypeVal.subtype_mk _
  have hjCont : Continuous j := (continuous_const.mul hLift).mul continuous_const
  have hRestFix (k : SU2) : lift k • (0 : V3) = 0 := by
    have hFix := (massive_rest_spin_stabilizer_iff m hm (lift k)).mpr k.property
    rw [← massiveMomentum_zero hm] at hFix
    rw [hOrbit]
    change (WithLp.toLp 2 fun q : Fin 3 =>
      (Lorentz.SL2C.toLorentzGroup (lift k) • wignerMassiveMomentum m 0)
        (weinbergWittenSpinIndices q.succ) : V3) = 0
    change Lorentz.SL2C.toLorentzGroup (lift k) • wignerMassiveMomentum m 0 =
      wignerMassiveMomentum m 0 at hFix
    rw [hFix]
    exact massiveMomentum_chart m 0
  have hpRest : (b p₀)⁻¹ • p₀ = (0 : V3) := by
    calc
      _ = (b p₀)⁻¹ • (b p₀ • (0 : V3)) := congrArg _ (hBoost p₀).symm
      _ = 0 := inv_smul_smul _ _
  have hjFix (k : SU2) : j k • p₀ = p₀ := by
    dsimp only [j]
    rw [mul_smul, mul_smul, hpRest, hRestFix, hBoost]
  have hjInvFix (k : SU2) : (j k)⁻¹ • p₀ = p₀ :=
    inv_smul_eq_iff.mpr (hjFix k).symm
  have hCocLift (k : SU2) :
      includeSpin (wignerOrbitCocycle (0 : V3) b hBoost (j k) p₀) = k := by
    apply Subtype.ext
    rw [hInclude]
    change (((b (j k • p₀))⁻¹ * j k) * b p₀ : Spin).val = k.val
    rw [hjFix]
    have hG : (b p₀)⁻¹ * j k * b p₀ = lift k := by dsimp only [j]; group
    rw [hG]
  have hPoint (k : SU2) (w : V3 → V) :
      wignerInducedMap (0 : V3) b hBoost fiber (j k) w p₀ = ρ k (w p₀) := by
    change ρ (includeSpin (wignerOrbitCocycle (0 : V3) b hBoost (j k) ((j k)⁻¹ • p₀)))
      (w ((j k)⁻¹ • p₀)) = _
    rw [hjInvFix, hCocLift]
  have hTranslate (k : SU2) (g : Spin) : F (j k * g) p₀ = ρ k (F g p₀) := by
    change (wignerInducedMap (0 : V3) b hBoost fiber (j k * g)) q p₀ = _
    rw [wigner_induced_map_mul, mul_apply_eq_comp, hPoint]
  have hAtZero : (fun g : Spin => F g p₀) =ᵐ[ν] 0 := wigner_ae_vector_zero_of_haar_stabilizer_coefficients
    ν η ρ hFiberContinuous hIrred j hjCont.measurable (fun g => F g p₀) hFG hTranslate u hu hAt
  have hSource : ∀ᵐ g ∂ν, q (g⁻¹ • p₀) = 0 := by
    filter_upwards [hAtZero] with g hg
    let k := wignerOrbitCocycle (0 : V3) b hBoost g (g⁻¹ • p₀)
    change fiber k (q (g⁻¹ • p₀)) = 0 at hg
    exact (fiber k).injective (hg.trans (map_zero (fiber k)).symm)
  have hSource' : ∀ᵐ g ∂ν, q (g • p₀) = 0 := by
    simpa only [inv_inv] using (quasiMeasurePreserving_inv ν).ae hSource
  exact hSource'

set_option maxHeartbeats 1000000 in
private theorem massive_fiber_joint_measurable {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [SecondCountableTopology Spin]
    [MeasurableSpace SU2] [BorelSpace SU2] [SecondCountableTopology SU2]
    [MulAction Spin V3]
    (hAction : Measurable (fun z : Spin × V3 => z.1 • z.2))
    (b : V3 → Spin) (hb : Continuous b) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
    (hInclude : ∀ h : MulAction.stabilizer Spin (0 : V3), (includeSpin h).val = h.val.val)
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (q : V3 → V) (hF : Measurable q) :
    Measurable (fun z : Spin × V3 =>
      wignerInducedMap (0 : V3) b hBoost (ρ.comp includeSpin) z.1 q z.2) := by
  have hArg : Measurable (fun z : Spin × V3 => z.1⁻¹ • z.2) :=
    hAction.comp (measurable_fst.inv.prodMk measurable_snd)
  have hCoc := wigner_orbit_cocycle_measurable (0 : V3) b hBoost hb.measurable hAction
  let Stab := {g : Spin // g ∈ MulAction.stabilizer Spin (0 : V3)}
  let _ : TopologicalSpace (MulAction.stabilizer Spin (0 : V3)) :=
    inferInstanceAs (TopologicalSpace Stab)
  let _ : BorelSpace (MulAction.stabilizer Spin (0 : V3)) := inferInstanceAs (BorelSpace Stab)
  have hInc : Measurable includeSpin := by
    have hVal : Continuous (fun g : Stab => (g.val.val : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    apply Continuous.measurable
    apply continuous_induced_rng.mpr
    exact hVal.congr fun g => (hInclude g).symm
  have hEval := (wigner_fiber_evaluation_continuous (⇑ρ) hFiberContinuous).measurable
  exact hEval.comp ((hInc.comp (hCoc.comp (measurable_fst.prodMk hArg))).prodMk (hF.comp hArg))

private theorem exists_nonzero_observer_for_ae_coefficients {G X V : Type*}
    [MeasurableSpace G] [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ν : Measure G) [SigmaFinite ν] (μ : Measure X) [SigmaFinite μ]
    (u : X → V) (F : G → X → V)
    (hu : ¬ (u =ᵐ[μ] 0))
    (hJoint : MeasurableSet {z : G × X | ⟪u z.2, F z.1 z.2⟫_ℂ = 0})
    (hShift : ∀ g : G, ∀ᵐ p ∂μ, ⟪u p, F g p⟫_ℂ = 0) :
    ∃ p₀ : X, u p₀ ≠ 0 ∧ ∀ᵐ g ∂ν, ⟪u p₀, F g p₀⟫_ℂ = 0 := by
  have hSwap := (Measure.ae_ae_comm (μ := ν) (ν := μ) hJoint).mp (Eventually.of_forall hShift)
  by_contra H
  apply hu
  filter_upwards [hSwap] with p hp
  by_contra hn
  exact H ⟨p, hn, hp⟩

set_option maxHeartbeats 700000 in
private theorem massive_fiber_zero_of_disjoint_orbit {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [SecondCountableTopology Spin]
    [MeasurableSpace SU2] [BorelSpace SU2] [SecondCountableTopology SU2]
    [MulAction Spin V3] {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : Continuous b) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
    (hInclude : ∀ h : MulAction.stabilizer Spin (0 : V3), (includeSpin h).val = h.val.val)
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (hIrred : wignerFiberIrreducible ρ)
    (μ : Measure V3) [SigmaFinite μ]
    (hPreserve : ∀ g : Spin, MeasurePreserving (fun p : V3 => g • p) μ μ)
    (ν : Measure Spin) [SigmaFinite ν] [ν.IsMulLeftInvariant] [NeZero ν]
    (η : Measure SU2) [SigmaFinite η] [η.IsOpenPosMeasure]
    (f h : V3 → V) (hF : Measurable f) (hH : Measurable h) (hh0 : ¬ (h =ᵐ[μ] 0))
    (hShift : ∀ g : Spin, ∀ᵐ p ∂μ,
      ⟪h p, wignerInducedMap (0 : V3) b hBoost (ρ.comp includeSpin) g f p⟫_ℂ = 0) :
    f =ᵐ[μ] 0 := by
  let fiber := ρ.comp includeSpin
  let F (g : Spin) (p : V3) := wignerInducedMap (0 : V3) b hBoost fiber g f p
  have hActionEq : (fun z : Spin × V3 => z.1 • z.2) =
      (fun z : Spin × V3 => wignerMassiveSpatialAction m z.1 z.2) :=
    funext fun z => hOrbit z.1 z.2
  have hAction : Measurable (fun z : Spin × V3 => z.1 • z.2) :=
    Eq.mpr (congrArg (fun q : Spin × V3 → V3 => Measurable q) hActionEq)
      (wigner_massive_spin_action_continuous m).measurable
  have hFJoint : Measurable (fun z : Spin × V3 => F z.1 z.2) :=
    massive_fiber_joint_measurable hAction b hb hBoost includeSpin hInclude ρ
      hFiberContinuous f hF
  have hJoint : MeasurableSet {z : Spin × V3 | ⟪h z.2, F z.1 z.2⟫_ℂ = 0} :=
    measurableSet_eq_fun ((hH.comp measurable_snd).inner hFJoint) measurable_const
  obtain ⟨p₀, hp₀, hAt⟩ :=
    exists_nonzero_observer_for_ae_coefficients ν μ h F hh0 hJoint hShift
  have hPair : Measurable (fun g : Spin => (g, p₀)) :=
    measurable_id.prodMk measurable_const
  have hComp := Measurable.comp hFJoint hPair
  have hFG : Measurable (fun g : Spin => F g p₀) := hComp
  have hSource' := massive_fiber_one_orbit_zero hm hOrbit b hBoost includeSpin hInclude ρ
    hFiberContinuous hIrred ν η p₀ f hFG (h p₀) hp₀ hAt
  have hpRest : (b p₀)⁻¹ • p₀ = (0 : V3) := by
    calc
      _ = (b p₀)⁻¹ • (b p₀ • (0 : V3)) := congrArg _ (hBoost p₀).symm
      _ = 0 := inv_smul_smul _ _
  have hReach (p : V3) : ∃ k : Spin, k • p₀ = p := by
    use b p * (b p₀)⁻¹
    rw [mul_smul, hpRest, hBoost]
  have hfAE : f =ᵐ[μ] 0 := wigner_transitive_orbit_full_measure ν μ hAction
    hPreserve p₀ hReach {p | f p = 0} (measurableSet_eq_fun hF measurable_const) hSource'
  exact hfAE

set_option maxHeartbeats 1600000 in
/-- The actual massive Wigner formula induced from a strongly continuous
irreducible SU(2) action has only trivial closed invariant subspaces. -/
theorem wigner_massive_fiber_closed_submodule_irreducible {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    [DistribMulAction Spin A] [MulAction Spin V3] {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : Continuous b) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
    (hInclude : ∀ h : MulAction.stabilizer Spin (0 : V3), (includeSpin h).val = h.val.val)
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (hIrred : wignerFiberIrreducible ρ)
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost
          (ρ.comp includeSpin) k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp V 2 (wignerMassiveMeasure m)))
    (hClosed : IsClosed (P : Set (Lp V 2 (wignerMassiveMeasure m))))
    (hInvariant : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)), f ∈ P → W k f ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  let μ := wignerMassiveMeasure m
  let _ : SigmaFinite μ := by unfold μ wignerMassiveMeasure; infer_instance
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  let _ : LocallyCompactSpace Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  let _ : SecondCountableTopology SU2 := littleSpin_secondCountable
  let _ : LocallyCompactSpace SU2 := littleSpin_closed.locallyCompactSpace
  let _ : IsTopologicalGroup SU2 := littleSpin_topologicalGroup
  let ν : Measure Spin := Measure.haar
  let η : Measure SU2 := Measure.haar
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  let _ : ν.IsMulLeftInvariant := by unfold ν; infer_instance
  let _ : NeZero ν := by unfold ν; infer_instance
  let _ : SigmaFinite η := by unfold η; infer_instance
  let _ : η.IsOpenPosMeasure := by unfold η; infer_instance
  have hPreserve (g : Spin) : MeasurePreserving (fun p : V3 => g • p) μ μ := by
    exact Eq.mpr (congrArg (fun q : V3 → V3 => MeasurePreserving q μ μ)
      (funext (hOrbit g))) (wigner_massive_measure_preserved hm g)
  have hDouble : Pᗮᗮ = P :=
    P.orthogonal_orthogonal_eq_closure.trans hClosed.submodule_topologicalClosure_eq
  by_cases hP : P = ⊥
  · exact Or.inl hP
  right
  suffices hg : Pᗮ = ⊥ by
    rw [← hDouble, hg, Submodule.bot_orthogonal_eq_top]
  obtain ⟨f, hfP, hf0⟩ := P.ne_bot_iff.mp hP
  apply Pᗮ.eq_bot_iff.mpr
  intro h hhP
  by_contra hh0
  let fiber := ρ.comp includeSpin
  let F (g : Spin) (p : V3) := wignerInducedMap (0 : V3) b hBoost fiber g (⇑f) p
  have hOrth := (wigner_massive_translation_spectral_projections m b hBoost fiber W hFormula P
    hClosed (fun a => hInvariant (SemidirectProduct.inl (Multiplicative.ofAdd a)))).1
  have hShift (g : Spin) : ∀ᵐ p ∂μ, ⟪h p, F g p⟫_ℂ = 0 := by
    let k : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin := SemidirectProduct.inr g
    have hW : ⇑(W k f) =ᵐ[μ] F g := by
      refine (hFormula k f).trans (ae_of_all μ fun p => ?_)
      change wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost
        fiber 0 g (⇑f) p = _
      have hPhase : wignerTranslationPhase (wignerMassivePhasePairing m) 0 p = 1 := by
        unfold wignerTranslationPhase wignerMassivePhasePairing
        have hPair : ⟪(0 : A), wignerMassiveMomentum m p⟫ₘ = 0 := by
          rw [map_zero] <;> rfl
        rw [hPair, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [wignerPoincareMap, hPhase, one_smul]
    filter_upwards [hOrth (W k f) (hInvariant k f hfP) h hhP, hW] with p hp hWp
    rwa [hWp] at hp
  have hNonzero : ¬ ((⇑h : V3 → V) =ᵐ[μ] 0) := fun hz =>
    hh0 (Lp.ext (hz.trans (Lp.coeFn_zero V 2 μ).symm))
  have hfMeas := (Lp.stronglyMeasurable f).measurable
  have hhMeas := (Lp.stronglyMeasurable h).measurable
  have hfAE := massive_fiber_zero_of_disjoint_orbit hm hOrbit b hb hBoost includeSpin
    hInclude ρ hFiberContinuous hIrred μ hPreserve ν η (⇑f) (⇑h) hfMeas hhMeas hNonzero hShift
  exact hf0 (Lp.ext (hfAE.trans (Lp.coeFn_zero V 2 μ).symm))

end Coelestis.QuantumFieldTheory
