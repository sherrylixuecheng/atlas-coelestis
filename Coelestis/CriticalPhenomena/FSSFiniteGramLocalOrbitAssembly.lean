import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Identification of rotation-invariant vector-spin laws by local Gram laws

On each finite set of sites, the Gram matrix separates full orthogonal orbits. A Haar-averaged
test function therefore factors continuously through the Gram image. Thus the joint law of
all inner products on each finite set of sites determines the rotation-invariant law.

The hypotheses describe a compact group covering the full orthogonal group on the real
single-spin space and its action on the unit sphere. For periodic FSS limits, equality of the
local Gram laws across subsequences remains a model-specific input.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Equal Gram matrices of finite tuples imply the tuples differ by an orthogonal map. -/
theorem fss_finite_gram_eq_imp_exists_orthogonal {ι : Type*} [Fintype ι]
    (x y : ι → E) (hGram : ∀ i j, ⟪x i, x j⟫_ℝ = ⟪y i, y j⟫_ℝ) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (x i) = y i := by
  classical
  let Lx := Fintype.linearCombination ℝ x
  let Ly := Fintype.linearCombination ℝ y
  have hNorm (c : ι → ℝ) : ‖Lx c‖ = ‖Ly c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Lx, Ly, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hGram]
  have hKer : LinearMap.ker Lx ≤ LinearMap.ker Ly := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    exact norm_eq_zero.mp (by rw [← hNorm c, hc, norm_zero])
  let Q : LinearMap.range Lx →ₗ[ℝ] E :=
    ((LinearMap.ker Lx).liftQ Ly hKer).comp Lx.quotKerEquivRange.symm.toLinearMap
  have hQ (c : ι → ℝ) :
      Q ⟨Lx c, ⟨c, rfl⟩⟩ = Ly c := by
    have hLift : Lx.quotKerEquivRange (Submodule.Quotient.mk c) =
        (⟨Lx c, ⟨c, rfl⟩⟩ : LinearMap.range Lx) :=
      Subtype.ext (Lx.quotKerEquivRange_apply_mk c)
    change (LinearMap.ker Lx).liftQ Ly hKer
      (Lx.quotKerEquivRange.symm ⟨Lx c, ⟨c, rfl⟩⟩) = Ly c
    rw [← hLift, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  let V : LinearMap.range Lx →ₗᵢ[ℝ] E :=
    ⟨Q, by
      rintro ⟨_, ⟨c, rfl⟩⟩
      change ‖Q ⟨Lx c, ⟨c, rfl⟩⟩‖ = ‖Lx c‖
      rw [hQ, hNorm]⟩
  have hSurj : Function.Surjective V.extend :=
    LinearMap.injective_iff_surjective.mp
      (show Function.Injective V.extend.toLinearMap from V.extend.injective)
  refine ⟨LinearIsometryEquiv.ofSurjective V.extend hSurj, fun i => ?_⟩
  have hx : Lx (Pi.single i 1) = x i := by simp [Lx]
  have hy : Ly (Pi.single i 1) = y i := by simp [Ly]
  let z : LinearMap.range Lx := ⟨Lx (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩
  change V.extend (x i) = y i
  rw [← hx]
  change V.extend (z : E) = y i
  rw [V.extend_apply]
  exact (hQ (Pi.single i 1)).trans hy

local notation "Spin" => Metric.sphere (0 : E) 1

/-- The local tuple of all pairwise spin inner products. -/
def fssLocalSpinGram {ι : Type*} (x : ι → Spin) : ι → ι → ℝ :=
  fun i j => ⟪(x i : E), (x j : E)⟫_ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]

/-- A full-orthogonal-invariant law of a finite spin tuple is determined by its joint Gram law. -/
theorem fss_finite_rotationInvariant_eq_of_gram {ι : Type*} [Fintype ι]
    (haar : Measure G) [IsProbabilityMeasure haar] [haar.IsMulRightInvariant]
    (R : G → E ≃ₗᵢ[ℝ] E) (hFull : Function.Surjective R)
    (act : G → Spin → Spin) (hAct : Continuous (Function.uncurry act))
    (hAction : ∀ a b s, act a (act b s) = act (a * b) s)
    (hCoord : ∀ g s, (act g s : E) = R g (s : E))
    (μ ν : Measure (ι → Spin)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ g, μ.map (fun x i => act g (x i)) = μ)
    (hν : ∀ g, ν.map (fun x i => act g (x i)) = ν)
    (hGram : μ.map fssLocalSpinGram = ν.map fssLocalSpinGram) :
    μ = ν := by
  classical
  letI : CompactSpace Spin := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let rot (g : G) (x : ι → Spin) : ι → Spin := fun i => act g (x i)
  have hRot : Continuous (Function.uncurry rot) := by
    apply continuous_pi
    intro i
    exact hAct.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hRotSection (g : G) : Continuous (rot g) :=
    hRot.comp (continuous_const.prodMk continuous_id)
  have hGramContinuous : Continuous (fssLocalSpinGram (ι := ι) (E := E)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_inner.comp
      ((continuous_subtypeVal.comp (continuous_apply i)).prodMk
        (continuous_subtypeVal.comp (continuous_apply j)))
  let image := Set.range (fssLocalSpinGram (ι := ι) (E := E))
  let p (x : ι → Spin) : image := ⟨fssLocalSpinGram x, ⟨x, rfl⟩⟩
  have hp : Continuous p := hGramContinuous.subtype_mk _
  have hpSurj : Function.Surjective p := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  have hpQuot : Topology.IsQuotientMap p :=
    Topology.IsQuotientMap.of_surjective_continuous hpSurj hp
  have hImage : MeasurableSet image := (isCompact_range hGramContinuous).isClosed.measurableSet
  have hMap : μ.map p = ν.map p := by
    apply (MeasurableEmbedding.subtypeVal hImage).map_injective
    rw [Measure.map_map measurable_subtypeVal hp.measurable,
      Measure.map_map measurable_subtypeVal hp.measurable]
    exact hGram
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let value (x : ι → Spin) (g : G) : ℝ := F (rot g x)
  have hValue : Continuous (Function.uncurry value) :=
    F.continuous.comp (hRot.comp continuous_swap)
  let avg (x : ι → Spin) : ℝ := ∫ g, value x g ∂haar
  have hAvg : Continuous avg := by
    simpa only [avg, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := haar) hValue isCompact_univ)
  let A : C(ι → Spin, ℝ) := ⟨avg, hAvg⟩
  have hFactors : Function.FactorsThrough A p := by
    intro x y hxy
    have hGramXY : fssLocalSpinGram x = fssLocalSpinGram y := congrArg Subtype.val hxy
    obtain ⟨U, hU⟩ := fss_finite_gram_eq_imp_exists_orthogonal
      (fun i => (x i : E)) (fun i => (y i : E))
      (fun i j => congrFun (congrFun hGramXY i) j)
    obtain ⟨g, hg⟩ := hFull U
    have hOrbit : rot g x = y := by
      funext i
      exact Subtype.ext ((hCoord g (x i)).trans (by rw [hg, hU i]))
    have hTranslate (a : G) : value (rot g x) a = value x (a * g) := by
      change F (rot a (rot g x)) = F (rot (a * g) x)
      exact congrArg F (funext fun i => hAction a g (x i))
    change avg x = avg y
    rw [← hOrbit]
    change (∫ a, value x a ∂haar) = ∫ a, value (rot g x) a ∂haar
    simp_rw [hTranslate]
    exact (integral_mul_right_eq_self (value x) g).symm
  let pC : C(ι → Spin, image) := ⟨p, hp⟩
  have hpC : Topology.IsQuotientMap (pC : (ι → Spin) → image) := hpQuot
  have hFactorsC : Function.FactorsThrough (⇑A) (⇑pC) := hFactors
  let B : C(image, ℝ) := Topology.IsQuotientMap.lift (f := pC) hpC A hFactorsC
  have hComp : B.comp pC = A :=
    Topology.IsQuotientMap.lift_comp (f := pC) hpC A hFactorsC
  have hB (x : ι → Spin) : B (p x) = avg x :=
    congrArg (fun f : C(ι → Spin, ℝ) => f x) hComp
  have hAvgEq : (∫ x, avg x ∂μ) = ∫ x, avg x ∂ν := by
    simp_rw [← hB]
    calc
      _ = ∫ z, B z ∂(μ.map p) :=
        (integral_map hp.measurable.aemeasurable B.continuous.aestronglyMeasurable).symm
      _ = ∫ z, B z ∂(ν.map p) := by rw [hMap]
      _ = _ := integral_map hp.measurable.aemeasurable B.continuous.aestronglyMeasurable
  have hAverageIntegral (ρ : Measure (ι → Spin)) [IsProbabilityMeasure ρ]
      (hρ : ∀ g, ρ.map (rot g) = ρ) :
      (∫ x, avg x ∂ρ) = ∫ x, F x ∂ρ := by
    have hInt : Integrable (Function.uncurry value) (ρ.prod haar) :=
      hValue.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSection (g : G) : (∫ x, value x g ∂ρ) = ∫ x, F x ∂ρ := by
      change (∫ x, F (rot g x) ∂ρ) = ∫ x, F x ∂ρ
      rw [← integral_map (hRotSection g).measurable.aemeasurable
        F.continuous.aestronglyMeasurable, hρ g]
    change (∫ x, ∫ g, value x g ∂haar ∂ρ) = ∫ x, F x ∂ρ
    rw [integral_integral_swap hInt]
    simp_rw [hSection]
    simp
  rw [← hAverageIntegral μ hμ, ← hAverageIntegral ν hν, hAvgEq]

/-- Equality of all finite Gram laws identifies a full-orthogonal-invariant spin law. -/
theorem fss_rotationInvariant_eq_of_finite_gram {S : Type*}
    (haar : Measure G) [IsProbabilityMeasure haar] [haar.IsMulRightInvariant]
    (R : G → E ≃ₗᵢ[ℝ] E) (hFull : Function.Surjective R)
    (act : G → Spin → Spin) (hAct : Continuous (Function.uncurry act))
    (hAction : ∀ a b s, act a (act b s) = act (a * b) s)
    (hCoord : ∀ g s, (act g s : E) = R g (s : E))
    (μ ν : Measure (S → Spin)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ g, μ.map (fun x i => act g (x i)) = μ)
    (hν : ∀ g, ν.map (fun x i => act g (x i)) = ν)
    (hGram : ∀ I : Finset S,
      (μ.map I.restrict).map fssLocalSpinGram = (ν.map I.restrict).map fssLocalSpinGram) :
    μ = ν := by
  classical
  let P (I : Finset S) : Measure (I → Spin) := μ.map I.restrict
  have hRestrict (I : Finset S) : Measurable (I.restrict : (S → Spin) → I → Spin) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i : S))
  have hMarginalInv (ρ : Measure (S → Spin))
      (hρ : ∀ g, ρ.map (fun x i => act g (x i)) = ρ) (I : Finset S) (g : G) :
      (ρ.map I.restrict).map (fun x i => act g (x i)) = ρ.map I.restrict := by
    have hSingle : Measurable (act g) :=
      (hAct.comp (continuous_const.prodMk continuous_id)).measurable
    have hLocal : Measurable (fun (x : I → Spin) i => act g (x i)) :=
      measurable_pi_iff.mpr (fun i => hSingle.comp (measurable_pi_apply i))
    have hGlobal : Measurable (fun (x : S → Spin) i => act g (x i)) :=
      measurable_pi_iff.mpr (fun i => hSingle.comp (measurable_pi_apply i))
    let rotAll (x : S → Spin) : S → Spin := fun i => act g (x i)
    let rotLocal (x : I → Spin) : I → Spin := fun i => act g (x i)
    change (ρ.map I.restrict).map rotLocal = ρ.map I.restrict
    calc
      _ = ρ.map (rotLocal ∘ I.restrict) := Measure.map_map hLocal (hRestrict I)
      _ = (ρ.map rotAll).map I.restrict :=
        (Measure.map_map (hRestrict I) hGlobal).symm
      _ = _ := congrArg (fun m : Measure (S → Spin) => m.map I.restrict) (hρ g)
  have hProjectiveμ : IsProjectiveLimit μ P := fun _ => rfl
  have hProjectiveν : IsProjectiveLimit ν P := by
    intro I
    let u : Measure (I → Spin) := μ.map I.restrict
    let v : Measure (I → Spin) := ν.map I.restrict
    let gram : (I → Spin) → (I → I → ℝ) := fssLocalSpinGram (ι := I) (E := E)
    letI : IsProbabilityMeasure u :=
      (Measure.isProbabilityMeasure_map_iff (hRestrict I).aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure v :=
      (Measure.isProbabilityMeasure_map_iff (hRestrict I).aemeasurable).2 inferInstance
    have hU (g : G) : u.map (fun x i => act g (x i)) = u := hMarginalInv μ hμ I g
    have hV (g : G) : v.map (fun x i => act g (x i)) = v := hMarginalInv ν hν I g
    have hG : u.map gram = v.map gram := hGram I
    have hUV : u = v :=
      fss_finite_rotationInvariant_eq_of_gram (ι := I) (E := E) (G := G)
        haar R hFull act hAct hAction hCoord u v hU hV hG
    change v = u
    exact hUV.symm
  letI (I : Finset S) : IsFiniteMeasure (P I) := by
    exact inferInstanceAs (IsFiniteMeasure (μ.map I.restrict))
  exact hProjectiveμ.unique hProjectiveν

end Coelestis.CriticalPhenomena
