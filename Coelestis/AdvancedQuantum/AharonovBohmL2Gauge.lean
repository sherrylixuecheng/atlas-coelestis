import Coelestis.AdvancedQuantum.AharonovBohmCartesianGaugeCore
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Constructions.SumProd

/-!
# QA-11 · Integer winding unitary on punctured planar Lebesgue space

Multiplication by the Cartesian phase transports wave functions of the
two fluxes `α` and `α + m` for the convention
`Π_v(α) = -i ∂_v - α Im(conj z * v)/|z|²`. On the ambient complex L²
space it is a complex linear isometric equivalence. The inverse
multiplies by the opposite winding phase. Both equalities are stated
almost everywhere for the restriction of planar Lebesgue measure.

Each smooth compact core wave function and its kinetic expression belong
to the L² space and determine a unique pair in the core graph.
The same unitary transports the graph represented by smooth
compact core wave functions and the corresponding Cartesian kinetic
expressions. The product homeomorphism transports the closure of this
relation. Self-adjoint domains at the puncture and planar scattering
require additional results.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. Catalogue parent QA-11.
Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- Planar Lebesgue measure restricted to the complement of the origin. -/
noncomputable abbrev abPuncturedVolume : Measure ℂ :=
  volume.restrict ({0}ᶜ : Set ℂ)

/-- The ambient wave-function space of the punctured plane. -/
noncomputable abbrev ABPlaneL2 := Lp ℂ 2 abPuncturedVolume

/-- Pairs represented by a compact core wave function and its kinetic expression. -/
def abCartesianCoreGraph (α : ℝ) : Set (ABPlaneL2 × ABPlaneL2) :=
  {p | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧
    (p.1 : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
    (p.2 : ℂ → ℂ) =ᵐ[abPuncturedVolume] abCartesianKinetic α ψ}

private theorem ae_punctured_nonzero : ∀ᵐ z ∂abPuncturedVolume, z ≠ (0 : ℂ) := by
  simpa [abPuncturedVolume] using
    (ae_restrict_mem (μ := (volume : Measure ℂ))
      (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.measurableSet)

private theorem phase_measurable (m : ℤ) : Measurable (abCartesianGaugePhase m) := by
  have hNorm : Measurable (fun z : ℂ => (‖z‖ : ℂ)) :=
    Complex.ofRealCLM.continuous.measurable.comp measurable_norm
  exact (measurable_id.div hNorm).pow_const m

private theorem phase_mul_norm (m : ℤ) (f : ℂ → ℂ) :
    ∀ᵐ z ∂abPuncturedVolume, ‖abCartesianGaugePhase m z * f z‖ = ‖f z‖ := by
  filter_upwards [ae_punctured_nonzero] with z hz
  simp only [norm_mul, ab_cartesian_gauge_norm m hz, one_mul]

private theorem phase_mul_memLp (m : ℤ) (f : ABPlaneL2) :
    MemLp (fun z => abCartesianGaugePhase m z * f z) 2 abPuncturedVolume :=
  (Lp.memLp f).mono ((phase_measurable m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    ((phase_mul_norm m f).mono fun _ hz => hz.le)

private noncomputable def phaseLp (m : ℤ) (f : ABPlaneL2) : ABPlaneL2 :=
  (phase_mul_memLp m f).toLp _

private theorem phaseLp_ae (m : ℤ) (f : ABPlaneL2) :
    (phaseLp m f : ℂ → ℂ) =ᵐ[abPuncturedVolume] fun z => abCartesianGaugePhase m z * f z :=
  MemLp.coeFn_toLp _

private theorem phaseLp_add (m : ℤ) (f g : ABPlaneL2) :
    phaseLp m (f + g) = phaseLp m f + phaseLp m g := by
  apply Lp.ext
  filter_upwards [phaseLp_ae m (f + g), phaseLp_ae m f, phaseLp_ae m g,
    Lp.coeFn_add (phaseLp m f) (phaseLp m g), Lp.coeFn_add f g]
    with z hSum hF hG hOut hIn
  rw [hSum, hOut, Pi.add_apply, hF, hG, hIn, Pi.add_apply, mul_add]

private theorem phaseLp_smul (m : ℤ) (c : ℂ) (f : ABPlaneL2) :
    phaseLp m (c • f) = c • phaseLp m f := by
  apply Lp.ext
  filter_upwards [phaseLp_ae m (c • f), phaseLp_ae m f, Lp.coeFn_smul c (phaseLp m f),
    Lp.coeFn_smul c f] with z hSmul hF hOut hIn
  rw [hSmul, hOut, Pi.smul_apply, hF, hIn, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem phaseLp_inverse (m : ℤ) (f : ABPlaneL2) : phaseLp (-m) (phaseLp m f) = f := by
  apply Lp.ext
  filter_upwards [phaseLp_ae (-m) (phaseLp m f), phaseLp_ae m f, ae_punctured_nonzero]
    with z hOuter hInner hz
  have hPhase : abCartesianGaugePhase m z ≠ 0 := by
    intro hZero
    simpa [hZero] using ab_cartesian_gauge_norm m hz
  have hInv : abCartesianGaugePhase (-m) z = (abCartesianGaugePhase m z)⁻¹ :=
    zpow_neg _ _
  rw [hOuter, hInner, hInv, ← mul_assoc, inv_mul_cancel₀ hPhase, one_mul]

private theorem phaseLp_norm (m : ℤ) (f : ABPlaneL2) : ‖phaseLp m f‖ = ‖f‖ := by
  rw [phaseLp, Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae
    (phase_mul_memLp m f).aestronglyMeasurable (Lp.aestronglyMeasurable f) (phase_mul_norm m f)]

private noncomputable def phaseUnitary (m : ℤ) : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2 where
  toFun := phaseLp m
  invFun := phaseLp (-m)
  map_add' := phaseLp_add m
  map_smul' := phaseLp_smul m
  left_inv := phaseLp_inverse m
  right_inv f := by simpa only [neg_neg] using phaseLp_inverse (-m) f
  norm_map' := phaseLp_norm m

theorem ab_cartesian_L2_gauge (m : ℤ) :
    ∃ U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2,
      (∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase m z * f z) ∧
      (∀ f : ABPlaneL2, (U.symm f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase (-m) z * f z) :=
  ⟨phaseUnitary m, phaseLp_ae m, phaseLp_ae (-m)⟩

set_option maxHeartbeats 750000 in
private theorem momentum_preserves_core (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (v : ℂ) :
    abCartesianCore (fun z => abCartesianMomentum α ψ z v) := by
  let P : ℂ → ℂ := fun z => abCartesianMomentum α ψ z v
  have hLocalZero {z : ℂ} (hz : z ∉ tsupport ψ) :
      ψ =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hZero {z : ℂ} (hz : z ∉ tsupport ψ) : P z = 0 := by
    have hNear := hLocalZero hz
    dsimp only [P, abCartesianMomentum]
    rw [hNear.fderiv_eq, hNear.eq_of_nhds, fderiv_const_apply]
    simp
  have hSupport : tsupport P ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hOutside
    exact hz (hZero hOutside)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hψ.2.1.of_isClosed_subset
    (isClosed_tsupport P) hSupport, fun h => hψ.2.2 (hSupport h)⟩
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hψ.2.2] with w hw
    exact hZero hw
  · have hDerivative : ContDiff ℝ ∞ (fun w => fderiv ℝ ψ w v) := by
      have hEvaluation : ContDiff ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ ψ p.1 p.2) :=
        hψ.1.contDiff_fderiv_apply (by simp)
      have hId : ContDiff ℝ ∞ (fun w : ℂ => w) := contDiff_id
      have hConst : ContDiff ℝ ∞ (fun _ : ℂ => v) := contDiff_const
      simpa only [Function.comp_def] using hEvaluation.comp (hId.prodMk hConst)
    have hConj : ContDiff ℝ ∞ (fun w : ℂ => conj w * v) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.mul contDiff_const
    have hNumerator : ContDiff ℝ ∞ (fun w => (conj w * v).im) :=
      Complex.imCLM.contDiff.comp hConj
    have hDenominator : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) z :=
      (contDiff_norm_sq ℂ).contDiffAt
    have hPotentialR : ContDiffAt ℝ ∞ (fun w => abCartesianPotential w v) z :=
      hNumerator.contDiffAt.fun_div hDenominator (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    have hPotential : ContDiffAt ℝ ∞ (fun w => (abCartesianPotential w v : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z hPotentialR
    have hKinetic : ContDiffAt ℝ ∞ (fun w => -I * fderiv ℝ ψ w v) z :=
      contDiffAt_const.mul hDerivative.contDiffAt
    have hMagnetic : ContDiffAt ℝ ∞ (fun w => (α : ℂ) * (abCartesianPotential w v : ℂ) * ψ w) z :=
      (contDiffAt_const.mul hPotential).mul hψ.1.contDiffAt
    exact hKinetic.sub hMagnetic

private theorem kinetic_preserves_core (α : ℝ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    abCartesianCore (abCartesianKinetic α ψ) := by
  let P : ℂ → ℂ := fun w =>
    abCartesianMomentum α (fun x => abCartesianMomentum α ψ x 1) w 1
  let Q : ℂ → ℂ := fun w =>
    abCartesianMomentum α (fun x => abCartesianMomentum α ψ x I) w I
  have hP : abCartesianCore P := momentum_preserves_core α _
    (momentum_preserves_core α ψ hψ 1) 1
  have hQ : abCartesianCore Q := momentum_preserves_core α _
    (momentum_preserves_core α ψ hψ I) I
  refine ⟨hP.1.add hQ.1, hP.2.1.add hQ.2.1, ?_⟩
  have hSupport : tsupport (abCartesianKinetic α ψ) ⊆ tsupport P ∪ tsupport Q := by
    apply closure_minimal _ ((isClosed_tsupport P).union (isClosed_tsupport Q))
    intro z hz
    by_contra hOutside
    have hPZero : P z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hOutside (Or.inl h))
    have hQZero : Q z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hOutside (Or.inr h))
    exact hz (show P z + Q z = 0 by rw [hPZero, hQZero, add_zero])
  intro hz
  exact (hSupport hz).elim hP.2.2 hQ.2.2

theorem ab_cartesian_L2_core_graph_exists (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) :
    ∃ f g : ABPlaneL2, (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
      (g : ℂ → ℂ) =ᵐ[abPuncturedVolume] abCartesianKinetic α ψ ∧
      (f, g) ∈ abCartesianCoreGraph α := by
  have hInput : MemLp ψ 2 abPuncturedVolume :=
    hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hKinetic := kinetic_preserves_core α ψ hψ
  have hOutput : MemLp (abCartesianKinetic α ψ) 2 abPuncturedVolume :=
    hKinetic.1.continuous.memLp_of_hasCompactSupport hKinetic.2.1
  exact ⟨hInput.toLp ψ, hOutput.toLp _, hInput.coeFn_toLp, hOutput.coeFn_toLp,
    ψ, hψ, hInput.coeFn_toLp, hOutput.coeFn_toLp⟩

theorem ab_cartesian_L2_core_graph_single_valued (α : ℝ) {f g g' : ABPlaneL2}
    (h : (f, g) ∈ abCartesianCoreGraph α)
    (h' : (f, g') ∈ abCartesianCoreGraph α) : g = g' := by
  obtain ⟨ψ, hψ, hInput, hOutput⟩ := h
  obtain ⟨ψ', hψ', hInput', hOutput'⟩ := h'
  have hVolume : abPuncturedVolume = (volume : Measure ℂ) := by
    simp only [abPuncturedVolume, restrict_compl_singleton]
  have hWave : ψ = ψ' := by
    have hAe := hInput.symm.trans hInput'
    rw [hVolume] at hAe
    exact Measure.eq_of_ae_eq hAe hψ.1.continuous hψ'.1.continuous
  subst ψ'
  exact Lp.ext (hOutput.trans hOutput'.symm)

private theorem phase_graph_map (α : ℝ) (m : ℤ) {p : ABPlaneL2 × ABPlaneL2}
    (hp : p ∈ abCartesianCoreGraph α) :
    (phaseUnitary m p.1, phaseUnitary m p.2) ∈ abCartesianCoreGraph (α + (m : ℝ)) := by
  obtain ⟨ψ, hCore, hInput, hOutput⟩ := hp
  refine ⟨fun z => abCartesianGaugePhase m z * ψ z, ab_cartesian_gauge_core m ψ hCore, ?_, ?_⟩
  · filter_upwards [phaseLp_ae m p.1, hInput] with z hPhase hIn
    change phaseLp m p.1 z = abCartesianGaugePhase m z * ψ z
    rw [hPhase, hIn]
  · filter_upwards [phaseLp_ae m p.2, hOutput, ae_punctured_nonzero] with z hPhase hOut hz
    change phaseLp m p.2 z = _
    rw [hPhase, hOut, ab_cartesian_kinetic_integer_gauge α m ψ hCore hz]

theorem ab_cartesian_L2_gauge_core_graph (α : ℝ) (m : ℤ) :
    ∃ U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2,
      (∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase m z * f z) ∧
      (fun p : ABPlaneL2 × ABPlaneL2 => (U p.1, U p.2)) '' abCartesianCoreGraph α =
        abCartesianCoreGraph (α + (m : ℝ)) ∧
      (fun p : ABPlaneL2 × ABPlaneL2 => (U p.1, U p.2)) '' closure (abCartesianCoreGraph α) =
        closure (abCartesianCoreGraph (α + (m : ℝ))) := by
  refine ⟨phaseUnitary m, phaseLp_ae m, ?_⟩
  let W := (phaseUnitary m).toHomeomorph.prodCongr (phaseUnitary m).toHomeomorph
  have hImage : W '' abCartesianCoreGraph α = abCartesianCoreGraph (α + (m : ℝ)) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact phase_graph_map α m hq
    · intro hp
      let q : ABPlaneL2 × ABPlaneL2 := (phaseUnitary (-m) p.1, phaseUnitary (-m) p.2)
      have hq := phase_graph_map (α + (m : ℝ)) (-m) hp
      have hFlux : (α + (m : ℝ)) + ((-m : ℤ) : ℝ) = α := by push_cast; ring
      rw [hFlux] at hq
      exact ⟨q, hq, Prod.ext ((phaseUnitary m).apply_symm_apply p.1)
        ((phaseUnitary m).apply_symm_apply p.2)⟩
  exact ⟨hImage, (W.image_closure _).trans (congrArg closure hImage)⟩

end Coelestis.AdvancedQuantum
