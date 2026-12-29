import Coelestis.QuantumFieldTheory.GoldstoneTightSpectralLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Coelestis.QuantumFieldTheory.FiniteMassSpectralMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# QF-11 · A positive-energy null atom in the limit of momentum sectors

In units where the propagation speed is one, every mode in volume `n`
has spatial momentum `p n` and energy `‖p n‖ + ε n i`. The sector
momenta approach a nonzero three-momentum. The positive excess energies
`ε` have a vanishing first charge moment and a bounded first field
moment. Charge and field strengths stay bounded, with a persistent pairing.

A subsequence of the actual joint energy–momentum measures converges weakly.
Its strictly positive-energy massless shell has weight at least `b² / K`,
all at the point `(‖pLimit‖, pLimit)` in the limiting sector. Compactness in the
excess coordinate supplies its atom and the continuous energy–momentum
map transports it to the shell.

Deriving the excess charge estimate from conserved currents and locality,
constructing the limiting relativistic state, and identifying a particle
pole are separate steps. For the current-field mass-shell argument see
Goldstone, Salam and Weinberg, Phys. Rev. 127, 965–970 (1962), §III,
DOI 10.1103/PhysRev.127.965.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "Momentum" => EuclideanSpace ℝ (Fin 3)

private def goldstoneSectorSlice {X Y : Type*} (r : Y) (x : X) : X × Y := (x, r)

private theorem goldstone_sector_slice_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (r : Y) :
    Continuous (goldstoneSectorSlice (X := X) r) := continuous_id.prodMk continuous_const

private noncomputable def goldstoneSectorPack (z : ℝ≥0 × Momentum) : ℝ × Momentum :=
  ((z.1 : ℝ) + ‖z.2‖, z.2)

private theorem goldstone_sector_pack_continuous : Continuous goldstoneSectorPack :=
  ((continuous_subtypeVal.comp continuous_fst).add (continuous_norm.comp continuous_snd)).prodMk
    continuous_snd

private theorem goldstone_sector_slice_measure
    {X Y : Type*} [Nonempty X] [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] (σ : FiniteMeasure X) (r : Y) :
    σ.map (goldstoneSectorSlice r) = σ.mass • (σ.normalize.prod (diracProba r)).toFiniteMeasure := by
  have hProduct : (σ.normalize.prod (diracProba r)).toFiniteMeasure =
      σ.normalize.toFiniteMeasure.map (goldstoneSectorSlice r) := by
    apply FiniteMeasure.toMeasure_injective
    change (σ.normalize : Measure X).prod (Measure.dirac r) =
      (σ.normalize : Measure X).map (goldstoneSectorSlice r)
    exact Measure.prod_dirac r
  rw [hProduct, ← FiniteMeasure.map_smul _ (goldstone_sector_slice_continuous r).measurable.aemeasurable,
    ← σ.self_eq_mass_smul_normalize]

section
attribute [local irreducible] diracProba Measure.dirac

set_option maxHeartbeats 350000 in
private theorem goldstone_sector_slice_limit
    {X Y : Type*} [Nonempty X] [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    {ρ : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    {p : ℕ → Y} {pLimit : Y}
    (hρ : Tendsto ρ atTop (𝓝 μ)) (hμ : μ ≠ 0) (hp : Tendsto p atTop (𝓝 pLimit)) :
    Tendsto (fun n => (ρ n).map (goldstoneSectorSlice (p n))) atTop
      (𝓝 (μ.map (goldstoneSectorSlice pLimit))) := by
  have hNormalize : Tendsto (fun n => (ρ n).normalize) atTop (𝓝 μ.normalize) :=
    FiniteMeasure.tendsto_normalize_of_tendsto hρ hμ
  have hDiracContinuous : Continuous (diracProba (X := Y)) := continuous_diracProba
  have hDirac : Tendsto (diracProba ∘ p) atTop (𝓝 (diracProba pLimit)) :=
    (hDiracContinuous.tendsto pLimit).comp hp
  have hPairLimit : Tendsto (fun n => ((ρ n).normalize, diracProba (p n))) atTop
      (𝓝 (μ.normalize, diracProba pLimit)) := hNormalize.prodMk_nhds hDirac
  let product (r : ProbabilityMeasure X × ProbabilityMeasure Y) :=
    r.1.prod r.2
  have hContinuous : Continuous product := ProbabilityMeasure.continuous_prod
  have hProbability : Tendsto (fun n => (ρ n).normalize.prod (diracProba (p n))) atTop
      (𝓝 (μ.normalize.prod (diracProba pLimit))) :=
    (hContinuous.tendsto (μ.normalize, diracProba pLimit)).comp hPairLimit
  have hFiniteProduct : Tendsto
      (fun n => ((ρ n).normalize.prod (diracProba (p n))).toFiniteMeasure) atTop
      (𝓝 (μ.normalize.prod (diracProba pLimit)).toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hProbability
  have hScaled : Tendsto
      (fun n => (ρ n).mass • ((ρ n).normalize.prod (diracProba (p n))).toFiniteMeasure) atTop
      (𝓝 (μ.mass • (μ.normalize.prod (diracProba pLimit)).toFiniteMeasure)) :=
    hρ.mass.smul hFiniteProduct
  rw [goldstone_sector_slice_measure μ pLimit]
  exact hScaled.congr (fun n => (goldstone_sector_slice_measure (ρ n) (p n)).symm)

end

private theorem goldstone_sector_point_preimage (pLimit : Momentum) :
    (goldstoneSectorPack ∘ goldstoneSectorSlice pLimit) ⁻¹' ({(‖pLimit‖, pLimit)} : Set (ℝ × Momentum)) = {0} := by
  ext s
  change (((s : ℝ) + ‖pLimit‖, pLimit) = (‖pLimit‖, pLimit)) ↔ s = 0
  constructor
  · intro h
    have he := congrArg Prod.fst h
    change (s : ℝ) + ‖pLimit‖ = ‖pLimit‖ at he
    apply Subtype.ext
    change (s : ℝ) = 0
    linarith
  · rintro rfl
    simp

private theorem goldstone_sector_shell_preimage (pLimit : Momentum) (hNonzero : pLimit ≠ 0) :
    (goldstoneSectorPack ∘ goldstoneSectorSlice pLimit) ⁻¹'
      ({z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} : Set (ℝ × Momentum)) = {0} := by
  ext s
  change (0 < (s : ℝ) + ‖pLimit‖ ∧ ((s : ℝ) + ‖pLimit‖) ^ 2 - ‖pLimit‖ ^ 2 = 0) ↔ s = 0
  constructor
  · rintro ⟨_, hNull⟩
    have hs : (0 : ℝ) ≤ s := s.property
    have hn : 0 ≤ ‖pLimit‖ := norm_nonneg _
    apply Subtype.ext
    change (s : ℝ) = 0
    have hsSq : (s : ℝ) * s = 0 := by
      nlinarith only [hNull, sq_nonneg (s : ℝ), mul_nonneg hs hn]
    exact (mul_eq_zero.mp hsSq).elim id id
  · rintro rfl
    simp [norm_pos_iff.mpr hNonzero]

set_option maxHeartbeats 500000 in
/-- A vanishing excess charge moment forces an atom on the positive-energy
null shell in a convergent nonzero momentum sector. -/
theorem goldstone_nonzero_null_atom_in_momentum_sector
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p : ℕ → Momentum) (pLimit : Momentum) (hp : Tendsto p atTop (𝓝 pLimit)) (hNonzero : pLimit ≠ 0)
    (ε : ∀ n, ι n → ℝ≥0) (q a : ∀ n, ι n → ℂ) {b K M C : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hExcess : ∀ n i, 0 < ε n i)
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (ε n i : ℝ) * ‖a n i‖ ^ 2) ≤ C)
    (hChargeMoment : Tendsto (fun n => ∑ i, (ε n i : ℝ) * ‖q n i‖ ^ 2) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : FiniteMeasure (ℝ × Momentum)), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction (ℝ × Momentum) ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 *
          f ((ε (φ n) i : ℝ) + ‖p (φ n)‖, p (φ n)))
        atTop (𝓝 (∫ z, f z ∂(ν : Measure (ℝ × Momentum))))) ∧
      (ν : Measure (ℝ × Momentum)).real
          {z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} =
        (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} ∧
      b ^ 2 / K ≤ (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} := by
  classical
  obtain ⟨φ, μ, hφ, hWeak⟩ := goldstone_tight_field_spectrum_subsequence ε a hField hFieldMoment
  have hCofinal := hφ.tendsto_atTop
  have hProbe (k : ℕ) : Tendsto
      (fun n => ∑ i, goldstoneSoftCutoff k (ε (φ n) i) * ‖a (φ n) i‖ ^ 2)
      atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂(μ : Measure ℝ≥0))) := by
    let f : BoundedContinuousFunction ℝ≥0 ℝ := BoundedContinuousFunction.mkOfBound
      ⟨goldstoneSoftCutoff k, by
        unfold goldstoneSoftCutoff
        exact continuous_const.max
          (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_subtypeVal)))⟩
      1 (fun x y => by
        change dist (goldstoneSoftCutoff k x) (goldstoneSoftCutoff k y) ≤ 1
        have hLower (z : ℝ≥0) : 0 ≤ goldstoneSoftCutoff k z := le_max_left _ _
        have hUpper (z : ℝ≥0) : goldstoneSoftCutoff k z ≤ 1 :=
          max_le zero_le_one (min_le_left _ _)
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [hLower x, hUpper y], by linarith [hUpper x, hLower y]⟩)
    simpa only [f, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, mul_comm]
      using hWeak f
  have hAtom := goldstone_atom_of_weak_field_spectrum (ι := fun n => ι (φ n))
    (fun n => ε (φ n)) (fun n => q (φ n)) (fun n => a (φ n)) hb hK
    (fun n => hExcess (φ n)) (hCofinal.eventually hPair) (hCofinal.eventually hCharge)
    (hCofinal.eventually hField) (hChargeMoment.comp hCofinal) (μ : Measure ℝ≥0) hProbe
  have hNonzeroMeasure : μ ≠ 0 := by
    intro hZero
    have hPositive : 0 < b ^ 2 / K := div_pos (sq_pos_of_pos hb) hK
    exact (not_le_of_gt hPositive) (by simpa [hZero] using hAtom)
  let ρ (n : ℕ) : FiniteMeasure ℝ≥0 :=
    ⟨finiteMassSpectralMeasure (ε (φ n)) (a (φ n)), by
      constructor
      simp only [finiteMassSpectralMeasure, _root_.sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (mem_univ _), mul_one]
      exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)⟩
  have hρ : Tendsto ρ atTop (𝓝 μ) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa only [ρ, FiniteMeasure.toMeasure_mk, finite_mass_spectral_integral] using hWeak f
  let ν := (μ.map (goldstoneSectorSlice pLimit)).map goldstoneSectorPack
  have hJoint : Tendsto
      (fun n => ((ρ n).map (goldstoneSectorSlice (p (φ n)))).map goldstoneSectorPack)
      atTop (𝓝 ν) :=
    FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (goldstone_sector_slice_limit hρ hNonzeroMeasure (hp.comp hCofinal))
      goldstone_sector_pack_continuous
  have hPush : (ν : Measure (ℝ × Momentum)) = (μ : Measure ℝ≥0).map (goldstoneSectorPack ∘ goldstoneSectorSlice pLimit) := by
    change ((μ : Measure ℝ≥0).map (goldstoneSectorSlice pLimit)).map goldstoneSectorPack = _
    exact Measure.map_map goldstone_sector_pack_continuous.measurable (goldstone_sector_slice_continuous pLimit).measurable
  have hEmbed : Measurable (goldstoneSectorPack ∘ goldstoneSectorSlice pLimit) := (goldstone_sector_pack_continuous.comp (goldstone_sector_slice_continuous pLimit)).measurable
  have hPointMass : (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} =
      (μ : Measure ℝ≥0).real {0} := by
    rw [Measure.real, hPush, Measure.map_apply hEmbed (measurableSet_singleton _), goldstone_sector_point_preimage]
    rfl
  refine ⟨φ, ν, hφ, ?_, ?_, ?_⟩
  · intro f
    have hTest := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hJoint f
    have hIntegral (n : ℕ) :
        (∫ z, f z ∂((((ρ n).map (goldstoneSectorSlice (p (φ n)))).map goldstoneSectorPack : FiniteMeasure _)
          : Measure (ℝ × Momentum))) =
        ∑ i, ‖a (φ n) i‖ ^ 2 * f ((ε (φ n) i : ℝ) + ‖p (φ n)‖, p (φ n)) := by
      have hMap := (goldstone_sector_pack_continuous.comp
        (goldstone_sector_slice_continuous (p (φ n)))).measurable
      rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
        Measure.map_map goldstone_sector_pack_continuous.measurable
          (goldstone_sector_slice_continuous (p (φ n))).measurable,
        integral_map hMap.aemeasurable f.continuous.aestronglyMeasurable]
      exact finite_mass_spectral_integral (ε (φ n)) (a (φ n)) _
    simpa only [hIntegral] using hTest
  · let shell : Set (ℝ × Momentum) := {z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0}
    have hShellMeasurable : MeasurableSet shell := by
      have hPositive : MeasurableSet {z : ℝ × Momentum | (0 : ℝ) < z.1} :=
        measurableSet_lt measurable_const measurable_fst
      have hMassSq : Continuous (fun z : ℝ × Momentum => z.1 ^ 2 - ‖z.2‖ ^ 2) :=
        (continuous_fst.pow 2).sub ((continuous_norm.comp continuous_snd).pow 2)
      have hNull : MeasurableSet {z : ℝ × Momentum | z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} :=
        (isClosed_eq hMassSq continuous_const).measurableSet
      exact hPositive.inter hNull
    change (ν : Measure (ℝ × Momentum)).real shell = _
    rw [hPointMass, Measure.real, hPush, Measure.map_apply hEmbed hShellMeasurable, goldstone_sector_shell_preimage pLimit hNonzero]
    rfl
  · rw [hPointMass]
    exact hAtom

end Coelestis.QuantumFieldTheory
