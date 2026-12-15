import Mathlib
import ChemPaperLib.ComputationalChemistry.MolecularDynamics

/-!
# MD-15 · Hybrid (Hamiltonian) Monte Carlo: detailed balance and invariance

**Theory.** Duane, Kennedy, Pendleton and Roweth (1987) sample the canonical density
`π(q, p) ∝ exp(−H(q, p))` by alternating (i) a fresh draw of the momenta from their Gaussian
(Maxwell–Boltzmann) law and (ii) a Metropolis move whose proposal is a numerical trajectory of
`L` velocity-Verlet steps followed by a momentum flip. The move is exact (no time-step bias)
because the integrator preserves phase-space volume and is time-reversible.

**Setting and version chosen.** The measure-theoretic version, on the phase space
`Phase ι = ℝⁿ × ℝⁿ` (positions × momenta, `ι` a finite index set) with Lebesgue measure; the
target is the measure `π = exp(−H) dq dp` (`boltzmannMeasure`, temperature absorbed into `H`).
It is left unnormalised; `metropolisKernel_isReversible_smul` shows detailed balance holds for
every constant multiple, in particular for `π / Z` whenever `Z` is finite. Momentum flip
`R(q, p) = (q, −p)` is FormalChem's `momFlip`, velocity Verlet is FormalChem's `verletStep`
(the import behind MD-02). Markov kernels, reversibility (`Kernel.IsReversible`: for measurable
`A, B`, `∫_A K(x, B) dπ = ∫_B K(x, A) dπ`) and invariance (`Kernel.Invariant`: `π.bind K = π`)
are Mathlib's.

**Results.**
* General warm-up (any measure space `(α, μ)`): if the proposal `S` is a measurable involution
  (`S ∘ S = id`) preserving `μ`, then the kernel
  `K(x, ·) = a(x) δ_{S x} + (1 − a(x)) δ_x`, `a(x) = min(1, exp(H x − H(S x)))`,
  is reversible w.r.t. `exp(−H) μ` (`metropolisKernel_isReversible`, MD-15.1). With counting
  measure this is the finite/discrete case.
* `hmc_isReversible` (MD-15.2): for any measurable `Φ : Phase ι → Phase ι` that preserves Lebesgue
  measure and satisfies `R ∘ Φ ∘ R ∘ Φ = id` (equivalently `R ∘ Φ ∘ R = Φ⁻¹`; this forces `Φ` to
  be a bijection), the accept/reject kernel with proposal `R ∘ Φ` is reversible w.r.t.
  `exp(−H) dq dp`. `hmc_isReversible_of_equiv` states the same for a measurable bijection with
  `R ∘ Φ ∘ R = Φ⁻¹` literally. If `H ∘ R = H`, the acceptance is the textbook
  `min(1, exp(H x − H(Φ x)))` (`hmcAccept_hmcProposal`); detailed balance itself does not need it.
* `momentumRefresh_invariant` (MD-15.3): if `H(q, p) = U(q) + K(p)` and momenta are redrawn from
  `exp(−K)/Z_K` (`0 < Z_K < ∞`), the refresh kernel leaves `π` invariant; `hmcKernel_invariant`
  (MD-15.4): the full step (refresh, then accept/reject) leaves `π` invariant.
* Velocity Verlet: each kick and drift is a shear, so one Verlet step preserves Lebesgue measure
  for every measurable force field and every mass vector (`verletStep_measurePreserving`,
  MD-15.5); `L` steps are reversible (`verletIterate_reversible`), from MD-02's
  `verletStep_reversible` and `verletStep_momFlip_symm`. Hence `hmcVerlet_isReversible` and the
  headline `hmcVerlet_gaussian_invariant` (MD-15.6): with `K(p) = Σᵢ pᵢ²/(2mᵢ)`, `mᵢ > 0` (Gaussian
  momenta; `Z_K` is shown finite and nonzero) and any measurable `U`, HMC with `L` Verlet steps of
  any size `h` leaves `π ∝ exp(−H)` invariant. The force `F` need not equal `−∇U`: because the
  Metropolis correction uses the true Hamiltonian `H`, changing `F` changes proposal efficiency
  but does not bias the stationary law; it need not lower the acceptance rate in every instance.

**Not covered.** Ergodicity, irreducibility or convergence of the chain; randomised step sizes or
trajectory lengths; partial momentum refreshment; constrained or non-Euclidean phase spaces;
the symplectic (rather than volume-preserving) structure, which is not needed here.

**Proof sketch.** The density times acceptance, `exp(−H x) a(x) = min(exp(−H x), exp(−H(S x)))`,
is symmetric under `x ↦ S x`; substituting `x = S y` (measure preserving, `S ∘ S = id`) swaps
the roles of `A` and `B` in the accepted part, while the rejected part is symmetric trivially.
Reversibility gives invariance; refreshment preserves any product `ρ ⊗ ν` with `ν` a probability
measure, and `exp(−U − K) dq dp = Z_K · (exp(−U) dq) ⊗ ν`. Catalogue id MD-15 (MD-15.1–MD-15.6).
-/

namespace Coelestis.ClassicalDynamics

open MeasureTheory ProbabilityTheory ChemPaperLib.ComputationalChemistry.MolecularDynamics
open scoped ENNReal

noncomputable section

/-! ### Deterministic-proposal Metropolis kernel on a general measure space -/

section General

variable {α : Type*} [MeasurableSpace α]

/-- Metropolis acceptance probability `a(x) = min(1, exp(H(x) − H(S x)))` of the proposal `S x`. -/
def hmcAccept (H : α → ℝ) (S : α → α) (x : α) : ℝ := min 1 (Real.exp (H x - H (S x)))

/-- The unnormalised Boltzmann measure `exp(−H) · μ` (temperature absorbed into `H`). -/
def boltzmannMeasure (μ : Measure α) (H : α → ℝ) : Measure α :=
  μ.withDensity fun x => ENNReal.ofReal (Real.exp (-H x))

omit [MeasurableSpace α] in
theorem hmcAccept_nonneg (H : α → ℝ) (S : α → α) (x : α) : 0 ≤ hmcAccept H S x :=
  le_min zero_le_one (Real.exp_pos _).le

omit [MeasurableSpace α] in
theorem hmcAccept_le_one (H : α → ℝ) (S : α → α) (x : α) : hmcAccept H S x ≤ 1 :=
  min_le_left _ _

theorem measurable_hmcAccept {H : α → ℝ} {S : α → α} (hH : Measurable H) (hS : Measurable S) :
    Measurable (hmcAccept H S) :=
  measurable_const.min (hH.sub (hH.comp hS)).exp

/-- The Metropolis kernel with deterministic proposal `S`: from `x` jump to `S x` with probability
`a(x)`, otherwise stay at `x`:  `K(x, ·) = a(x) δ_{S x} + (1 − a(x)) δ_x`. -/
def metropolisKernel {H : α → ℝ} {S : α → α} (hH : Measurable H) (hS : Measurable S) :
    Kernel α α where
  toFun x := ENNReal.ofReal (hmcAccept H S x) • Measure.dirac (S x) +
    ENNReal.ofReal (1 - hmcAccept H S x) • Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hB, smul_eq_mul]
    have ha := measurable_hmcAccept hH hS
    exact (ENNReal.measurable_ofReal.comp ha).mul
        ((measurable_const.indicator hB).comp hS) |>.add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub ha)).mul
        (measurable_const.indicator hB))

theorem metropolisKernel_apply {H : α → ℝ} {S : α → α} (hH : Measurable H) (hS : Measurable S)
    (x : α) {B : Set α} (hB : MeasurableSet B) :
    metropolisKernel hH hS x B =
      ENNReal.ofReal (hmcAccept H S x) * B.indicator 1 (S x) +
        ENNReal.ofReal (1 - hmcAccept H S x) * B.indicator 1 x := by
  change (ENNReal.ofReal (hmcAccept H S x) • Measure.dirac (S x) +
    ENNReal.ofReal (1 - hmcAccept H S x) • Measure.dirac x) B = _
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hB, smul_eq_mul]

instance isMarkovKernel_metropolisKernel {H : α → ℝ} {S : α → α} (hH : Measurable H)
    (hS : Measurable S) : IsMarkovKernel (metropolisKernel hH hS) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [metropolisKernel_apply hH hS x MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (hmcAccept_nonneg H S x) (sub_nonneg.2 (hmcAccept_le_one H S x))]
  simp

omit [MeasurableSpace α] in
/-- The key pointwise identity: `exp(−H x) · a(x) = min(exp(−H x), exp(−H(S x)))`. -/
theorem exp_mul_hmcAccept (H : α → ℝ) (S : α → α) (x : α) :
    Real.exp (-H x) * hmcAccept H S x = min (Real.exp (-H x)) (Real.exp (-H (S x))) := by
  rw [hmcAccept, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  congr 2
  ring

/-- **Detailed balance** of the deterministic-proposal Metropolis kernel: if the proposal `S` is
an involution (`S ∘ S = id`) that preserves the reference measure `μ`, then the Metropolis kernel
is reversible with respect to the Boltzmann measure `exp(−H) μ`. -/
theorem metropolisKernel_isReversible (μ : Measure α) {H : α → ℝ} {S : α → α}
    (hH : Measurable H) (hS : Measurable S) (hμ : MeasurePreserving S μ μ)
    (hInv : ∀ x, S (S x) = x) :
    (metropolisKernel hH hS).IsReversible (boltzmannMeasure μ H) := by
  intro A B hA hB
  set w : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-H x)) with hw_def
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (hH.neg.exp)
  have ha := measurable_hmcAccept hH hS
  -- the symmetric weight `g(x) = min(e^{-H x}, e^{-H(S x)})`
  set g : α → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (min (Real.exp (-H x)) (Real.exp (-H (S x)))) with hg_def
  have hgS : ∀ x, g (S x) = g x := fun x => by simp only [hg_def, hInv, min_comm]
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp ((hH.neg.exp).min ((hH.comp hS).neg.exp))
  set r : α → ℝ≥0∞ := fun x => w x * ENNReal.ofReal (1 - hmcAccept H S x) with hr_def
  have hr : Measurable r :=
    hw.mul (ENNReal.measurable_ofReal.comp (measurable_const.sub ha))
  have key : ∀ (C D : Set α), MeasurableSet C → MeasurableSet D →
      ∫⁻ x in C, metropolisKernel hH hS x D ∂(boltzmannMeasure μ H) =
        ∫⁻ x, C.indicator 1 x * D.indicator 1 (S x) * g x ∂μ +
          ∫⁻ x, C.indicator 1 x * D.indicator 1 x * r x ∂μ := by
    intro C D hC hD
    have hK : Measurable fun x => metropolisKernel hH hS x D :=
      (metropolisKernel hH hS).measurable_coe hD
    rw [boltzmannMeasure, restrict_withDensity hC,
      lintegral_withDensity_eq_lintegral_mul _ hw hK, ← lintegral_indicator hC,
      ← lintegral_add_left]
    · refine lintegral_congr fun x => ?_
      have hwa : w x * ENNReal.ofReal (hmcAccept H S x) = g x := by
        simp only [hw_def, hg_def]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, exp_mul_hmcAccept]
      by_cases hxC : x ∈ C
      · rw [Set.indicator_of_mem hxC, Set.indicator_of_mem hxC, Pi.mul_apply,
          metropolisKernel_apply hH hS x hD, Pi.one_apply, one_mul, one_mul, ← hwa]
        simp only [hr_def]
        ring
      · simp [Set.indicator_of_notMem hxC]
    · exact (((measurable_const.indicator hC).mul
        ((measurable_const.indicator hD).comp hS)).mul hg)
  rw [key A B hA hB, key B A hB hA]
  congr 1
  · rw [← hμ.lintegral_comp]
    · refine lintegral_congr fun x => ?_
      simp only [hInv, hgS]
      ring
    · exact ((measurable_const.indicator hA).mul
        ((measurable_const.indicator hB).comp hS)).mul hg
  · refine lintegral_congr fun x => ?_
    ring

/-- Detailed balance survives normalisation: the same holds for `c · exp(−H) μ`, e.g.
`c = 1/Z` with `Z = ∫ exp(−H) dμ`. -/
theorem metropolisKernel_isReversible_smul (μ : Measure α) {H : α → ℝ} {S : α → α}
    (hH : Measurable H) (hS : Measurable S) (hμ : MeasurePreserving S μ μ)
    (hInv : ∀ x, S (S x) = x) (c : ℝ≥0∞) :
    (metropolisKernel hH hS).IsReversible (c • boltzmannMeasure μ H) := by
  intro A B hA hB
  rw [Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, metropolisKernel_isReversible μ hH hS hμ hInv hA hB]

/-- Stationarity: the Metropolis kernel leaves the Boltzmann measure invariant. -/
theorem metropolisKernel_invariant (μ : Measure α) {H : α → ℝ} {S : α → α}
    (hH : Measurable H) (hS : Measurable S) (hμ : MeasurePreserving S μ μ)
    (hInv : ∀ x, S (S x) = x) :
    (metropolisKernel hH hS).Invariant (boltzmannMeasure μ H) :=
  (metropolisKernel_isReversible μ hH hS hμ hInv).invariant

end General

/-! ### Hybrid Monte Carlo on the phase space `ℝⁿ × ℝⁿ` with Lebesgue measure -/

section Phase

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem measurable_momFlip : Measurable (momFlip : Phase ι → Phase ι) :=
  measurable_fst.prodMk measurable_snd.neg

omit [Fintype ι] in
theorem momFlip_momFlip (z : Phase ι) : momFlip (momFlip z) = z := by
  simp [momFlip]

/-- The momentum flip `R(q, p) = (q, −p)` preserves Lebesgue measure. -/
theorem momFlip_measurePreserving :
    MeasurePreserving (momFlip : Phase ι → Phase ι) volume volume :=
  (MeasurePreserving.id (volume : Measure (ι → ℝ))).prod (Measure.measurePreserving_neg volume)

/-- The HMC proposal: integrate with `Φ`, then flip the momenta, `x ↦ R (Φ x)`. -/
def hmcProposal (Φ : Phase ι → Phase ι) : Phase ι → Phase ι := fun z => momFlip (Φ z)

/-- The HMC accept/reject kernel: propose `R (Φ x)`, accept with probability
`min(1, exp(H x − H(R(Φ x))))`, otherwise stay at `x`. -/
def hmcMetropolisKernel {H : Phase ι → ℝ} {Φ : Phase ι → Phase ι} (hH : Measurable H)
    (hΦ : Measurable Φ) : Kernel (Phase ι) (Phase ι) :=
  metropolisKernel (S := hmcProposal Φ) hH ((measurable_fst.prodMk measurable_snd.neg).comp hΦ)

omit [Fintype ι] in
/-- With a flip-symmetric Hamiltonian the acceptance probability is the textbook
`min(1, exp(H x − H(Φ x)))`. -/
theorem hmcAccept_hmcProposal {H : Phase ι → ℝ} (Φ : Phase ι → Phase ι)
    (hHflip : ∀ z, H (momFlip z) = H z) (z : Phase ι) :
    hmcAccept H (hmcProposal Φ) z = min 1 (Real.exp (H z - H (Φ z))) := by
  simp only [hmcAccept, hmcProposal, hHflip]

/-- **Detailed balance of the HMC accept/reject step.** If the integrator `Φ` preserves Lebesgue
measure and is time-reversible in the sense `R ∘ Φ ∘ R ∘ Φ = id` (i.e. `R ∘ Φ ∘ R = Φ⁻¹`), the
kernel is reversible with respect to `exp(−H) dq dp`. -/
theorem hmc_isReversible {H : Phase ι → ℝ} {Φ : Phase ι → Phase ι} (hH : Measurable H)
    (hΦ : MeasurePreserving Φ volume volume)
    (hRev : ∀ z, momFlip (Φ (momFlip (Φ z))) = z) :
    (hmcMetropolisKernel hH hΦ.measurable).IsReversible (boltzmannMeasure volume H) :=
  metropolisKernel_isReversible volume hH _ (momFlip_measurePreserving.comp hΦ) hRev

/-- The same, with the integrator given as a measurable bijection `Φ` with `R ∘ Φ ∘ R = Φ⁻¹`. -/
theorem hmc_isReversible_of_equiv {H : Phase ι → ℝ} (Φ : Phase ι ≃ᵐ Phase ι) (hH : Measurable H)
    (hΦ : MeasurePreserving Φ volume volume)
    (hRev : ∀ z, momFlip (Φ (momFlip z)) = Φ.symm z) :
    (hmcMetropolisKernel hH hΦ.measurable).IsReversible (boltzmannMeasure volume H) :=
  hmc_isReversible hH hΦ fun z => by rw [hRev, Φ.symm_apply_apply]

/-- Momentum refresh: keep `q`, draw a fresh momentum from `ν`. -/
def momentumRefresh (ν : Measure (ι → ℝ)) [SFinite ν] : Kernel (Phase ι) (Phase ι) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ Kernel.const (Phase ι) ν

/-- The momentum normalising constant `Z_K = ∫ exp(−K(p)) dp`. -/
def kineticZ (K : (ι → ℝ) → ℝ) : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (Real.exp (-K p))

/-- The momentum law with density `exp(−K(p)) / Z_K`. For `K(p) = Σᵢ pᵢ²/(2mᵢ)` this is the
Gaussian (Maxwell–Boltzmann) distribution. -/
def kineticLaw (K : (ι → ℝ) → ℝ) : Measure (ι → ℝ) :=
  (kineticZ K)⁻¹ • (volume : Measure (ι → ℝ)).withDensity fun p => ENNReal.ofReal (Real.exp (-K p))

instance (K : (ι → ℝ) → ℝ) : SFinite (kineticLaw K) := by
  unfold kineticLaw; infer_instance

theorem kineticLaw_isProbabilityMeasure {K : (ι → ℝ) → ℝ} (hZ0 : kineticZ K ≠ 0)
    (hZtop : kineticZ K ≠ ∞) : IsProbabilityMeasure (kineticLaw K) := by
  constructor
  rw [kineticLaw, FunLike.coe_smul, Pi.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

/-- Refreshing the momentum leaves every product measure `ρ ⊗ ν` invariant. -/
theorem momentumRefresh_invariant_prod (ρ : Measure (ι → ℝ)) [SFinite ρ] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] : (momentumRefresh ν).Invariant (ρ.prod ν) := by
  unfold Kernel.Invariant
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.prod_apply hs]
  have hf : Measurable fun q => ν (Prod.mk q ⁻¹' s) := measurable_measure_prodMk_left hs
  have hrw : ∀ z : Phase ι, momentumRefresh ν z s = ν (Prod.mk z.1 ⁻¹' s) := fun z => by
    rw [momentumRefresh, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs]
  simp_rw [hrw]
  rw [lintegral_prod (fun z : (ι → ℝ) × (ι → ℝ) => ν (Prod.mk z.1 ⁻¹' s))
    (hf.comp measurable_fst).aemeasurable]
  simp

/-- **Momentum refresh preserves the canonical density** when `H(q, p) = U(q) + K(p)` and momenta
are drawn from `exp(−K)/Z_K`. -/
theorem momentumRefresh_invariant {U K : (ι → ℝ) → ℝ} {H : Phase ι → ℝ} (hU : Measurable U)
    (hK : Measurable K) (hHsplit : ∀ z, H z = U z.1 + K z.2) (hZ0 : kineticZ K ≠ 0)
    (hZtop : kineticZ K ≠ ∞) :
    (momentumRefresh (kineticLaw K)).Invariant (boltzmannMeasure volume H) := by
  have := kineticLaw_isProbabilityMeasure hZ0 hZtop
  have heU : Measurable fun q : ι → ℝ => ENNReal.ofReal (Real.exp (-U q)) :=
    ENNReal.measurable_ofReal.comp hU.neg.exp
  have heK : Measurable fun p : ι → ℝ => ENNReal.ofReal (Real.exp (-K p)) :=
    ENNReal.measurable_ofReal.comp hK.neg.exp
  have hπ : boltzmannMeasure volume H =
      (kineticZ K • (volume : Measure (ι → ℝ)).withDensity
        fun q => ENNReal.ofReal (Real.exp (-U q))).prod (kineticLaw K) := by
    rw [Measure.prod_smul_left, ← Measure.prod_smul_right, kineticLaw, smul_smul,
      ENNReal.mul_inv_cancel hZ0 hZtop, one_smul, prod_withDensity heU heK,
      ← Measure.volume_eq_prod, boltzmannMeasure]
    congr 1
    funext z
    rw [hHsplit, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hπ]
  exact momentumRefresh_invariant_prod _ _

instance {H : Phase ι → ℝ} {Φ : Phase ι → Phase ι} (hH : Measurable H) (hΦ : Measurable Φ) :
    IsMarkovKernel (hmcMetropolisKernel hH hΦ) := by
  unfold hmcMetropolisKernel; exact isMarkovKernel_metropolisKernel _ _

/-- One full HMC step: refresh the momentum from `exp(−K)/Z_K`, then the accept/reject move with
proposal `R ∘ Φ`. -/
def hmcKernel {H : Phase ι → ℝ} {Φ : Phase ι → Phase ι} (hH : Measurable H) (hΦ : Measurable Φ)
    (K : (ι → ℝ) → ℝ) : Kernel (Phase ι) (Phase ι) :=
  hmcMetropolisKernel hH hΦ ∘ₖ momentumRefresh (kineticLaw K)

/-- **The full HMC step leaves `π ∝ exp(−H)` invariant.** -/
theorem hmcKernel_invariant {U K : (ι → ℝ) → ℝ} {H : Phase ι → ℝ} {Φ : Phase ι → Phase ι}
    (hU : Measurable U) (hK : Measurable K) (hH : Measurable H)
    (hHsplit : ∀ z, H z = U z.1 + K z.2) (hZ0 : kineticZ K ≠ 0) (hZtop : kineticZ K ≠ ∞)
    (hΦ : MeasurePreserving Φ volume volume)
    (hRev : ∀ z, momFlip (Φ (momFlip (Φ z))) = z) :
    (hmcKernel hH hΦ.measurable K).Invariant (boltzmannMeasure volume H) :=
  (hmc_isReversible hH hΦ hRev).invariant.comp (momentumRefresh_invariant hU hK hHsplit hZ0 hZtop)

/-! ### Velocity Verlet as the HMC integrator (MD-02) -/

/-- A momentum kick `(q, p) ↦ (q, p + τ F(q))` preserves Lebesgue measure. -/
theorem kickStep_measurePreserving {F : (ι → ℝ) → (ι → ℝ)} (hF : Measurable F) (τ : ℝ) :
    MeasurePreserving (kickStep F τ) volume volume :=
  (MeasurePreserving.id (volume : Measure (ι → ℝ))).skew_product
    (g := fun q p => p + τ • F q) (measurable_snd.add ((hF.comp measurable_fst).const_smul τ))
    (Filter.Eventually.of_forall fun q => (measurePreserving_add_right volume (τ • F q)).map_eq)

/-- A position drift `(q, p) ↦ (q + τ p/m, p)` preserves Lebesgue measure. -/
theorem driftStep_measurePreserving (m : ι → ℝ) (τ : ℝ) :
    MeasurePreserving (driftStep m τ : Phase ι → Phase ι) volume volume := by
  have hG : MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) =>
      (z.1, z.2 + τ • (fun i => z.1 i / m i))) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (ι → ℝ))).skew_product
      (g := fun p q => q + τ • (fun i => p i / m i))
      (by fun_prop)
      (Filter.Eventually.of_forall fun p =>
        (measurePreserving_add_right volume (τ • fun i => p i / m i)).map_eq)
  have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure (ι → ℝ)))
    (ν := (volume : Measure (ι → ℝ))))
  have heq : (driftStep m τ : Phase ι → Phase ι) =
      Prod.swap ∘ (fun z : (ι → ℝ) × (ι → ℝ) => (z.1, z.2 + τ • (fun i => z.1 i / m i))) ∘
        Prod.swap := by
    funext z; rfl
  rw [heq]
  exact hsw.comp (hG.comp hsw)

/-- One velocity-Verlet step (FormalChem `verletStep`, MD-02) preserves Lebesgue measure, for any
measurable force field. -/
theorem verletStep_measurePreserving (m : ι → ℝ) {F : (ι → ℝ) → (ι → ℝ)} (hF : Measurable F)
    (h : ℝ) : MeasurePreserving (verletStep m F h) volume volume :=
  (kickStep_measurePreserving hF (h / 2)).comp
    ((driftStep_measurePreserving m h).comp (kickStep_measurePreserving hF (h / 2)))

omit [Fintype ι] in
theorem momFlip_verletStep (m : ι → ℝ) (F : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (z : Phase ι) :
    momFlip (verletStep m F h z) = verletStep m F (-h) (momFlip z) := by
  have h1 := verletStep_momFlip_symm m F h (verletStep m F (-h) (momFlip z))
  have h2 : verletStep m F h (verletStep m F (-h) (momFlip z)) = momFlip z := by
    simpa using verletStep_reversible m F (-h) (momFlip z)
  rwa [h2, momFlip_momFlip] at h1

omit [Fintype ι] in
/-- `L` velocity-Verlet steps are time-reversible: `R ∘ Φᴸ ∘ R ∘ Φᴸ = id`. -/
theorem verletIterate_reversible (m : ι → ℝ) (F : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (L : ℕ)
    (z : Phase ι) :
    momFlip ((verletStep m F h)^[L] (momFlip ((verletStep m F h)^[L] z))) = z := by
  have hsc : Function.Semiconj momFlip (verletStep m F h) (verletStep m F (-h)) :=
    momFlip_verletStep m F h
  have hli : Function.LeftInverse (verletStep m F (-h)) (verletStep m F h) :=
    verletStep_reversible m F h
  rw [(hsc.iterate_right L) _, momFlip_momFlip]
  exact (hli.iterate L) z

/-- **HMC with `L` velocity-Verlet steps** of size `h` (any masses, any measurable force `F`,
not necessarily `−∇U`) satisfies detailed balance with respect to `exp(−H) dq dp`. -/
theorem hmcVerlet_isReversible {H : Phase ι → ℝ} (hH : Measurable H) (m : ι → ℝ)
    {F : (ι → ℝ) → (ι → ℝ)} (hF : Measurable F) (h : ℝ) (L : ℕ) :
    (hmcMetropolisKernel hH ((verletStep_measurePreserving m hF h).iterate L).measurable).IsReversible
      (boltzmannMeasure volume H) :=
  hmc_isReversible hH ((verletStep_measurePreserving m hF h).iterate L)
    (verletIterate_reversible m F h L)


/-! ### Gaussian (Maxwell–Boltzmann) momenta -/

/-- Kinetic energy `K(p) = Σᵢ pᵢ² / (2 mᵢ)`. -/
def kineticEnergy (m : ι → ℝ) (p : ι → ℝ) : ℝ := ∑ i, p i ^ 2 / (2 * m i)

theorem measurable_kineticEnergy (m : ι → ℝ) : Measurable (kineticEnergy m) :=
  Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).pow_const 2).div_const _

theorem kineticZ_ne_zero {K : (ι → ℝ) → ℝ} (hK : Measurable K) : kineticZ K ≠ 0 := by
  have hf : Measurable fun p => ENNReal.ofReal (Real.exp (-K p)) :=
    ENNReal.measurable_ofReal.comp hK.neg.exp
  refine ((lintegral_pos_iff_support hf).2 ?_).ne'
  have hsupp : Function.support (fun p => ENNReal.ofReal (Real.exp (-K p))) = Set.univ := by
    ext p; simp [Real.exp_pos]
  rw [hsupp]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- For positive masses the Gaussian normalising constant is finite. -/
theorem kineticZ_kineticEnergy_ne_top {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    kineticZ (kineticEnergy m) ≠ ∞ := by
  have hint : Integrable (fun p : ι → ℝ => ∏ i, Real.exp (-(1 / (2 * m i)) * p i ^ 2)) volume :=
    Integrable.fintype_prod (f := fun i (x : ℝ) => Real.exp (-(1 / (2 * m i)) * x ^ 2))
      fun i => integrable_exp_neg_mul_sq (by have := hm i; positivity)
  have heq : ∀ p : ι → ℝ, Real.exp (-kineticEnergy m p) =
      ∏ i, Real.exp (-(1 / (2 * m i)) * p i ^ 2) := by
    intro p
    rw [← Real.exp_sum, kineticEnergy, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [kineticZ, heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun p => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

/-- **Hybrid Monte Carlo (Duane–Kennedy–Pendleton–Roweth).** For `H(q, p) = U(q) + Σᵢ pᵢ²/(2mᵢ)`
with positive masses and any measurable potential `U`, one HMC step — draw Gaussian momenta,
run `L` velocity-Verlet steps of size `h` with any measurable force field `F`, flip the momenta,
accept with probability `min(1, exp(H x − H x'))` — leaves `π ∝ exp(−H) dq dp` invariant. -/
theorem hmcVerlet_gaussian_invariant {U : (ι → ℝ) → ℝ} {H : Phase ι → ℝ} (hU : Measurable U)
    (hH : Measurable H) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (hHsplit : ∀ z, H z = U z.1 + kineticEnergy m z.2)
    {F : (ι → ℝ) → (ι → ℝ)} (hF : Measurable F) (h : ℝ) (L : ℕ) :
    (hmcKernel hH ((verletStep_measurePreserving m hF h).iterate L).measurable
      (kineticEnergy m)).Invariant (boltzmannMeasure volume H) :=
  hmcKernel_invariant hU (measurable_kineticEnergy m) hH hHsplit
    (kineticZ_ne_zero (measurable_kineticEnergy m)) (kineticZ_kineticEnergy_ne_top hm)
    ((verletStep_measurePreserving m hF h).iterate L) (verletIterate_reversible m F h L)

end Phase

end

end Coelestis.ClassicalDynamics
