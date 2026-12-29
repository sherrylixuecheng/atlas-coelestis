import Coelestis.Spectroscopy.FermiGoldenRule
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# SP-13 · Quantum dipole line shape for a finite-dimensional system (proof)

**Theory.** In linear response the absorption line shape is the Fourier transform of the thermal
dipole autocorrelation `C(t) = Tr(ρ μ(t) μ)`, with `ρ = e^{-βH}/Z` and the Heisenberg dipole
`μ(t) = e^{iHt} μ e^{-iHt}` (ħ = 1). For a finite-dimensional system the spectrum is a finite set
of delta lines at the Bohr frequencies, the weak-drive (first-order, rotating-wave) absorption
rate is the spectral weight of `C` (Fermi's golden rule), and the line weights obey detailed
balance `S(-ω) = e^{-βω} S(ω)` (the KMS condition).

**Setting and assumptions.** `n` is a finite index type; `H` is given with a unitary
diagonalization `H = U diag(E) Uᴴ` (every Hermitian matrix has one, Mathlib's
`Matrix.IsHermitian.spectral_theorem`); `μ` is Hermitian; `β` is any real number. The matrix
exponential is Mathlib's `NormedSpace.exp`. The drive is the rotating-wave absorption term
`V(s) = F e^{-iωs} μ`, treated to first order in the Dyson series; the operator `K(T)` is that
first-order term, and the transition probability is `Tr(ρ K(T)ᴴ K(T))`.

**Which version.** Spectrum: a finite measure `S` (SP-13.16), whose atoms are the line weights
(`dipoleSpectralMeasure_singleton`); the Fourier transform of `C` at `ω` in the almost-periodic sense (long-time average,
SP-13.17). Golden rule: the rate per unit time averaged against a probe profile `φ` of the drive
frequency (SP-13.20). The unaveraged rate at an exactly resonant discrete line grows like `T`
and has no finite limit, so a window (or broadening) is necessary. Detailed balance: `dipoleLineWeight_kms`/SP-13.18.

**Not covered.** Infinite-dimensional or continuous-spectrum Hamiltonians, the derivation of the
first-order Dyson term from the Schrödinger equation (SP-05.1 does this for bounded operators),
non-rotating-wave terms, saturation, and the time-domain KMS identity `C(t - iβ) = C(-t)`.

**Proof sketch.** Conjugating by `U` turns every exponential into a diagonal matrix
(`Matrix.exp_conj`, `Matrix.exp_diagonal`); the trace then expands into the Bohr sum, and
`M_ba = conj M_ab` gives `|M_ab|²`. Integrating the Bohr sum against Diracs gives the measure;
uniqueness is `Measure.ext_of_charFun`. Each phase integral `∫₀ᵀ e^{iΔt} dt` is `T` at `Δ = 0` and
bounded by `2/|Δ|` otherwise. Detailed balance reindexes `(a,b) ↦ (b,a)` and uses
`p_b = e^{-β(E_b - E_a)} p_a`. The golden rule reduces each line to SP-05.6
(`tendsto_transitionRate_frequency`) after the substitution `ω ↦ (E_b - E_a) - ω`.

Catalogue id SP-13 (propositions SP-13.15–SP-13.20).
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix
open scoped Topology ComplexConjugate

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def heisenbergDipole (H μ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * μ *
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

noncomputable def gibbsState (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (trace (NormedSpace.exp ((-(β : ℂ)) • H)))⁻¹ • NormedSpace.exp ((-(β : ℂ)) • H)

noncomputable def thermalDipoleCorrelation (β : ℝ) (H μ : Matrix n n ℂ) (t : ℝ) : ℂ :=
  trace (gibbsState β H * heisenbergDipole H μ t * μ)

noncomputable def boltzmannWeight (β : ℝ) (E : n → ℝ) (a : n) : ℝ :=
  Real.exp (-β * E a) / ∑ c, Real.exp (-β * E c)

noncomputable def dipoleLineWeight (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (ω : ℝ) : ℝ :=
  ∑ a, ∑ b, if E b - E a = ω then boltzmannWeight β E a * ‖M a b‖ ^ 2 else 0

noncomputable def dipoleSpectralMeasure (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) : Measure ℝ :=
  ∑ a, ∑ b, (boltzmannWeight β E a * ‖M a b‖ ^ 2).toNNReal • Measure.dirac (E b - E a)

/-- First-order Dyson operator for the rotating-wave drive `V(s) = F e^{-iωs} μ`:
`K(T) = -i F ∫₀ᵀ e^{-iωs} μ(s) ds` (ħ = 1), defined entrywise. -/
noncomputable def firstOrderDysonOperator (H μ : Matrix n n ℂ) (F : ℂ) (ω T : ℝ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => -Complex.I * F *
    ∫ s in (0 : ℝ)..T, Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j

/-- Thermally averaged first-order transition probability `Tr(ρ K(T)ᴴ K(T))`. -/
noncomputable def thermalAbsorptionProbability (β : ℝ) (H μ : Matrix n n ℂ) (F : ℂ)
    (ω T : ℝ) : ℝ :=
  (trace (gibbsState β H * (firstOrderDysonOperator H μ F ω T)ᴴ *
    firstOrderDysonOperator H μ F ω T)).re

section
variable (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ)
include hU

private lemma unitary_star_mul : Uᴴ * U = 1 := by
  have := (Matrix.mem_unitaryGroup_iff' (A := U)).mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

private lemma unitary_mul_star : U * Uᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff (A := U)).mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

private lemma unitary_conj_mul (X Y : Matrix n n ℂ) :
    (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
  have h := unitary_star_mul U hU
  calc (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * Uᴴ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma unitary_conj_trace (X : Matrix n n ℂ) : trace (U * X * Uᴴ) = trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_star_mul U hU, Matrix.one_mul]

private lemma exp_smul_unitary_diag (E : n → ℝ) (c : ℂ) :
    NormedSpace.exp (c • (U * diagonal (fun a => (E a : ℂ)) * Uᴴ)) =
      U * diagonal (fun a => Complex.exp (c * E a)) * Uᴴ := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv (unitary_star_mul U hU)
  have hunit : IsUnit U :=
    ⟨⟨U, Uᴴ, unitary_mul_star U hU, unitary_star_mul U hU⟩, rfl⟩
  have hd : diagonal (fun a => c * (E a : ℂ)) = c • diagonal (fun a => (E a : ℂ)) := by
    rw [← diagonal_smul]; rfl
  have hsmul : c • (U * diagonal (fun a => (E a : ℂ)) * Uᴴ) =
      U * diagonal (fun a => c * (E a : ℂ)) * U⁻¹ := by
    rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul]
  have hexp : (NormedSpace.exp (fun a => c * (E a : ℂ)) : n → ℂ) =
      fun a => Complex.exp (c * E a) := by
    funext a; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv, hexp]

end

private lemma trace_diag_formula (p A B : n → ℂ) (M : Matrix n n ℂ) :
    trace (diagonal p * (diagonal A * M * diagonal B) * M) =
      ∑ a, ∑ b, p a * A a * M a b * B b * M b a := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

section
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

private lemma gibbsState_eq_diag :
    gibbsState β H = U * diagonal (fun a => (boltzmannWeight β E a : ℂ)) * Uᴴ := by
  unfold gibbsState
  rw [hH, exp_smul_unitary_diag U hU, unitary_conj_trace U hU, trace_diagonal,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  refine congrArg (· * Uᴴ) (congrArg (U * ·) (congrArg diagonal (funext fun a => ?_)))
  simp only [Pi.smul_apply, smul_eq_mul, boltzmannWeight, Complex.ofReal_div,
    Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

private lemma heisenbergDipole_eq_diag (t : ℝ) :
    heisenbergDipole H μ t =
      U * (diagonal (fun a => Complex.exp (Complex.I * t * E a)) * (Uᴴ * μ * U) *
        diagonal (fun a => Complex.exp (-(Complex.I * t) * E a))) * Uᴴ := by
  unfold heisenbergDipole
  have hμ : μ = U * (Uᴴ * μ * U) * Uᴴ := by
    simp only [← Matrix.mul_assoc, unitary_mul_star U hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, unitary_mul_star U hU, Matrix.mul_one]
  rw [hH, exp_smul_unitary_diag U hU, exp_smul_unitary_diag U hU]
  conv_lhs => rw [hμ]
  rw [unitary_conj_mul U hU, unitary_conj_mul U hU]

/-- **SP-13.15 · Thermal dipole correlation as a sum of Bohr lines.** For `H = U diag(E) Uᴴ`
with `U` unitary and a Hermitian dipole `μ`, write `M = Uᴴ μ U` (dipole in the energy basis) and
`p_a = e^{-βE_a}/Z`. Then `C(t) = Tr(ρ μ(t) μ) = Σ_{a,b} p_a |M_ab|² e^{-i(E_b - E_a)t}`. -/
theorem thermalDipoleCorrelation_eq_sum (hμ : μ.IsHermitian) (t : ℝ) :
    thermalDipoleCorrelation β H μ t =
      ∑ a, ∑ b, ((boltzmannWeight β E a * ‖(Uᴴ * μ * U) a b‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((t : ℂ) * ((E b - E a : ℝ) : ℂ) * Complex.I)) := by
  set M := Uᴴ * μ * U with hMdef
  have hM : M.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul U hμ
    simpa [hMdef] using this
  have hμ' : μ = U * M * Uᴴ := by
    rw [hMdef]
    simp only [← Matrix.mul_assoc, unitary_mul_star U hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, unitary_mul_star U hU, Matrix.mul_one]
  unfold thermalDipoleCorrelation
  rw [gibbsState_eq_diag β H U hU E hH, heisenbergDipole_eq_diag H μ U hU E hH t]
  rw [← hMdef]
  rw [hμ', unitary_conj_mul U hU]
  rw [unitary_conj_mul U hU, unitary_conj_trace U hU, trace_diag_formula]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hba : M b a = star (M a b) := (hM.apply b a).symm
  have hconj : M a b * star (M a b) = ((‖M a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (M a b) = conj (M a b) from rfl, Complex.mul_conj']; push_cast; ring
  rw [hba]
  calc (boltzmannWeight β E a : ℂ) * Complex.exp (Complex.I * t * E a) * M a b *
        Complex.exp (-(Complex.I * t) * E b) * star (M a b)
      = (boltzmannWeight β E a : ℂ) * (M a b * star (M a b)) *
          (Complex.exp (Complex.I * t * E a) * Complex.exp (-(Complex.I * t) * E b)) := by ring
    _ = _ := by
      rw [hconj, ← Complex.exp_add, show Complex.I * t * E a + -(Complex.I * t) * E b =
        -((t : ℂ) * ((E b - E a : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      push_cast; ring

end

omit [DecidableEq n] in
private lemma boltzmannWeight_nonneg (β : ℝ) (E : n → ℝ) (a : n) : 0 ≤ boltzmannWeight β E a :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

omit [DecidableEq n] in
private lemma boltzmannWeight_shift (β : ℝ) (E : n → ℝ) (a b : n) :
    boltzmannWeight β E b = Real.exp (-β * (E b - E a)) * boltzmannWeight β E a := by
  unfold boltzmannWeight
  rw [mul_div_assoc', ← Real.exp_add]
  ring_nf

instance dipoleSpectralMeasure_isFinite (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) :
    IsFiniteMeasure (dipoleSpectralMeasure β E M) := by
  unfold dipoleSpectralMeasure; infer_instance

omit [DecidableEq n] in
private lemma integral_dipoleSpectralMeasure (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (f : ℝ → ℂ) :
    ∫ ν, f ν ∂(dipoleSpectralMeasure β E M) =
      ∑ a, ∑ b, ((boltzmannWeight β E a * ‖M a b‖ ^ 2 : ℝ) : ℂ) * f (E b - E a) := by
  have hint : ∀ a b, Integrable f
      ((boltzmannWeight β E a * ‖M a b‖ ^ 2).toNNReal • Measure.dirac (E b - E a)) :=
    fun a b => (integrable_dirac eNorm_lt_top).smul_measure_nnreal
  unfold dipoleSpectralMeasure
  rw [integral_finsetSum_measure fun a _ => integrable_finsetSum_measure.2 fun b _ => hint a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum_measure fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal _
    (mul_nonneg (boltzmannWeight_nonneg β E a) (sq_nonneg _)), Complex.real_smul]

omit [DecidableEq n] in
/-- **Line weights.** The atom of `S` at a frequency `ω` is the line weight
`Σ_{a,b : E_b - E_a = ω} p_a |M_ab|²`. -/
theorem dipoleSpectralMeasure_singleton (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (ω : ℝ) :
    dipoleSpectralMeasure β E M {ω} = ENNReal.ofReal (dipoleLineWeight β E M ω) := by
  unfold dipoleSpectralMeasure dipoleLineWeight
  have hw : ∀ a b, 0 ≤ boltzmannWeight β E a * ‖M a b‖ ^ 2 :=
    fun a b => mul_nonneg (boltzmannWeight_nonneg β E a) (sq_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => by split_ifs <;> simp [hw a b]]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by split_ifs <;> simp [hw a b]]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton ω)]
  by_cases h : E b - E a = ω
  · simp [h, ENNReal.ofReal]
  · simp [h]

private lemma tendsto_inv_mul_timeIntegral (Δ : ℝ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * OscillatoryIntegral.timeIntegral Δ T) atTop
      (𝓝 (if Δ = 0 then 1 else 0)) := by
  split_ifs with hΔ
  · subst hΔ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [OscillatoryIntegral.timeIntegral_zero, inv_mul_cancel₀ (by exact_mod_cast hT.ne')]
  · have hb : ∀ T, ‖OscillatoryIntegral.timeIntegral Δ T‖ ≤ 2 / |Δ| := by
      intro T
      have h2 : ‖OscillatoryIntegral.timeIntegral Δ T‖ ^ 2 ≤ (2 / |Δ|) ^ 2 := by
        rw [OscillatoryIntegral.norm_timeIntegral_sq Δ T hΔ, div_pow, sq_abs]
        gcongr
        nlinarith [Real.sin_sq_le_one (Δ * T / 2)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
    have hlim : Tendsto (fun T : ℝ => (2 / |Δ|) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
      div_eq_inv_mul (2 / |Δ|) T]
    exact mul_le_mul_of_nonneg_left (hb T) (inv_nonneg.mpr hT.le)

omit [DecidableEq n] in
/-- **Detailed balance (KMS) for the line weights.** For a Hermitian `M`, the weight
at `-ω` is `e^{-βω}` times the weight at `ω`. -/
theorem dipoleLineWeight_kms (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (ω : ℝ) :
    dipoleLineWeight β E M (-ω) = Real.exp (-β * ω) * dipoleLineWeight β E M ω := by
  unfold dipoleLineWeight
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h', h, ↓reduceIte]
    rw [boltzmannWeight_shift β E y x, h, ← hM.apply x y, norm_star]
    ring
  · have h' : ¬ E y - E x = -ω := fun h'' => h (by linarith)
    simp only [h', h, ↓reduceIte, mul_zero]

omit [DecidableEq n] in
/-- **SP-13.18 · Detailed balance (KMS) for the spectral measure.**
`S{-ω} = e^{-βω} S{ω}` for every real `ω`. -/
theorem dipoleSpectralMeasure_kms (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (ω : ℝ) :
    dipoleSpectralMeasure β E M {-ω} =
      ENNReal.ofReal (Real.exp (-β * ω)) * dipoleSpectralMeasure β E M {ω} := by
  rw [dipoleSpectralMeasure_singleton, dipoleSpectralMeasure_singleton,
    dipoleLineWeight_kms β E M hM ω, ENNReal.ofReal_mul (Real.exp_pos _).le]

section
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

/-- **SP-13.16 · The spectrum of `C` is a finite sum of delta lines, and it is unique.**
`C(t) = ∫ e^{-itν} dS(ν)` with `S = Σ_{a,b} p_a |M_ab|² δ_{E_b - E_a}`, and any finite measure
with the same representation of `C` equals `S` (so `S` does not depend on the diagonalization). -/
theorem thermalDipoleCorrelation_spectralMeasure (hμ : μ.IsHermitian) :
    (∀ t : ℝ, thermalDipoleCorrelation β H μ t =
      ∫ ν, Complex.exp (-((t : ℂ) * (ν : ℂ) * Complex.I))
        ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U))) ∧
    ∀ S : Measure ℝ, IsFiniteMeasure S →
      (∀ t : ℝ, thermalDipoleCorrelation β H μ t =
        ∫ ν, Complex.exp (-((t : ℂ) * (ν : ℂ) * Complex.I)) ∂S) →
      S = dipoleSpectralMeasure β E (Uᴴ * μ * U) := by
  have hrep : ∀ t : ℝ, thermalDipoleCorrelation β H μ t =
      ∫ ν, Complex.exp (-((t : ℂ) * (ν : ℂ) * Complex.I))
        ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U)) := fun t => by
    rw [thermalDipoleCorrelation_eq_sum β H μ U hU E hH hμ, integral_dipoleSpectralMeasure]
  refine ⟨hrep, fun S hS hSrep => ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real]
  have key := (hSrep (-t)).symm.trans (hrep (-t))
  simpa [Complex.ofReal_neg, neg_mul, neg_neg] using key

/-- **SP-13.17 · The Fourier transform of `C` at `ω`, as a long-time average.**
`T⁻¹ ∫₀ᵀ e^{iωt} C(t) dt → Σ_{a,b : E_b - E_a = ω} p_a |M_ab|²` as `T → ∞`, for every real `ω`. -/
theorem thermalDipoleCorrelation_windowAverage (hμ : μ.IsHermitian) (ω : ℝ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, Complex.exp ((ω : ℂ) * t * Complex.I) * thermalDipoleCorrelation β H μ t)
      atTop (𝓝 (dipoleLineWeight β E (Uᴴ * μ * U) ω : ℂ)) := by
  set M := Uᴴ * μ * U with hMdef
  set w : n → n → ℂ := fun a b => ((boltzmannWeight β E a * ‖M a b‖ ^ 2 : ℝ) : ℂ) with hw
  have hEq : ∀ T : ℝ, (∫ t in (0 : ℝ)..T,
      Complex.exp ((ω : ℂ) * t * Complex.I) * thermalDipoleCorrelation β H μ t) =
      ∑ a, ∑ b, w a b * OscillatoryIntegral.timeIntegral (ω - (E b - E a)) T := by
    intro T
    simp_rw [thermalDipoleCorrelation_eq_sum β H μ U hU E hH hμ, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun a _ => ?_]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum fun b _ => ?_]
      · refine Finset.sum_congr rfl fun b _ => ?_
        unfold OscillatoryIntegral.timeIntegral
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hw, hMdef]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast; ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hlim := tendsto_finsetSum (Finset.univ : Finset n) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset n) fun b _ =>
      (tendsto_inv_mul_timeIntegral (ω - (E b - E a))).const_mul (w a b)
  have hval : (dipoleLineWeight β E M ω : ℂ) =
      ∑ a, ∑ b, w a b * (if ω - (E b - E a) = 0 then 1 else 0) := by
    unfold dipoleLineWeight
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : E b - E a = ω
    · have h' : ω - (E b - E a) = 0 := by rw [h, sub_self]
      simp [h, hw]
    · have h' : ω - (E b - E a) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, h']
  rw [hval]
  refine hlim.congr fun T => ?_
  rw [hEq T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end

private lemma trace_diag_conjTranspose_mul (p : n → ℂ) (K : Matrix n n ℂ) :
    trace (diagonal p * Kᴴ * K) = ∑ a, ∑ b, p a * (star (K b a) * K b a) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  ring

section
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

private lemma firstOrderDysonOperator_eq_diag (F : ℂ) (ω T : ℝ) :
    firstOrderDysonOperator H μ F ω T =
      U * Matrix.of (fun b a => firstOrderAmplitude 1 (F * (Uᴴ * μ * U) b a)
        (E b - E a - ω) T) * Uᴴ := by
  set M := Uᴴ * μ * U with hMdef
  have hX : ∀ s : ℝ, diagonal (fun a => Complex.exp (Complex.I * s * E a)) * M *
      diagonal (fun a => Complex.exp (-(Complex.I * s) * E a)) =
      Matrix.of fun c d => Complex.exp (Complex.I * s * E c) * M c d *
        Complex.exp (-(Complex.I * s) * E d) := by
    intro s; ext c d
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl
  have hs : ∀ s : ℝ, ∀ i j,
      Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j =
      ∑ d, ∑ c, (U i c * Uᴴ d j) *
        (M c d * Complex.exp (Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ))) := by
    intro s i j
    rw [heisenbergDipole_eq_diag H μ U hU E hH s, ← hMdef, hX s]
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    rw [show Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ) = Complex.I * s * E c +
        (-(Complex.I * s)) * E d + (-(Complex.I * ((ω * s : ℝ) : ℂ))) by push_cast; ring,
      Complex.exp_add, Complex.exp_add]
    ring
  have hI : (1 / (Complex.I * ((1 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.ofReal_one, mul_one, one_div, Complex.inv_I]
  ext i j
  simp only [firstOrderDysonOperator, Matrix.of_apply]
  simp_rw [hs _ i j]
  have hL : (∫ s in (0 : ℝ)..T, ∑ d, ∑ c, (U i c * Uᴴ d j) *
      (M c d * Complex.exp (Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ)))) =
      ∑ d, ∑ c, (U i c * Uᴴ d j) *
        ∫ s in (0 : ℝ)..T, M c d * Complex.exp (Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_finsetSum fun d _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_finsetSum fun c _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hR : (U * Matrix.of (fun b a => firstOrderAmplitude 1 (F * M b a) (E b - E a - ω) T) *
      Uᴴ) i j = ∑ d, ∑ c, (U i c * Uᴴ d j) *
        firstOrderAmplitude 1 (F * M c d) (E c - E d - ω) T := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold firstOrderAmplitude
  rw [hI]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- **SP-13.19 · First-order Dyson transition probability in the energy basis.** With
`K(T) = -iF ∫₀ᵀ e^{-iωs} μ(s) ds`, `Tr(ρ K(T)ᴴ K(T)) = Σ_{a,b} p_a |c_{b←a}(T)|²`, where
`c_{b←a}` is SP-05's first-order amplitude for the matrix element `F M_ba` and detuning
`E_b - E_a - ω` (ħ = 1). -/
theorem thermalAbsorptionProbability_eq_sum (F : ℂ) (ω T : ℝ) :
    thermalAbsorptionProbability β H μ F ω T =
      ∑ a, ∑ b, boltzmannWeight β E a *
        ‖firstOrderAmplitude 1 (F * (Uᴴ * μ * U) b a) (E b - E a - ω) T‖ ^ 2 := by
  set K' := Matrix.of (fun b a => firstOrderAmplitude 1 (F * (Uᴴ * μ * U) b a)
        (E b - E a - ω) T) with hK'
  unfold thermalAbsorptionProbability
  rw [gibbsState_eq_diag β H U hU E hH, firstOrderDysonOperator_eq_diag H μ U hU E hH,
    ← hK']
  have hct : (U * K' * Uᴴ)ᴴ = U * K'ᴴ * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hct, unitary_conj_mul U hU, unitary_conj_mul U hU, unitary_conj_trace U hU,
    trace_diag_conjTranspose_mul]
  have hterm : ∀ a b, (boltzmannWeight β E a : ℂ) * (star (K' b a) * K' b a) =
      ((boltzmannWeight β E a * ‖K' b a‖ ^ 2 : ℝ) : ℂ) := by
    intro a b
    rw [show star (K' b a) = conj (K' b a) from rfl, Complex.conj_mul']
    push_cast; ring
  simp only [hterm]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

omit [DecidableEq n] hU hH in
private lemma integral_dipoleSpectralMeasure_real (M : Matrix n n ℂ) (φ : ℝ → ℝ) :
    ∫ ν, φ ν ∂(dipoleSpectralMeasure β E M) =
      ∑ a, ∑ b, boltzmannWeight β E a * ‖M a b‖ ^ 2 * φ (E b - E a) := by
  have h := integral_dipoleSpectralMeasure β E M (fun ν => (φ ν : ℂ))
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **SP-13.20 · Golden-rule identification of the absorption rate with the spectrum of `C`.**
For a nonnegative, integrable, continuous probe profile `φ` of the drive frequency,
`T⁻¹ ∫ φ(ω) P(ω,T) dω → 2π |F|² ∫ φ dS` as `T → ∞`. The weak-drive absorption rate, averaged
over the probe window, therefore converges to `2π|F|²` times the spectral weight of `C` in that
window. -/
theorem thermalAbsorption_goldenRule (hμ : μ.IsHermitian) (F : ℂ) (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφc : Continuous φ) (hφ0 : ∀ ω, 0 ≤ φ ω) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, φ ω * thermalAbsorptionProbability β H μ F ω T)
      atTop (𝓝 (2 * Real.pi * ‖F‖ ^ 2 *
        ∫ ν, φ ν ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U)))) := by
  set M := Uᴴ * μ * U with hMdef
  have hM : M.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul U hμ
    simpa [hMdef] using this
  -- one transition line
  have hcont : ∀ (V : ℂ) (ν T : ℝ),
      Continuous fun ω : ℝ => firstOrderAmplitude 1 V (ν - ω) T := by
    intro V ν T
    unfold firstOrderAmplitude
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) 0 T)
  have hbound : ∀ (V : ℂ) (Δ T : ℝ), ‖firstOrderAmplitude 1 V Δ T‖ ^ 2 ≤ ‖V‖ ^ 2 * T ^ 2 := by
    intro V Δ T
    rw [normSq_firstOrderAmplitude]
    have hle : ‖OscillatoryIntegral.timeIntegral Δ T‖ ≤ |T| := by
      unfold OscillatoryIntegral.timeIntegral
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 1)
        (f := fun s : ℝ => Complex.exp (Complex.I * ((Δ * s : ℝ) : ℂ)))
        (fun s _ => by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
      simpa using this
    have h2 : ‖OscillatoryIntegral.timeIntegral Δ T‖ ^ 2 ≤ T ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [sq_abs] at this
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖V‖)
    simpa using this
  have hline : ∀ (V : ℂ) (ν : ℝ), Tendsto (fun T : ℝ =>
      (1 / T) * ∫ ω, φ ω * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2)
      atTop (𝓝 (2 * Real.pi * ‖V‖ ^ 2 * φ ν)) := by
    intro V ν
    have h := tendsto_transitionRate_frequency (hbar := 1) one_pos (fun _ => V)
      (fun x => φ (ν - x)) ((hφ.comp_sub_left ν).const_mul (‖V‖ ^ 2))
      continuousAt_const (hφc.comp (continuous_sub_left ν)).continuousAt
      (fun x => hφ0 (ν - x))
    simp only [sub_zero, one_pow, div_one] at h
    refine h.congr fun T => ?_
    congr 1
    rw [← integral_sub_left_eq_self (fun ω => φ ω * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2) volume ν]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [sub_sub_cancel]
    ring
  have hint : ∀ (V : ℂ) (ν T : ℝ),
      Integrable fun ω => φ ω * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2 := by
    intro V ν T
    refine hφ.mul_bdd (c := ‖V‖ ^ 2 * T ^ 2) ((hcont V ν T).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound V (ν - ω) T
  have hsplit : ∀ T : ℝ, ∫ ω, φ ω * thermalAbsorptionProbability β H μ F ω T =
      ∑ a, ∑ b, boltzmannWeight β E a *
        ∫ ω, φ ω * ‖firstOrderAmplitude 1 (F * M b a) ((E b - E a) - ω) T‖ ^ 2 := by
    intro T
    have hfun : (fun ω => φ ω * thermalAbsorptionProbability β H μ F ω T) =
        fun ω => ∑ a, ∑ b, boltzmannWeight β E a *
          (φ ω * ‖firstOrderAmplitude 1 (F * M b a) ((E b - E a) - ω) T‖ ^ 2) := by
      funext ω
      rw [thermalAbsorptionProbability_eq_sum β H μ U hU E hH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfun, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hint _ _ T).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hint _ _ T).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
  have hlim := tendsto_finsetSum (Finset.univ : Finset n) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset n) fun b _ =>
      (hline (F * M b a) (E b - E a)).const_mul (boltzmannWeight β E a)
  rw [integral_dipoleSpectralMeasure_real, Finset.mul_sum]
  have hval : ∀ a b, boltzmannWeight β E a * (2 * Real.pi * ‖F * M b a‖ ^ 2 * φ (E b - E a)) =
      2 * Real.pi * ‖F‖ ^ 2 * (boltzmannWeight β E a * ‖M a b‖ ^ 2 * φ (E b - E a)) := by
    intro a b
    rw [norm_mul, ← hM.apply a b, norm_star]
    ring
  simp only [hval, ← Finset.mul_sum] at hlim
  rw [← Finset.mul_sum]
  refine hlim.congr fun T => ?_
  rw [hsplit T]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end

end Coelestis.Spectroscopy
