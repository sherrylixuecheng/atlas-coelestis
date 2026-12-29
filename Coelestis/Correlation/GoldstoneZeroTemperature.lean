import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# CR-07 · Zero-temperature (Goldstone) limit of the finite linked-cluster free energy

**Theory.** Linked-cluster theorem, zero-temperature form (Goldstone 1957): the ground-state
energy shift `E₀(λ) − E₀(0)` of `H(λ) = H₀ + λV` is the `β → ∞` limit of the connected thermal
free energy `−β⁻¹ log (Tr e^{−βH(λ)} / Tr e^{−βH₀})`, whose Taylor coefficients in `λ` are
the connected Wick-diagram sums (CR-07.1/.2, LeanCondensedMatter).

**Setting.** A finite configuration space `Config` (for the fermionic statements, the
occupation configurations of finitely many modes). `H₀` is diagonal with real energies
`energy`, `V` is an algebraic Fock operator, `λ` is real for the value-level limit.

**Assumptions (explicit hypotheses).**
* `hHerm`: `V` is Hermitian, `⟨m|V|n⟩ = conj ⟨n|V|m⟩`.
* `hE`, `hE₀`: `E` and `E₀` are the ground-state energies of `H(λ)` and `H(0)`
  (`IsGroundEnergy`: an eigenvalue lying below the real part of every eigenvalue).
* CR-07.6 additionally assumes, as explicit hypotheses, a `β`-uniform region `U ∋ 0` on which
  the normalized partition function avoids the branch cut (`hslit`) and on which the rescaled
  logarithm converges locally uniformly (`hconv`). This is the remaining analytic input
  (see "Not covered").

**Results.**
* CR-07.4 `goldstone_zeroTemperature_limit`: for Hermitian `V` and real `λ`,
  `−β⁻¹ · log(Z(λ,β)/Z(0,β)) → E − E₀` as `β → ∞`. No spectral gap is needed at this level.
* CR-07.5 `goldstone_limit_eq_groundShift`: any locally uniform `β → ∞` limit `G` of the
  rescaled connected free energy equals the ground-state shift at real points of its domain.
* CR-07.6 `goldstone_tendsto_connected_coeff`: under `hslit` and `hconv`, the rescaled connected
  fermionic Wick-diagram sums `−β⁻¹ Σ_{connected} A_β(d)` at order `n ≥ 1` converge to the
  `n`-th derivative of `G` at `0`, i.e. `n!` times the `n`-th Taylor coefficient of the ground
  state shift.

**Proof sketch.** The Hamiltonian matrix is Hermitian; in its orthonormal eigenbasis
`exp(−βH)` acts diagonally, so `Tr e^{−βH} = Σ_i e^{−β e_i}`, and the ground energy is
`min_i e_i`. Then `e^{−βE} ≤ Tr e^{−βH} ≤ N e^{−βE}` squeezes `−β⁻¹ log Tr e^{−βH}` to `E`.
For CR-07.6, Weierstrass' theorem (`TendstoLocallyUniformlyOn.deriv`) passes locally uniform
convergence to all derivatives, and CR-07.2 identifies the derivatives at `0` with connected
diagram sums.

**Not covered.** The proof that a nondegenerate ground state of `H₀` (a spectral gap) yields a
`β`-independent complex neighbourhood `U` with `hslit` and `hconv` (analytic perturbation of a
simple eigenvalue, Kato–Rellich). The thermodynamic limit. The radius of convergence of the
connected series (handled elsewhere).
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open Filter Topology
open scoped BigOperators

noncomputable section

/-- `E` is the ground-state energy of the finite operator `H`: it is an eigenvalue of `H` and
lies below the real part of every eigenvalue of `H`. -/
def IsGroundEnergy {Config : Type*} [Fintype Config] (H : FiniteContinuousOperator Config)
    (E : ℝ) : Prop :=
  Module.End.HasEigenvalue (H : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)
      (E : ℂ) ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (H : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config) μ → E ≤ μ.re

section General

variable {Config : Type*} [Fintype Config]

/-- Matrix elements of `H₀ + λV` in the configuration basis. -/
theorem continuousInteractingHamiltonian_basis_apply [DecidableEq Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) (m n : Config) :
    continuousInteractingHamiltonian energy V lam (finiteAnalyticBasis n) m =
      (if m = n then (energy n : ℂ) else 0) + lam * matrixCoeff V m n := by
  simp only [continuousInteractingHamiltonian, continuousDiagonalHamiltonian,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, finiteContinuousOperator_basis_apply,
    matrixCoeff_diagonalOperator]
  by_cases h : m = n <;> simp [h]

private lemma finiteAnalyticBasis_eq_single [DecidableEq Config] (n : Config) :
    finiteAnalyticBasis n = (Pi.single n 1 : Config → ℂ) := by
  rw [finiteAnalyticBasis, Pi.basisFun_apply]

/-- For Hermitian `V` and real coupling, the matrix of `H₀ + λV` is Hermitian. -/
theorem isHermitian_toMatrix_continuousInteractingHamiltonian [DecidableEq Config]
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m)) (lam : ℝ) :
    (LinearMap.toMatrix' (continuousInteractingHamiltonian energy V lam :
      FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe, ← finiteAnalyticBasis_eq_single,
    continuousInteractingHamiltonian_basis_apply]
  rw [hHerm j i]
  by_cases hij : i = j
  · subst hij
    simp [Complex.conj_ofReal]
  · simp [hij, Ne.symm hij, Complex.conj_ofReal]

/-- `exp A` acts on an eigenvector of `A` by the exponential of the eigenvalue. -/
private lemma exp_apply_of_apply_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (μ : ℂ) (v : E) (hv : A v = μ • v) :
    NormedSpace.exp A v = Complex.exp μ • v := by
  have hpow : ∀ k : ℕ, (A ^ k) v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, hv, map_smul, ih, smul_smul, ← pow_succ']
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (ContinuousLinearMap.apply ℂ E v)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const v
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, hpow,
    smul_smul] at h1
  simp only [smul_eq_mul] at h2
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique (by simpa only [smul_smul] using h2)

variable [DecidableEq Config]

/-- The orthonormal eigenvectors of a Hermitian matrix, as a basis of `Config → ℂ`. -/
private def eigenBasis {M : Matrix Config Config ℂ} (hM : M.IsHermitian) :
    Module.Basis Config ℂ (Config → ℂ) :=
  hM.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℂ (Config → ℂ))

private lemma eigenBasis_apply {M : Matrix Config Config ℂ} (hM : M.IsHermitian) (i : Config) :
    eigenBasis hM i = ⇑(hM.eigenvectorBasis i) := by
  simp [eigenBasis]

private lemma mulVec_eigenBasis {M : Matrix Config Config ℂ} (hM : M.IsHermitian)
    (i : Config) : M.mulVec (eigenBasis hM i) = (hM.eigenvalues i : ℂ) • eigenBasis hM i := by
  rw [eigenBasis_apply, hM.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma apply_eigenBasis (A : FiniteContinuousOperator Config)
    (hM : (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian)
    (i : Config) : A (eigenBasis hM i) = (hM.eigenvalues i : ℂ) • eigenBasis hM i := by
  rw [← mulVec_eigenBasis hM i, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- Trace of `exp(−βA)` for an operator with Hermitian matrix: sum of Boltzmann factors of its
eigenvalues. -/
private lemma trace_exp_eq_sum (A : FiniteContinuousOperator Config)
    (hM : (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian)
    (β : ℝ) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • A)) =
      ((∑ i, Real.exp (-β * hM.eigenvalues i) : ℝ) : ℂ) := by
  have hexp : ∀ i, NormedSpace.exp ((-β) • A) (eigenBasis hM i) =
      Complex.exp (((-β * hM.eigenvalues i : ℝ)) : ℂ) • eigenBasis hM i := by
    intro i
    apply exp_apply_of_apply_eq_smul
    rw [ContinuousLinearMap.smul_apply, apply_eigenBasis A hM i,
      ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [ContinuousLinearMap.finiteDimensionalOperatorTrace_apply,
    LinearMap.trace_eq_matrix_trace ℂ (eigenBasis hM), Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hexp i,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  push_cast
  ring_nf

/-- Every eigenvalue of an operator with Hermitian matrix is one of its matrix eigenvalues. -/
private lemma exists_eigenvalues_eq (A : FiniteContinuousOperator Config)
    (hM : (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian)
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config) μ) :
    ∃ i, (hM.eigenvalues i : ℂ) = μ := by
  have hspec := hμ.mem_spectrum
  rw [← Matrix.toLin'_toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)]
    at hspec
  have hspec' : μ ∈ spectrum ℂ
      (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)) := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := Config))]
    exact hspec
  rw [hM.spectrum_eq_image_range] at hspec'
  obtain ⟨x, ⟨i, rfl⟩, hx⟩ := hspec'
  exact ⟨i, hx⟩

private lemma hasEigenvalue_eigenvalues (A : FiniteContinuousOperator Config)
    (hM : (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian)
    (i : Config) :
    Module.End.HasEigenvalue (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)
      (hM.eigenvalues i : ℂ) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := eigenBasis hM i)
  refine ⟨?_, (eigenBasis hM).ne_zero i⟩
  rw [Module.End.mem_eigenspace_iff]
  exact apply_eigenBasis A hM i

private lemma isGroundEnergy_spec (A : FiniteContinuousOperator Config)
    (hM : (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian)
    {E : ℝ} (hE : IsGroundEnergy A E) :
    (∀ i, E ≤ hM.eigenvalues i) ∧ ∃ i, hM.eigenvalues i = E := by
  refine ⟨fun i => ?_, ?_⟩
  · simpa using hE.2 _ (hasEigenvalue_eigenvalues A hM i)
  · obtain ⟨i, hi⟩ := exists_eigenvalues_eq A hM hE.1
    exact ⟨i, by exact_mod_cast hi⟩

/-- Pointwise bounds `E − β⁻¹ log N ≤ −β⁻¹ log Σ_i e^{−β e_i} ≤ E` for `β > 0`. -/
private lemma free_energy_bounds {ι : Type*} [Fintype ι] (e : ι → ℝ) (E : ℝ)
    (hmin : ∀ i, E ≤ e i) (i₀ : ι) (hi₀ : e i₀ = E) {β : ℝ} (hβ : 0 < β) :
    E - β⁻¹ * Real.log (Fintype.card ι : ℝ) ≤ -β⁻¹ * Real.log (∑ i, Real.exp (-β * e i)) ∧
      -β⁻¹ * Real.log (∑ i, Real.exp (-β * e i)) ≤ E := by
  have hsplit : ∑ i, Real.exp (-β * e i) =
      Real.exp (-β * E) * ∑ i, Real.exp (-β * (e i - E)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    ring_nf
  have hS1 : 1 ≤ ∑ i, Real.exp (-β * (e i - E)) := by
    have h := Finset.single_le_sum (f := fun i => Real.exp (-β * (e i - E)))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have h1 : Real.exp (-β * (e i₀ - E)) = 1 := by
      rw [hi₀, sub_self, mul_zero, Real.exp_zero]
    calc (1 : ℝ) = Real.exp (-β * (e i₀ - E)) := h1.symm
      _ ≤ _ := h
  have hSN : ∑ i, Real.exp (-β * (e i - E)) ≤ (Fintype.card ι : ℝ) := by
    have h : ∀ i ∈ (Finset.univ : Finset ι), Real.exp (-β * (e i - E)) ≤ 1 := by
      intro i _
      rw [Real.exp_le_one_iff]
      have := hmin i
      have : 0 ≤ β * (e i - E) := mul_nonneg hβ.le (by linarith)
      linarith
    refine (Finset.sum_le_sum h).trans_eq ?_
    simp
  have hSpos : 0 < ∑ i, Real.exp (-β * (e i - E)) := lt_of_lt_of_le one_pos hS1
  have hval : -β⁻¹ * Real.log (∑ i, Real.exp (-β * e i)) =
      E - β⁻¹ * Real.log (∑ i, Real.exp (-β * (e i - E))) := by
    rw [hsplit, Real.log_mul (Real.exp_pos _).ne' hSpos.ne', Real.log_exp]
    field_simp
    ring
  have hlogS : 0 ≤ Real.log (∑ i, Real.exp (-β * (e i - E))) := Real.log_nonneg hS1
  have hlogSN : Real.log (∑ i, Real.exp (-β * (e i - E))) ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_le_log hSpos hSN
  have hβinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
  have h1 := mul_le_mul_of_nonneg_left hlogSN hβinv
  have h2 := mul_nonneg hβinv hlogS
  rw [hval]
  constructor <;> linarith

/-- Squeeze: `−β⁻¹ log Σ_i e^{−β e_i} → min_i e_i`. -/
private lemma tendsto_neg_inv_mul_log_sum_exp {ι : Type*} [Fintype ι] (e : ι → ℝ) (E : ℝ)
    (hmin : ∀ i, E ≤ e i) (hatt : ∃ i, e i = E) :
    Tendsto (fun β : ℝ => -β⁻¹ * Real.log (∑ i, Real.exp (-β * e i))) atTop (𝓝 E) := by
  obtain ⟨i₀, hi₀⟩ := hatt
  have hlow : Tendsto (fun β : ℝ => E - β⁻¹ * Real.log (Fintype.card ι : ℝ)) atTop (𝓝 E) := by
    have := (tendsto_inv_atTop_zero.mul_const (Real.log (Fintype.card ι : ℝ))).const_sub E
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (free_energy_bounds e E hmin i₀ hi₀ hβ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (free_energy_bounds e E hmin i₀ hi₀ hβ).2

/-- The trace of `exp(−βH)` for an operator with Hermitian matrix tends, after `−β⁻¹ log`, to
its ground energy. -/
private lemma tendsto_free_energy (A : FiniteContinuousOperator Config)
    (hM : (LinearMap.toMatrix' (A : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian)
    {E : ℝ} (hE : IsGroundEnergy A E) :
    Tendsto (fun β : ℝ => -β⁻¹ * Real.log (∑ i, Real.exp (-β * hM.eigenvalues i)))
      atTop (𝓝 E) :=
  tendsto_neg_inv_mul_log_sum_exp _ E (isGroundEnergy_spec A hM hE).1
    (isGroundEnergy_spec A hM hE).2

end General

section Statements

variable {Config : Type*} [Fintype Config]

/-- Existence of the ground-state energy of `H₀ + λV` for Hermitian `V` and real `λ`. -/
theorem exists_isGroundEnergy [Nonempty Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m)) (lam : ℝ) :
    ∃ E : ℝ, IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E := by
  classical
  set A := continuousInteractingHamiltonian energy V lam
  have hM := isHermitian_toMatrix_continuousInteractingHamiltonian energy V hHerm lam
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  refine ⟨hM.eigenvalues i₀, hasEigenvalue_eigenvalues A hM i₀, fun μ hμ => ?_⟩
  obtain ⟨j, rfl⟩ := exists_eigenvalues_eq A hM hμ
  simpa using hi₀ j (Finset.mem_univ j)

/-- **CR-07.4 · Zero-temperature limit of the normalized log partition function.** For a
Hermitian interaction and real coupling `λ`, `−β⁻¹ log(Z(λ,β)/Z(0,β))` tends, as `β → ∞`,
to the ground-state energy shift `E₀(λ) − E₀(0)` of `H₀ + λV`. The function on the left is the
upstream analytic normalized log partition function, whose `λ`-derivatives at `0` are the
connected-diagram sums (CR-07.2). -/
theorem goldstone_zeroTemperature_limit [Nonempty Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m)) (lam : ℝ)
    {E E₀ : ℝ}
    (hE : IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E)
    (hE₀ : IsGroundEnergy (continuousInteractingHamiltonian energy V 0) E₀) :
    Tendsto (fun β : ℝ => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V lam)
      atTop (𝓝 ((E - E₀ : ℝ) : ℂ)) := by
  classical
  have hM := isHermitian_toMatrix_continuousInteractingHamiltonian energy V hHerm lam
  have hM₀ := isHermitian_toMatrix_continuousInteractingHamiltonian energy V hHerm 0
  have hE₀' : IsGroundEnergy (continuousInteractingHamiltonian energy V ((0 : ℝ) : ℂ)) E₀ := by
    rw [Complex.ofReal_zero]; exact hE₀
  set z : ℝ → ℝ := fun β => ∑ i, Real.exp (-β * hM.eigenvalues i) with hz
  set z₀ : ℝ → ℝ := fun β => ∑ i, Real.exp (-β * hM₀.eigenvalues i) with hz₀
  have hzpos : ∀ β, 0 < z β := fun β =>
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hz₀pos : ∀ β, 0 < z₀ β := fun β =>
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hlim := (tendsto_free_energy _ hM hE).sub (tendsto_free_energy _ hM₀ hE₀')
  refine ((Complex.continuous_ofReal.tendsto _).comp hlim).congr fun β => ?_
  have hZ : analyticDysonPartitionFunction energy β V lam = (z β : ℂ) :=
    trace_exp_eq_sum _ hM β
  have hZ₀ : PowerSeries.constantCoeff (dysonTraceSeries energy β V) = (z₀ β : ℂ) := by
    rw [constantCoeff_dysonTraceSeries, ← coe_eigenbasisPartitionFunction_eq_sum_boltzmannWeight,
      ← analyticDysonPartitionFunction_zero energy β V, ← Complex.ofReal_zero]
    exact trace_exp_eq_sum _ hM₀ β
  have hnorm : normalizedAnalyticDysonPartitionFunction energy β V lam =
      ((z β / z₀ β : ℝ) : ℂ) := by
    simp only [normalizedAnalyticDysonPartitionFunction, Pi.smul_apply, smul_eq_mul, hZ, hZ₀]
    push_cast
    ring
  have hlog : analyticNormalizedLogPartitionFunction energy β V lam =
      ((Real.log (z β) - Real.log (z₀ β) : ℝ) : ℂ) := by
    rw [analyticNormalizedLogPartitionFunction, hnorm,
      ← Complex.ofReal_log (div_pos (hzpos β) (hz₀pos β)).le,
      Real.log_div (hzpos β).ne' (hz₀pos β).ne']
  simp only [Function.comp_apply, hlog]
  push_cast
  ring

/-- **CR-07.5 · A zero-temperature limit of the connected free energy is the ground-state
shift.** If `−β⁻¹ log(Z(λ,β)/Z(0,β))` converges locally uniformly on a set `U` to `G` as
`β → ∞`, then `G(λ) = E₀(λ) − E₀(0)` at every real `λ ∈ U`, for Hermitian `V`. -/
theorem goldstone_limit_eq_groundShift [Nonempty Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m))
    {U : Set ℂ} {G : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn
      (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V z)
      G atTop U)
    (lam : ℝ) (hlam : (lam : ℂ) ∈ U) {E E₀ : ℝ}
    (hE : IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E)
    (hE₀ : IsGroundEnergy (continuousInteractingHamiltonian energy V 0) E₀) :
    G lam = ((E - E₀ : ℝ) : ℂ) :=
  tendsto_nhds_unique (hconv.tendsto_at hlam)
    (goldstone_zeroTemperature_limit energy V hHerm lam hE hE₀)

end Statements

section Coefficients

/-- Weierstrass: locally uniform convergence of holomorphic functions on an open set passes to
all iterated derivatives. -/
private lemma tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn {ι : Type*} {φ : Filter ι}
    {F : ι → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U) (hconv : TendstoLocallyUniformlyOn F G φ U)
    (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun i => iteratedDeriv n (F i) z) φ (𝓝 (iteratedDeriv n G z)) := by
  have key : TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n G) φ U ∧
      ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv n (F i)) U := by
    induction n with
    | zero => simpa using And.intro hconv hF
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · have h := ih.1.deriv ih.2 hU
        simpa only [iteratedDeriv_succ, Function.comp_def] using h
      · filter_upwards [ih.2] with i hi
        rw [iteratedDeriv_succ]
        exact hi.deriv hU
  exact key.1.tendsto_at hz

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

private lemma differentiable_normalizedAnalyticDysonPartitionFunction {Config : Type*}
    [Fintype Config] [Nonempty Config] (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    Differentiable ℂ (normalizedAnalyticDysonPartitionFunction energy β V) := by
  intro z
  have hinner : Differentiable ℂ (fun w : ℂ => (-β) • continuousInteractingHamiltonian energy V w) := by
    unfold continuousInteractingHamiltonian
    fun_prop
  have hZ : DifferentiableAt ℂ (analyticDysonPartitionFunction energy β V) z := by
    unfold analyticDysonPartitionFunction
    exact (ContinuousLinearMap.finiteDimensionalOperatorTrace).differentiableAt.comp z
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (hinner z))
  exact hZ.const_smul _

/-- **CR-07.6 · Zero-temperature limit of the connected fermionic diagram sums.** Suppose that
on an open set `U ∋ 0`, for all large `β`, the normalized fermionic partition function avoids
the branch cut of the logarithm (`hslit`), and `−β⁻¹ log(Z(λ,β)/Z(0,β))` converges locally
uniformly to `G` (`hconv`). Then for every `n ≥ 1` the rescaled connected Wick-diagram sum of
order `n` converges to `G⁽ⁿ⁾(0)`. -/
theorem goldstone_tendsto_connected_coeff {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (g : Label → ℂ) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {G : ℂ → ℂ}
    (hslit : ∀ᶠ β : ℝ in atTop, ∀ z ∈ U,
      normalizedAnalyticDysonPartitionFunction (fermionEnergy ε) β
        (fieldInteractionOn Finset.univ create annihilate legs g) z ∈ Complex.slitPlane)
    (hconv : TendstoLocallyUniformlyOn
      (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction
        (fermionEnergy ε) β (fieldInteractionOn Finset.univ create annihilate legs g) z)
      G atTop U)
    (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun β : ℝ => -(β : ℂ)⁻¹ *
        ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin n)) // d.IsConnected},
          wickDiagramAmplitude legs ε β g d.1)
      atTop (𝓝 (iteratedDeriv n G 0)) := by
  have hdiff : ∀ᶠ β : ℝ in atTop, DifferentiableOn ℂ
      (fun z => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction
        (fermionEnergy ε) β (fieldInteractionOn Finset.univ create annihilate legs g) z) U := by
    filter_upwards [hslit] with β hβ
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_mul
    exact (differentiable_normalizedAnalyticDysonPartitionFunction _ β _ z).clog (hβ z hz)
  have hlim := tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hU hdiff hconv n h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  have hsmul : (fun z => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction
        (fermionEnergy ε) β (fieldInteractionOn Finset.univ create annihilate legs g) z) =
      (-(β : ℂ)⁻¹) • analyticNormalizedLogPartitionFunction
        (fermionEnergy ε) β (fieldInteractionOn Finset.univ create annihilate legs g) := by
    funext z; simp [smul_eq_mul]
  rw [hsmul, iteratedDeriv_const_smul_field, smul_eq_mul,
    iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
      heven legs ε hβ g n hn]

end Coefficients

end

end Coelestis.Correlation
