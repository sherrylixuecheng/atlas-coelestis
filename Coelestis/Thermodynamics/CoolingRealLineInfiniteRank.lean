import Coelestis.Thermodynamics.CoolingRealLineL2Mixture
/-!
# TH-35 · Weight states of infinite rank on the real line

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
Supplementary Result 1, Suppl. eqs. (68), (71)–(73): the reduced map of the weight protocol is
`∫ dk p(k) u_k ρ u_k†` with `p(k)` the momentum distribution of the weight state.

**Setting.** As in rounds 14–16: weight `L²(ℝ)` (`MoWeightL2`), protocols
`U = Σ_{d ∈ D} V_d ⊗ T_d` (`moRealOutput`, finite `D ⊂ ℝ`) and `U = ∫ A_t ⊗ T_t dν(t)`
(`moMeasOutput`, `ν` s-finite, entries of `A` `ν`-integrable). The weight starts in
`ρ_W = Σ_j p_j |ψ_j⟩⟨ψ_j|` with a countable index set `K`, `p_j ≥ 0`, `Σ_j p_j` convergent
(`= 1` for the floor), and `‖ψ_j‖ ≤ 1` (`= 1` for the floor). Orthogonality of the `ψ_j` is
never used. The reduced output is extended by `σ`-additivity:
`Σ'_j p_j · Tr_W(U (M ⊗ |ψ_j⟩⟨ψ_j|) U†)`; its convergence is proved, not assumed.

**Why this model.** Every trace-class density operator on `L²(ℝ)` has such a decomposition
(spectral theorem for compact self-adjoint operators: orthonormal eigenvectors, eigenvalues
`p_j ≥ 0` summing to the trace). Mathlib at this pin has no trace-class operator API, so the
decomposition is taken as the data; the trace-class operator itself is not formalised.

**Proof sketch.** Density `Σ_j p_j |𝓕ψ_j|²` (`moL2MixDensity`, a `tsum`): it equals the real
part of the `ℝ≥0∞`-valued series `Σ_j ofReal(p_j |𝓕ψ_j|²)` everywhere, so it is measurable,
and monotone convergence (`lintegral_tsum`) with `∫ |𝓕ψ_j|² = ‖ψ_j‖²` gives integrability and
`∫ = Σ_j p_j ‖ψ_j‖²`. Mixture identity: for a continuous bounded `g`, the series
`Σ_j p_j |𝓕ψ_j|² g` has summable `L¹` norms (`≤ p_j ‖g‖_∞`), so
`hasSum_integral_of_summable_integral_norm` exchanges sum and integral; round 16 gives each
term. The integrand `(u_ξ M u_ξ†)_{yy'}` is continuous and bounded (finite `D`: by
`Σ_{d,d'} |(V_d M V_{d'}†)_{yy'}|`; measure: by `Σ_{x,x'} |M_{xx'}| ‖A_{yx}‖₁ ‖A_{y'x'}‖₁`).
Floor: the excited population is real-linear and continuous, so it maps the convergent output
series to `Σ_j p_j · excited_j`, and round 14/15's pure-state floor holds term by term.

**Results.** `mo_l2_mix_density_integrable`, `mo_l2_mix_density_integral`;
`mo_real_mixture_l2_tsum`, `mo_meas_mixture_l2_tsum` (with the `HasSum` forms);
`mo_real_floor_tsum`, `mo_meas_floor_tsum`, and the final-temperature bounds
`mo_real_final_temperature_lower_bound_tsum`, `mo_meas_final_temperature_lower_bound_tsum`.

**Isometry (round 15's argued equivalence, one direction).** `mo_meas_inner_two`:
`⟨∫ b(s)T_sφ dν, ∫ a(t)T_tψ dν⟩ = ∫ conj(b̂ 𝓕φ) â 𝓕ψ dξ` (Plancherel for two states, then the
round-16 Fubini step), i.e. on the Fourier side `U` is multiplication by `u_ξ`.
`mo_meas_op_inner` / `mo_meas_op_isometry`: if `u_ξ` is unitary for every `ξ`, then
`Σ_y ⟨(UΦ)_y, (UΨ)_y⟩ = Σ_x ⟨Φ_x, Ψ_x⟩` for all `Φ, Ψ ∈ ℂ^Y ⊗ L²(ℝ)`.

Not covered: the trace-class operator `ρ_W` itself (only its spectral decomposition);
surjectivity of `U` and the converse (`U` unitary ⇒ `u_ξ` unitary a.e.). The proofs are our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform ENNReal
namespace Coelestis.Thermodynamics

section InfiniteRank

/-- Weight density of `ρ_W = Σ_j p_j |ψ_j⟩⟨ψ_j|`: `Σ_j p_j |(𝓕ψ_j)(ξ)|²` (a `tsum`; it is `0`
where the series diverges, which happens only on a null set). -/
noncomputable def moL2MixDensity {K : Type*} (p : K → ℝ) (ψ : K → MoWeightL2) (ξ : ℝ) : ℝ :=
  ∑' j, p j * moL2Density (ψ j) ξ

theorem mo_l2_mix_density_nonneg {K : Type*} (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (ξ : ℝ) : 0 ≤ moL2MixDensity p ψ ξ :=
  tsum_nonneg fun j => mul_nonneg (hp j) (mo_l2_density_nonneg _ _)

theorem mo_l2_mix_density_eq {K : Type*} (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (ξ : ℝ) :
    moL2MixDensity p ψ ξ = (∑' j, ENNReal.ofReal (p j * moL2Density (ψ j) ξ)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun j => ENNReal.ofReal_ne_top]
  exact tsum_congr fun j =>
    (ENNReal.toReal_ofReal (mul_nonneg (hp j) (mo_l2_density_nonneg _ _))).symm

theorem mo_l2_mix_aemeasurable {K : Type*} (p : K → ℝ) (ψ : K → MoWeightL2) (j : K) :
    AEMeasurable fun ξ => ENNReal.ofReal (p j * moL2Density (ψ j) ξ) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((mo_l2_density_integrable (ψ j)).const_mul (p j)).aemeasurable

theorem mo_l2_mix_summable {K : Type*} (p : K → ℝ) (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j)
    (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) : Summable fun j => p j * ‖ψ j‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (hp j) (sq_nonneg _))
    (fun j => mul_le_of_le_one_right (hp j) (pow_le_one₀ (norm_nonneg _) (hψ j))) hps

theorem mo_l2_mix_lintegral {K : Type*} [Countable K] (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) :
    ∫⁻ ξ, ∑' j, ENNReal.ofReal (p j * moL2Density (ψ j) ξ) =
      ENNReal.ofReal (∑' j, p j * ‖ψ j‖ ^ 2) := by
  rw [lintegral_tsum (mo_l2_mix_aemeasurable p ψ), ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (hp j) (sq_nonneg _)) (mo_l2_mix_summable p ψ hp hps hψ)]
  refine tsum_congr fun j => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((mo_l2_density_integrable (ψ j)).const_mul (p j))
      (Eventually.of_forall fun ξ => mul_nonneg (hp j) (mo_l2_density_nonneg _ ξ)),
    integral_const_mul, mo_l2_density_integral]

/-- **The density `Σ_j p_j |𝓕ψ_j|²` of an infinite-rank weight state is in `L¹`.** -/
theorem mo_l2_mix_density_integrable {K : Type*} [Countable K] (p : K → ℝ)
    (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) :
    Integrable (moL2MixDensity p ψ) := by
  have hfin := mo_l2_mix_lintegral p ψ hp hps hψ
  refine (integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum (mo_l2_mix_aemeasurable p ψ))
    (by rw [hfin]; exact ENNReal.ofReal_ne_top)).congr (Eventually.of_forall fun ξ => ?_)
  exact (mo_l2_mix_density_eq p ψ hp ξ).symm

/-- Total mass: `∫ Σ_j p_j |𝓕ψ_j|² = Σ_j p_j ‖ψ_j‖²`. -/
theorem mo_l2_mix_density_integral {K : Type*} [Countable K] (p : K → ℝ)
    (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) :
    ∫ ξ, moL2MixDensity p ψ ξ = ∑' j, p j * ‖ψ j‖ ^ 2 := by
  have hm : AEMeasurable fun ξ => ∑' j, ENNReal.ofReal (p j * moL2Density (ψ j) ξ) :=
    AEMeasurable.tsum (mo_l2_mix_aemeasurable p ψ)
  have hfin := mo_l2_mix_lintegral p ψ hp hps hψ
  refine (integral_congr_ae (Eventually.of_forall (mo_l2_mix_density_eq p ψ hp))).trans ?_
  rw [integral_toReal hm (ae_lt_top' hm (by rw [hfin]; exact ENNReal.ofReal_ne_top)), hfin,
    ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg (hp j) (sq_nonneg _))]

/-- Sum–integral exchange for a continuous bounded integrand `g`:
`Σ_j p_j ∫ |𝓕ψ_j|² g = ∫ (Σ_j p_j |𝓕ψ_j|²) g`. -/
theorem mo_l2_mix_hasSum {K : Type*} [Countable K] (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) (g : ℝ → ℂ)
    (hg : Continuous g) (C : ℝ) (hgC : ∀ ξ, ‖g ξ‖ ≤ C) :
    HasSum (fun j => (p j : ℂ) * ∫ ξ, (moL2Density (ψ j) ξ : ℂ) * g ξ)
      (∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * g ξ) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hgC 0)
  have hint : ∀ j, Integrable fun ξ => (moL2Density (ψ j) ξ : ℂ) * g ξ := fun j =>
    (mo_l2_density_integrable (ψ j)).ofReal.mul_bdd hg.aestronglyMeasurable
      (Eventually.of_forall hgC)
  have hnorm : ∀ j, ∫ ξ, ‖(p j : ℂ) * ((moL2Density (ψ j) ξ : ℂ) * g ξ)‖ ≤ p j * C := by
    intro j
    calc ∫ ξ, ‖(p j : ℂ) * ((moL2Density (ψ j) ξ : ℂ) * g ξ)‖
        ≤ ∫ ξ, (p j * C) * moL2Density (ψ j) ξ :=
          integral_mono ((hint j).const_mul _).norm
            ((mo_l2_density_integrable (ψ j)).const_mul _) fun ξ => by
            have h1 := mul_le_mul_of_nonneg_left (hgC ξ)
              (mul_nonneg (hp j) (mo_l2_density_nonneg (ψ j) ξ))
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp j),
              Real.norm_of_nonneg (mo_l2_density_nonneg (ψ j) ξ)]
            nlinarith [h1]
      _ = p j * C * ‖ψ j‖ ^ 2 := by rw [integral_const_mul, mo_l2_density_integral]
      _ ≤ p j * C := mul_le_of_le_one_right (mul_nonneg (hp j) hC)
          (pow_le_one₀ (norm_nonneg _) (hψ j))
  have hsum : Summable fun j => ∫ ξ, ‖(p j : ℂ) * ((moL2Density (ψ j) ξ : ℂ) * g ξ)‖ :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun ξ => norm_nonneg _) hnorm
      (hps.mul_right C)
  have h := hasSum_integral_of_summable_integral_norm (fun j => (hint j).const_mul (p j : ℂ)) hsum
  simp only [integral_const_mul] at h
  have e : ∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * g ξ =
      ∫ ξ, ∑' j, (p j : ℂ) * ((moL2Density (ψ j) ξ : ℂ) * g ξ) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    show (moL2MixDensity p ψ ξ : ℂ) * g ξ = ∑' j, (p j : ℂ) * ((moL2Density (ψ j) ξ : ℂ) * g ξ)
    rw [moL2MixDensity, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    push_cast
    ring
  rw [e]
  exact h

theorem mo_real_entry_eq {Y : Type*} [Fintype Y] (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ)
    (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' =
      ∑ d ∈ D, ∑ d' ∈ D, moChi ((d' - d) * ξ) * (V d * M * (V d')ᴴ) y y' := by
  have h := mo_real_entry_expand_gen D V 1 M y y' ξ
  simp only [Complex.ofReal_one, one_mul] at h
  exact h

theorem mo_real_entry_continuous {Y : Type*} [Fintype Y] (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    Continuous fun ξ => (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  simp_rw [mo_real_entry_eq]
  exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun d' _ =>
    (mo_chi_continuous _).mul continuous_const

theorem mo_real_entry_norm_le {Y : Type*} [Fintype Y] (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ)
    (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    ‖(moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y'‖ ≤
      ∑ d ∈ D, ∑ d' ∈ D, ‖(V d * M * (V d')ᴴ) y y'‖ := by
  rw [mo_real_entry_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun d' _ => le_of_eq ?_))
  rw [norm_mul, mo_chi_norm, one_mul]

/-- **Mixture identity for weight states of infinite rank** (finitely many real displacements):
`Σ_j p_j Tr_W(U (M ⊗ |ψ_j⟩⟨ψ_j|) U†)` converges, to `∫ (Σ_j p_j |𝓕ψ_j|²) u_ξ M u_ξ† dξ`
entrywise. -/
theorem mo_real_mixture_l2_hasSum {Y K : Type*} [Fintype Y] [DecidableEq Y] [Countable K]
    (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (p : K → ℝ) (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j)
    (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) (M : Matrix Y Y ℂ) :
    HasSum (fun j => (p j : ℂ) • moRealOutput D V (ψ j) M) (Matrix.of fun y y' =>
      ∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y') := by
  refine Matrix.hasSum_iff.2 fun y y' => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mo_real_mixture_l2]
  exact mo_l2_mix_hasSum p ψ hp hps hψ _ (mo_real_entry_continuous D V M y y') _
    (mo_real_entry_norm_le D V M y y')

theorem mo_real_mixture_l2_tsum {Y K : Type*} [Fintype Y] [DecidableEq Y] [Countable K]
    (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (p : K → ℝ) (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j)
    (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) (M : Matrix Y Y ℂ) (y y' : Y) :
    (∑' j, (p j : ℂ) • moRealOutput D V (ψ j) M) y y' =
      ∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  rw [(mo_real_mixture_l2_hasSum D V p ψ hp hps hψ M).tsum_eq, Matrix.of_apply]

theorem mo_meas_entry_eq {Y : Type*} [Fintype Y] (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' =
      ∑ x, ∑ x', M x x' *
        (star (moMeasSymbol ν (fun t => A t y' x') ξ) * moMeasSymbol ν (fun t => A t y x) ξ) := by
  have h := mo_meas_entry_expand_gen ν A 1 M y y' ξ
  simp only [Complex.ofReal_one, one_mul] at h
  exact h

theorem mo_meas_entry_continuous {Y : Type*} [Fintype Y] (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (M : Matrix Y Y ℂ) (y y' : Y) :
    Continuous fun ξ => (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  simp_rw [mo_meas_entry_eq]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun x' _ =>
    continuous_const.mul ((mo_meas_symbol_continuous ν _ (hA y' x')).star.mul
      (mo_meas_symbol_continuous ν _ (hA y x)))

theorem mo_meas_entry_norm_le {Y : Type*} [Fintype Y] (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    ‖(moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y'‖ ≤
      ∑ x, ∑ x', ‖M x x'‖ * ((∫ t, ‖A t y' x'‖ ∂ν) * ∫ t, ‖A t y x‖ ∂ν) := by
  rw [mo_meas_entry_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => ?_))
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mo_meas_symbol_norm_le ν _ (hA y' x') ξ)
    (mo_meas_symbol_norm_le ν _ (hA y x) ξ) (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)) (norm_nonneg _)

/-- **Mixture identity for weight states of infinite rank and a displacement measure.** -/
theorem mo_meas_mixture_l2_hasSum {Y K : Type*} [Fintype Y] [DecidableEq Y] [Countable K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) (M : Matrix Y Y ℂ) :
    HasSum (fun j => (p j : ℂ) • moMeasOutput ν A (ψ j) M) (Matrix.of fun y y' =>
      ∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y') := by
  refine Matrix.hasSum_iff.2 fun y y' => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mo_meas_mixture_l2 ν A hA]
  exact mo_l2_mix_hasSum p ψ hp hps hψ _ (mo_meas_entry_continuous ν A hA M y y') _
    (mo_meas_entry_norm_le ν A hA M y y')

theorem mo_meas_mixture_l2_tsum {Y K : Type*} [Fintype Y] [DecidableEq Y] [Countable K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) (M : Matrix Y Y ℂ)
    (y y' : Y) :
    (∑' j, (p j : ℂ) • moMeasOutput ν A (ψ j) M) y y' =
      ∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  rw [(mo_meas_mixture_l2_hasSum ν A hA p ψ hp hps hψ M).tsum_eq, Matrix.of_apply]

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

theorem mo_quantum_excited_hasSum {K : Type*} (G : Finset σ) (c : K → ℝ)
    (T : K → Matrix (σ × ι) (σ × ι) ℂ) (S : Matrix (σ × ι) (σ × ι) ℂ)
    (h : HasSum (fun j => (c j : ℂ) • T j) S) :
    HasSum (fun j => c j * moQuantumExcited G (T j)) (moQuantumExcited G S) := by
  simp only [mo_quantum_excited_eq_sum, Finset.mul_sum]
  exact hasSum_sum fun y _ => by
    simpa only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] using
      Complex.hasSum_re (Matrix.hasSum_iff.1 h y y)

/-- A floor that holds for every pure component holds for the convergent mixture. -/
theorem mo_excited_floor_hasSum {K : Type*} (G : Finset σ) (p : K → ℝ)
    (T : K → Matrix (σ × ι) (σ × ι) ℂ) (S : Matrix (σ × ι) (σ × ι) ℂ) {L : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hT : HasSum (fun j => (p j : ℂ) • T j) S)
    (hL : ∀ j, L ≤ moQuantumExcited G (T j)) : L ≤ moQuantumExcited G S := by
  have h1 : HasSum (fun j => p j * L) L := by simpa using hp1.mul_right L
  exact hasSum_le (fun j => mul_le_mul_of_nonneg_left (hL j) (hp j)) h1
    (mo_quantum_excited_hasSum G p T S hT)

/-- **Counting floor for a weight state of infinite rank** (finitely many real displacements):
`ρ_W = Σ_j p_j |ψ_j⟩⟨ψ_j|`, `p_j ≥ 0`, `Σ_j p_j = 1`, `‖ψ_j‖ = 1`. -/
theorem mo_real_floor_tsum [Nonempty ι] {K : Type*} [Countable K] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℝ) (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤ moQuantumExcited G
      (∑' j, (p j : ℂ) • moRealOutput D V (ψ j) (ρS ⊗ₖ moBathGibbs β E)) :=
  mo_excited_floor_hasSum G p _ _ hp hp1
    (mo_real_mixture_l2_hasSum D V p ψ hp hp1.summable (fun j => (hψ j).le) _).summable.hasSum
    fun j => mo_real_floor ε E G ρS D V (ψ j) hβ hlamMin hLoewner hUnit hCons hDw (hψ j)
      hGround hTop

/-- Final-temperature bound for a weight state of infinite rank (finitely many real
displacements). -/
theorem mo_real_final_temperature_lower_bound_tsum [Nonempty ι] {K : Type*} [Countable K]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℝ)
    (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G
      (∑' j, (p j : ℂ) • moRealOutput D V (ψ j) (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_real_floor_tsum ε E G ρS D V p ψ hβ hlamMin hLoewner hUnit hCons hDw hp hp1 hψ hGround
      hTop).trans hFinal.le)).2

/-- **Counting floor for a weight state of infinite rank and a displacement measure.** -/
theorem mo_meas_floor_tsum [Nonempty ι] {K : Type*} [Countable K] (ν : Measure ℝ) [SFinite ν]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤ moQuantumExcited G
      (∑' j, (p j : ℂ) • moMeasOutput ν A (ψ j) (ρS ⊗ₖ moBathGibbs β E)) :=
  mo_excited_floor_hasSum G p _ _ hp hp1
    (mo_meas_mixture_l2_hasSum ν A hA p ψ hp hp1.summable (fun j => (hψ j).le) _).summable.hasSum
    fun j => mo_meas_floor ν ε E G ρS A (ψ j) hβ hlamMin hLoewner hA hUnit hCap (hψ j)
      hGround hTop

/-- Final-temperature bound for a weight state of infinite rank and a displacement measure. -/
theorem mo_meas_final_temperature_lower_bound_tsum [Nonempty ι] {K : Type*} [Countable K]
    (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G
      (∑' j, (p j : ℂ) • moMeasOutput ν A (ψ j) (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_meas_floor_tsum ν ε E G ρS A p ψ hβ hlamMin hLoewner hA hUnit hCap hp hp1 hψ hGround
      hTop).trans hFinal.le)).2

end InfiniteRank

end Coelestis.Thermodynamics

namespace Coelestis.Thermodynamics

section MeasureIsometry

/-- Cross density `conj((𝓕φ)(ξ)) · (𝓕ψ)(ξ)` of two `L²` weight states (`L²` Fourier transform). -/
noncomputable def moL2Cross (φ ψ : MoWeightL2) (ξ : ℝ) : ℂ :=
  inner ℂ ((𝓕 φ : MoWeightL2) ξ) ((𝓕 ψ : MoWeightL2) ξ)

theorem mo_l2_cross_integrable (φ ψ : MoWeightL2) : Integrable (moL2Cross φ ψ) :=
  L2.integrable_inner (𝓕 φ : MoWeightL2) (𝓕 ψ)

/-- Plancherel: `∫ conj(𝓕φ) 𝓕ψ = ⟨φ, ψ⟩`. -/
theorem mo_l2_cross_integral (φ ψ : MoWeightL2) : ∫ ξ, moL2Cross φ ψ ξ = inner ℂ φ ψ := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  rfl

/-- Two-state translation kernel: `⟨T_s φ, T_t ψ⟩ = ∫ conj(𝓕φ) 𝓕ψ e^{2πi(s−t)ξ} dξ`. -/
theorem mo_l2_inner_shift (φ ψ : MoWeightL2) (s t : ℝ) :
    inner ℂ (moShiftL2 s φ) (moShiftL2 t ψ) = ∫ ξ, moL2Cross φ ψ ξ * moChi ((s - t) * ξ) := by
  rw [← Lp.inner_fourier_eq, mo_l2_fourier_shift, mo_l2_fourier_shift, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mo_chi_mul_coeFn (-s) (𝓕 φ), mo_chi_mul_coeFn (-t) (𝓕 ψ)] with ξ h1 h2
  rw [h1, h2, moL2Cross, RCLike.inner_apply', RCLike.inner_apply', starRingEnd_apply,
    starRingEnd_apply, star_mul', mo_chi_star, show (s - t) * ξ = -(-s * ξ) + -t * ξ by ring,
    mo_chi_add]
  ring

/-- **Fourier side of the measure protocol, two states**:
`⟨∫ b(s) T_s φ dν, ∫ a(t) T_t ψ dν⟩ = ∫ conj(b̂(ξ) 𝓕φ(ξ)) â(ξ) 𝓕ψ(ξ) dξ`. -/
theorem mo_meas_inner_two (ν : Measure ℝ) [SFinite ν] (φ ψ : MoWeightL2) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b φ) (moMeasApply ν a ψ) =
      ∫ ξ, moL2Cross φ ψ ξ * (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  have hbstar : Integrable (fun s => star (b s)) ν :=
    Integrable.mono' hb.norm (continuous_star.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (Eventually.of_forall fun s => le_of_eq (norm_star _))
  have hκ := (mo_l2_cross_integrable φ ψ).aestronglyMeasurable.comp_snd (μ := ν)
  have hinner : ∀ t, inner ℂ (moMeasApply ν b φ) (moShiftL2 t ψ) =
      ∫ ξ, (moL2Cross φ ψ ξ * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ)) := by
    intro t
    rw [moMeasApply, mo_inner_integral_left ν (mo_meas_smul_integrable ν b hb φ)]
    have h1 : ∀ s, inner ℂ (b s • moShiftL2 s φ) (moShiftL2 t ψ) =
        star (b s) * ∫ ξ, moL2Cross φ ψ ξ * moChi ((s - t) * ξ) := fun s => by
      rw [inner_smul_left, starRingEnd_apply, mo_l2_inner_shift]
    simp_rw [h1]
    rw [mo_meas_swap_ae ν _ hbstar (fun s ξ => moL2Cross φ ψ ξ * moChi ((s - t) * ξ))
      (hκ.mul (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * ((p.1 - t) * p.2)) * Complex.I)).aestronglyMeasurable)
      (fun ξ => ‖moL2Cross φ ψ ξ‖) (mo_l2_cross_integrable φ ψ).norm
      (fun s ξ => le_of_eq (by rw [norm_mul, mo_chi_norm, mul_one]))]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h2 : ∀ s, star (b s) * (moL2Cross φ ψ ξ * moChi ((s - t) * ξ)) =
        (moL2Cross φ ψ ξ * moChi (-(t * ξ))) * (moChi (s * ξ) * star (b s)) := fun s => by
      rw [show (s - t) * ξ = s * ξ + -(t * ξ) by ring, mo_chi_add]
      ring
    simp only [h2]
    rw [integral_const_mul, ← mo_meas_symbol_star]
    ring
  have hA : moMeasApply ν a ψ = ∫ t, a t • moShiftL2 t ψ ∂ν := rfl
  rw [hA, ← integral_inner (mo_meas_smul_integrable ν a ha ψ) (moMeasApply ν b φ)]
  simp_rw [inner_smul_right, hinner]
  rw [mo_meas_swap_ae ν a ha
    (fun t ξ => (moL2Cross φ ψ ξ * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ)))
    ((hκ.mul ((mo_meas_symbol_continuous ν b hb).star.comp
      continuous_snd).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * (-(p.1 * p.2))) * Complex.I)).aestronglyMeasurable)
    (fun ξ => ‖moL2Cross φ ψ ξ‖ * ∫ s, ‖b s‖ ∂ν)
    ((mo_l2_cross_integrable φ ψ).norm.mul_const _)
    (fun t ξ => by
      rw [norm_mul, norm_mul, mo_chi_norm, mul_one, norm_star]
      exact mul_le_mul_of_nonneg_left (mo_meas_symbol_norm_le ν b hb ξ) (norm_nonneg _))]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h3 : ∀ t, a t * ((moL2Cross φ ψ ξ * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ))) =
      (moL2Cross φ ψ ξ * star (moMeasSymbol ν b ξ)) * (moChi (-(t * ξ)) * a t) :=
    fun t => by ring
  simp only [h3]
  rw [integral_const_mul]
  change _ * moMeasSymbol ν a ξ = _
  ring

/-- Integrand of the Fourier-side Gram form of `U`:
`conj(𝓕Φ_{x'}) 𝓕Ψ_x · conj((u_ξ)_{yx'}) (u_ξ)_{yx}`. -/
noncomputable def moMeasGram {Y : Type*} (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (Φ Ψ : Y → MoWeightL2) (y x' x : Y) (ξ : ℝ) : ℂ :=
  moL2Cross (Φ x') (Ψ x) ξ *
    (star (moMeasSymbol ν (fun t => A t y x') ξ) * moMeasSymbol ν (fun t => A t y x) ξ)

theorem mo_meas_gram_integrable {Y : Type*} (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (Φ Ψ : Y → MoWeightL2) (y x' x : Y) :
    Integrable (moMeasGram ν A Φ Ψ y x' x) :=
  (mo_l2_cross_integrable _ _).mul_bdd
    ((mo_meas_symbol_continuous ν _ (hA y x')).star.mul
      (mo_meas_symbol_continuous ν _ (hA y x))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (mo_meas_symbol_norm_le ν _ (hA y x') ξ)
        (mo_meas_symbol_norm_le ν _ (hA y x) ξ) (norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _))

theorem mo_meas_op_inner_entry {Y : Type*} [Fintype Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (Φ Ψ : Y → MoWeightL2) (y : Y) :
    inner ℂ (moMeasOp ν A Φ y) (moMeasOp ν A Ψ y) =
      ∑ x', ∑ x, ∫ ξ, moMeasGram ν A Φ Ψ y x' x ξ := by
  simp only [moMeasOp, moMeasGram]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact mo_meas_inner_two ν (Φ x') (Ψ x) _ _ (hA y x) (hA y x')

/-- Pointwise `u_ξ† u_ξ = 1` collapses the Gram integrand to `Σ_x conj(𝓕Φ_x) 𝓕Ψ_x`. -/
theorem mo_meas_gram_collapse {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (Φ Ψ : Y → MoWeightL2) (ξ : ℝ)
    (hU : moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) :
    ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Ψ y x' x ξ = ∑ x, moL2Cross (Φ x) (Ψ x) ξ := by
  have hu := (Matrix.mem_unitaryGroup_iff').1 hU
  have hentry : ∀ x' x, ∑ y, star (moMeasSymbol ν (fun t => A t y x') ξ) *
      moMeasSymbol ν (fun t => A t y x) ξ = (1 : Matrix Y Y ℂ) x' x := fun x' x => by
    rw [← hu, Matrix.mul_apply]
    simp only [Matrix.star_apply, moMeasBlock, Matrix.of_apply]
  have h : ∀ x' x, ∑ y, moMeasGram ν A Φ Ψ y x' x ξ =
      moL2Cross (Φ x') (Ψ x) ξ * (1 : Matrix Y Y ℂ) x' x := fun x' x => by
    unfold moMeasGram
    rw [← hentry, Finset.mul_sum]
  calc ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Ψ y x' x ξ
      = ∑ x', ∑ x, ∑ y, moMeasGram ν A Φ Ψ y x' x ξ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x' _ => Finset.sum_comm
    _ = ∑ x', ∑ x, moL2Cross (Φ x') (Ψ x) ξ * (1 : Matrix Y Y ℂ) x' x := by simp only [h]
    _ = ∑ x, moL2Cross (Φ x) (Ψ x) ξ := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

/-- **`u_ξ` unitary for every `ξ` ⇒ `U = ∫ A_t ⊗ T_t dν(t)` preserves inner products** on
`ℂ^Y ⊗ L²(ℝ) ≅ (Y → L²(ℝ))`: `Σ_y ⟨(UΦ)_y, (UΨ)_y⟩ = Σ_x ⟨Φ_x, Ψ_x⟩`. Under the `L²` Fourier
transform `U` acts as multiplication by `u_ξ` (`mo_meas_inner_two`), and `u_ξ† u_ξ = 1`. -/
theorem mo_meas_op_inner {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) (Φ Ψ : Y → MoWeightL2) :
    ∑ y, inner ℂ (moMeasOp ν A Φ y) (moMeasOp ν A Ψ y) = ∑ x, inner ℂ (Φ x) (Ψ x) := by
  have hint := mo_meas_gram_integrable ν A hA Φ Ψ
  calc ∑ y, inner ℂ (moMeasOp ν A Φ y) (moMeasOp ν A Ψ y)
      = ∑ y, ∑ x', ∑ x, ∫ ξ, moMeasGram ν A Φ Ψ y x' x ξ :=
        Finset.sum_congr rfl fun y _ => mo_meas_op_inner_entry ν A hA Φ Ψ y
    _ = ∫ ξ, ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Ψ y x' x ξ := by
        rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun x' _ =>
          integrable_finsetSum _ fun x _ => hint y x' x]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_finsetSum _ fun x' _ => integrable_finsetSum _ fun x _ => hint y x' x]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [integral_finsetSum _ fun x _ => hint y x' x]
    _ = ∫ ξ, ∑ x, moL2Cross (Φ x) (Ψ x) ξ :=
        integral_congr_ae (Eventually.of_forall fun ξ =>
          mo_meas_gram_collapse ν A Φ Ψ ξ (hUnit ξ))
    _ = ∑ x, inner ℂ (Φ x) (Ψ x) := by
        rw [integral_finsetSum _ fun x _ => mo_l2_cross_integrable _ _]
        exact Finset.sum_congr rfl fun x _ => mo_l2_cross_integral _ _

/-- **Isometry**: `u_ξ` unitary for every `ξ` ⇒ `Σ_y ‖(UΦ)_y‖² = Σ_x ‖Φ_x‖²`. -/
theorem mo_meas_op_isometry {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) (Φ : Y → MoWeightL2) :
    ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2 := by
  have h := mo_meas_op_inner ν A hA hUnit Φ Φ
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

end MeasureIsometry

end Coelestis.Thermodynamics
