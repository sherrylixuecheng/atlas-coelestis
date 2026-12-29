import Coelestis.Thermodynamics.CoolingRealLineMeasureWeight
/-!
# TH-35 · Mixture identity for every `L²` weight state (finite and measure displacements)

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
Supplementary Result 1, Suppl. eqs. (68), (71)–(73): the reduced map of the weight protocol is
`∫ dk p(k) u_k ρ u_k†` with `p(k)` the momentum distribution of the weight state.

**Setting.** As in rounds 14–15: weight `L²(ℝ)` (`MoWeightL2`), translations `T_d`
(`moShiftL2`), protocols `U = Σ_{d ∈ D} V_d ⊗ T_d` (`moRealOutput`, finite `D ⊂ ℝ`) and
`U = ∫ A_t ⊗ T_t dν(t)` (`moMeasOutput`, `ν` s-finite, entries of `A` `ν`-integrable), the weight
in a pure state `ψ`. Rounds 14–15 proved the mixture identities TH-35.21 and TH-35.24 only for
Schwartz `φ`, with density `|φ̂|²`. Here the density is `|(𝓕ψ)(ξ)|²` (`moL2Density`) with
Mathlib's `L²` Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`, the Plancherel
extension), and `ψ` ranges over all of `L²(ℝ)`. No normalisation of `ψ` is assumed.

**Proof sketch.** `moChiMul c` is multiplication by `e^{2πicξ}` on `L²(ℝ)` (a `1`-Lipschitz map,
built from `MemLp.smul` with exponents `(∞, 2, 2)`). `mo_l2_fourier_shift`:
`𝓕(T_d ψ) = e^{−2πidξ} 𝓕ψ` for every `ψ`: true for Schwartz `ψ` (round 14's `mo_fourier_shift`),
both sides continuous in `ψ`, Schwartz functions dense (`DenseRange.induction_on`).
`mo_l2_coeff_fourier`: Plancherel (`Lp.inner_fourier_eq`) and the pointwise `L²` inner product give
`⟨T_{d'}ψ, T_dψ⟩ = ∫ |𝓕ψ|² e^{2πi(d'−d)ξ} dξ`. From this kernel the round-14 and round-15
computations go through verbatim with `|𝓕ψ|²` in place of `|φ̂|²`; the round-15 Fubini step is
redone with an a.e.-measurable kernel (`mo_meas_swap_ae`), since `|𝓕ψ|²` need not be continuous.

**Results.** `mo_real_mixture_l2` (TH-35.21 for every `ψ`), `mo_meas_mixture_l2` (TH-35.24 for
every `ψ`), the rank-finite versions `mo_real_mixture_l2_finite`, `mo_meas_mixture_l2_finite`
(`Σ_j p_j |ψ_j⟩⟨ψ_j|`, output extended linearly, density `Σ_j p_j |𝓕ψ_j|²`), the kernel
`mo_l2_coeff_fourier`, the mass `∫ |𝓕ψ|² = ‖ψ‖²` and the consistency `mo_l2_density_schwartz`
(`|𝓕(φ.toLp)|² = |φ̂|²` a.e.).

Not covered: trace-class weight states of infinite rank; the equivalence `U` unitary ⇔ `u_ξ`
unitary (round 15); the measure reading of Suppl. eq. (68) is round 15's. The `L²` route and the
proofs are our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform SchwartzMap ENNReal
namespace Coelestis.Thermodynamics

section L2Mixture

/-- Weight density `|(𝓕ψ)(ξ)|²` of an `L²` weight state, with Mathlib's `L²` Fourier transform
(`MeasureTheory.Lp.fourierTransformₗᵢ`, the Plancherel extension of the Schwartz transform). -/
noncomputable def moL2Density (ψ : MoWeightL2) (ξ : ℝ) : ℝ := ‖(𝓕 ψ : MoWeightL2) ξ‖ ^ 2

theorem mo_chi_memLp_top (c : ℝ) : MemLp (fun ξ : ℝ => moChi (c * ξ)) ∞ volume :=
  memLp_top_of_bound (mo_chi_continuous c).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (mo_chi_norm _).le)

/-- Multiplication by the phase `e^{2πicξ}` on `L²(ℝ)` (proof-only: it embeds a proof, so it and
its lemmas up to `mo_l2_fourier_shift` are not mirrored in the statement tree). -/
noncomputable def moChiMul (c : ℝ) (g : MoWeightL2) : MoWeightL2 :=
  MemLp.toLp _ ((mo_chi_memLp_top c).smul (r := 2) (Lp.memLp g))

theorem mo_chi_mul_coeFn (c : ℝ) (g : MoWeightL2) :
    ⇑(moChiMul c g) =ᵐ[volume] fun ξ => moChi (c * ξ) * g ξ :=
  MemLp.coeFn_toLp _

theorem mo_chi_mul_sub (c : ℝ) (g₁ g₂ : MoWeightL2) :
    moChiMul c (g₁ - g₂) = moChiMul c g₁ - moChiMul c g₂ := by
  apply Lp.ext
  filter_upwards [mo_chi_mul_coeFn c (g₁ - g₂), mo_chi_mul_coeFn c g₁, mo_chi_mul_coeFn c g₂,
    Lp.coeFn_sub g₁ g₂, Lp.coeFn_sub (moChiMul c g₁) (moChiMul c g₂)] with ξ h1 h2 h3 h4 h5
  rw [h5, h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  ring

theorem mo_chi_mul_norm_le (c : ℝ) (g : MoWeightL2) : ‖moChiMul c g‖ ≤ ‖g‖ :=
  Lp.norm_le_norm_of_ae_le (by
    filter_upwards [mo_chi_mul_coeFn c g] with ξ h
    rw [h, norm_mul, mo_chi_norm, one_mul])

theorem mo_chi_mul_continuous (c : ℝ) : Continuous (moChiMul c) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← mo_chi_mul_sub, NNReal.coe_one, one_mul]
  exact mo_chi_mul_norm_le c _

theorem mo_l2_fourier_continuous : Continuous fun ψ : MoWeightL2 => (𝓕 ψ : MoWeightL2) :=
  ContinuousFourier.continuous_fourier

/-- **Fourier transform of a translate in `L²`**: `𝓕(T_d ψ) = e^{−2πidξ} 𝓕ψ` for every
`ψ ∈ L²(ℝ)` (Schwartz case `mo_fourier_shift`, then density; both sides continuous in `ψ`). -/
theorem mo_l2_fourier_shift (d : ℝ) (ψ : MoWeightL2) :
    (𝓕 (moShiftL2 d ψ) : MoWeightL2) = moChiMul (-d) (𝓕 ψ) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on ψ
    (isClosed_eq (mo_l2_fourier_continuous.comp (moShiftL2 d).continuous)
      ((mo_chi_mul_continuous _).comp mo_l2_fourier_continuous)) fun φ => ?_
  simp only [SchwartzMap.toLpCLM_apply]
  rw [mo_shift_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ d φ)).coeFn_toLp two_ne_zero,
    mo_chi_mul_coeFn (-d) ((𝓕 φ).toLp 2), (𝓕 φ).coeFn_toLp two_ne_zero] with ξ h1 h2 h3
  rw [h1, h2, h3, mo_fourier_shift, neg_mul]

/-- **Plancherel kernel for every `L²` weight state**:
`c_{dd'} = ⟨T_{d'}ψ, T_dψ⟩ = ∫ |(𝓕ψ)(ξ)|² e^{2πi(d'−d)ξ} dξ`. -/
theorem mo_l2_coeff_fourier (ψ : MoWeightL2) (d d' : ℝ) :
    moRealCoeff ψ d d' = ∫ ξ, (moL2Density ψ ξ : ℂ) * moChi ((d' - d) * ξ) := by
  rw [moRealCoeff, ← Lp.inner_fourier_eq, mo_l2_fourier_shift, mo_l2_fourier_shift,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mo_chi_mul_coeFn (-d') (𝓕 ψ), mo_chi_mul_coeFn (-d) (𝓕 ψ)] with ξ h1 h2
  rw [h1, h2, moL2Density, RCLike.inner_apply', starRingEnd_apply, star_mul', mo_chi_star]
  set z : ℂ := (𝓕 ψ : MoWeightL2) ξ
  have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  calc moChi (-(-d' * ξ)) * star z * (moChi (-d * ξ) * z)
      = (star z * z) * (moChi (-(-d' * ξ)) * moChi (-d * ξ)) := by ring
    _ = _ := by
      rw [hzz, ← mo_chi_add]
      congr 2
      ring

theorem mo_l2_density_nonneg (ψ : MoWeightL2) (ξ : ℝ) : 0 ≤ moL2Density ψ ξ := by
  unfold moL2Density
  positivity

theorem mo_l2_density_integrable (ψ : MoWeightL2) : Integrable (moL2Density ψ) := by
  unfold moL2Density
  have h : MemLp (⇑(𝓕 ψ : MoWeightL2)) ((2 : ℕ) : ℝ≥0∞) volume := by
    rw [Nat.cast_ofNat]
    exact Lp.memLp _
  exact h.integrable_norm_pow (by norm_num)

theorem mo_l2_weighted_integrable (ψ : MoWeightL2) (c : ℝ) :
    Integrable (fun ξ => (moL2Density ψ ξ : ℂ) * moChi (c * ξ)) :=
  (mo_l2_density_integrable ψ).ofReal.mul_bdd (mo_chi_continuous c).aestronglyMeasurable
    (Eventually.of_forall fun _ => (mo_chi_norm _).le)

/-- Total mass: `∫ |𝓕ψ|² = ‖ψ‖²`. -/
theorem mo_l2_density_integral (ψ : MoWeightL2) : ∫ ξ, moL2Density ψ ξ = ‖ψ‖ ^ 2 := by
  have h := mo_l2_coeff_fourier ψ 0 0
  simp only [sub_self, zero_mul, mo_chi_zero, mul_one, integral_complex_ofReal] at h
  have h2 : moRealCoeff ψ 0 0 = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [moRealCoeff, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map]
    push_cast
    rfl
  exact_mod_cast h.symm.trans h2

/-- Consistency with rounds 14–15: for Schwartz `φ` the `L²` density is `|φ̂|²` a.e. -/
theorem mo_l2_density_schwartz (φ : 𝓢(ℝ, ℂ)) :
    moL2Density (φ.toLp 2) =ᵐ[volume] moRealDensity φ := by
  filter_upwards [(𝓕 φ).coeFn_toLp two_ne_zero (μ := volume)] with ξ h
  rw [moL2Density, SchwartzMap.toLp_fourier_eq, h, moRealDensity]

theorem mo_real_entry_expand_gen {Y : Type*} [Fintype Y] (D : Finset ℝ)
    (V : ℝ → Matrix Y Y ℂ) (r : ℝ) (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (r : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' =
      ∑ d ∈ D, ∑ d' ∈ D, (r : ℂ) * moChi ((d' - d) * ξ) * (V d * M * (V d')ᴴ) y y' := by
  rw [mo_real_block_conj, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

theorem mo_real_entry_integrable_l2 {Y : Type*} [Fintype Y] (D : Finset ℝ)
    (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moL2Density ψ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  simp_rw [mo_real_entry_expand_gen]
  exact integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun d' _ =>
    (mo_l2_weighted_integrable ψ _).mul_const _

/-- **Lebesgue-integral mixture of unitaries for every `L²` weight state** (finitely many real
displacements; extends TH-35.21 from Schwartz `φ` to every `ψ ∈ L²(ℝ)`): entrywise,
`Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†) = ∫ |(𝓕ψ)(ξ)|² u_ξ M u_ξ† dξ`. No hypothesis on `ψ`, `D` or `V`. -/
theorem mo_real_mixture_l2 {Y : Type*} [Fintype Y] [DecidableEq Y] (D : Finset ℝ)
    (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (M : Matrix Y Y ℂ) (y y' : Y) :
    moRealOutput D V ψ M y y' =
      ∫ ξ, (moL2Density ψ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  simp_rw [mo_real_entry_expand_gen]
  rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun d' _ =>
    (mo_l2_weighted_integrable ψ _).mul_const _, mo_real_output_kernel, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ fun d' _ => (mo_l2_weighted_integrable ψ _).mul_const _,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [integral_mul_const, ← mo_l2_coeff_fourier, Matrix.smul_apply, smul_eq_mul]

/-- Rank-finite weight states `Σ_j p_j |ψ_j⟩⟨ψ_j|` (output extended linearly): the mixture
identity with density `Σ_j p_j |𝓕ψ_j|²`. -/
theorem mo_real_mixture_l2_finite {Y K : Type*} [Fintype Y] [DecidableEq Y] [Fintype K]
    (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    (∑ j, (p j : ℂ) • moRealOutput D V (ψ j) M) y y' =
      ∫ ξ, ((∑ j, p j * moL2Density (ψ j) ξ : ℝ) : ℂ) *
        (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mo_real_mixture_l2]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (mo_real_entry_integrable_l2 D V (ψ j) M y y').const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Fubini on `ν × volume` for an a.e.-strongly-measurable kernel dominated by an integrable
`g(ξ)` (round 15's `mo_meas_swap` without continuity). -/
theorem mo_meas_swap_ae (ν : Measure ℝ) [SFinite ν] (a : ℝ → ℂ) (ha : Integrable a ν)
    (f : ℝ → ℝ → ℂ) (hf : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) (ν.prod volume))
    (g : ℝ → ℝ) (hg : Integrable g) (hfg : ∀ t ξ, ‖f t ξ‖ ≤ g ξ) :
    ∫ t, a t * (∫ ξ, f t ξ) ∂ν = ∫ ξ, ∫ t, a t * f t ξ ∂ν := by
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans
    (integral_integral_swap (f := fun t ξ => a t * f t ξ) ?_)
  · exact (integral_const_mul (a t) _).symm
  refine Integrable.mono' (ha.norm.mul_prod hg)
    (ha.aestronglyMeasurable.comp_fst.mul hf)
    (Eventually.of_forall fun p => ?_)
  show ‖a p.1 * f p.1 p.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hfg _ _) (norm_nonneg _)

theorem mo_l2_density_aesm (ψ : MoWeightL2) :
    AEStronglyMeasurable (fun ξ => (moL2Density ψ ξ : ℂ)) volume :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable
    (mo_l2_density_integrable ψ).aestronglyMeasurable

theorem mo_meas_pair_integrable_l2 (ν : Measure ℝ) (ψ : MoWeightL2) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    Integrable fun ξ => (moL2Density ψ ξ : ℂ) *
      (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) :=
  (mo_l2_density_integrable ψ).ofReal.mul_bdd
    ((mo_meas_symbol_continuous ν b hb).star.mul
      (mo_meas_symbol_continuous ν a ha)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (mo_meas_symbol_norm_le ν b hb ξ) (mo_meas_symbol_norm_le ν a ha ξ)
        (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))

/-- **Kernel of the measure protocol for every `L²` weight state**:
`⟨∫ b(s) T_s ψ dν, ∫ a(t) T_t ψ dν⟩ = ∫ |(𝓕ψ)(ξ)|² conj(b̂(ξ)) â(ξ) dξ`. -/
theorem mo_meas_inner_l2 (ν : Measure ℝ) [SFinite ν] (ψ : MoWeightL2) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b ψ) (moMeasApply ν a ψ) =
      ∫ ξ, (moL2Density ψ ξ : ℂ) * (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  have hdens : ∀ ξ, ‖(moL2Density ψ ξ : ℂ)‖ = moL2Density ψ ξ := fun ξ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (mo_l2_density_nonneg ψ ξ)]
  have hbstar : Integrable (fun s => star (b s)) ν :=
    Integrable.mono' hb.norm (continuous_star.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (Eventually.of_forall fun s => le_of_eq (norm_star _))
  have hρ := (mo_l2_density_aesm ψ).comp_snd (μ := ν)
  have hinner : ∀ t, inner ℂ (moMeasApply ν b ψ) (moShiftL2 t ψ) =
      ∫ ξ, ((moL2Density ψ ξ : ℂ) * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ)) := by
    intro t
    rw [moMeasApply, mo_inner_integral_left ν (mo_meas_smul_integrable ν b hb ψ)]
    have h1 : ∀ s, inner ℂ (b s • moShiftL2 s ψ) (moShiftL2 t ψ) =
        star (b s) * ∫ ξ, (moL2Density ψ ξ : ℂ) * moChi ((s - t) * ξ) := fun s => by
      rw [inner_smul_left, starRingEnd_apply, ← mo_l2_coeff_fourier ψ t s]
      rfl
    simp_rw [h1]
    rw [mo_meas_swap_ae ν _ hbstar (fun s ξ => (moL2Density ψ ξ : ℂ) * moChi ((s - t) * ξ))
      (hρ.mul (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * ((p.1 - t) * p.2)) * Complex.I)).aestronglyMeasurable)
      (moL2Density ψ) (mo_l2_density_integrable ψ)
      (fun s ξ => le_of_eq (by rw [norm_mul, mo_chi_norm, mul_one, hdens]))]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h2 : ∀ s, star (b s) * ((moL2Density ψ ξ : ℂ) * moChi ((s - t) * ξ)) =
        ((moL2Density ψ ξ : ℂ) * moChi (-(t * ξ))) * (moChi (s * ξ) * star (b s)) :=
      fun s => by
        rw [show (s - t) * ξ = s * ξ + -(t * ξ) by ring, mo_chi_add]
        ring
    simp only [h2]
    rw [integral_const_mul, ← mo_meas_symbol_star]
    ring
  have hA : moMeasApply ν a ψ = ∫ t, a t • moShiftL2 t ψ ∂ν := rfl
  rw [hA, ← integral_inner (mo_meas_smul_integrable ν a ha ψ) (moMeasApply ν b ψ)]
  simp_rw [inner_smul_right, hinner]
  rw [mo_meas_swap_ae ν a ha
    (fun t ξ => ((moL2Density ψ ξ : ℂ) * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ)))
    ((hρ.mul ((mo_meas_symbol_continuous ν b hb).star.comp
      continuous_snd).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * (-(p.1 * p.2))) * Complex.I)).aestronglyMeasurable)
    (fun ξ => moL2Density ψ ξ * ∫ s, ‖b s‖ ∂ν)
    ((mo_l2_density_integrable ψ).mul_const _)
    (fun t ξ => by
      rw [norm_mul, norm_mul, mo_chi_norm, mul_one, norm_star, hdens]
      exact mul_le_mul_of_nonneg_left (mo_meas_symbol_norm_le ν b hb ξ)
        (mo_l2_density_nonneg ψ ξ))]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h3 : ∀ t, a t * (((moL2Density ψ ξ : ℂ) * star (moMeasSymbol ν b ξ)) *
      moChi (-(t * ξ))) =
      ((moL2Density ψ ξ : ℂ) * star (moMeasSymbol ν b ξ)) * (moChi (-(t * ξ)) * a t) :=
    fun t => by ring
  simp only [h3]
  rw [integral_const_mul]
  change _ * moMeasSymbol ν a ξ = _
  ring

theorem mo_meas_entry_expand_gen {Y : Type*} [Fintype Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (r : ℝ) (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (r : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' =
      ∑ x, ∑ x', M x x' * ((r : ℂ) *
        (star (moMeasSymbol ν (fun t => A t y' x') ξ) * moMeasSymbol ν (fun t => A t y x) ξ)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, moMeasBlock, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

theorem mo_meas_entry_integrable_l2 {Y : Type*} [Fintype Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moL2Density ψ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  simp_rw [mo_meas_entry_expand_gen]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ =>
    (mo_meas_pair_integrable_l2 ν ψ _ _ (hA y x) (hA y' x')).const_mul _

/-- **Mixture identity for a displacement measure and every `L²` weight state** (extends
TH-35.24 from Schwartz `φ` to every `ψ ∈ L²(ℝ)`): entrywise,
`Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†) = ∫ |(𝓕ψ)(ξ)|² u_ξ M u_ξ† dξ`, `u_ξ = ∫ e^{−2πitξ} A_t dν(t)`. -/
theorem mo_meas_mixture_l2 {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    moMeasOutput ν A ψ M y y' =
      ∫ ξ, (moL2Density ψ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  have hint : ∀ x ∈ (univ : Finset Y), Integrable (fun ξ => ∑ x', M x x' *
      ((moL2Density ψ ξ : ℂ) * (star (moMeasSymbol ν (fun t => A t y' x') ξ) *
        moMeasSymbol ν (fun t => A t y x) ξ))) := fun x _ =>
    integrable_finsetSum _ fun x' _ =>
      (mo_meas_pair_integrable_l2 ν ψ _ _ (hA y x) (hA y' x')).const_mul _
  simp_rw [mo_meas_entry_expand_gen]
  rw [integral_finsetSum _ hint]
  simp only [moMeasOutput, Matrix.sum_apply, Matrix.smul_apply, moWeightTraceRankOne,
    Matrix.of_apply, smul_eq_mul, mo_meas_op_single]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun x' _ =>
    (mo_meas_pair_integrable_l2 ν ψ _ _ (hA y x) (hA y' x')).const_mul _]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [integral_const_mul, mo_meas_inner_l2 ν ψ _ _ (hA y x) (hA y' x')]

/-- Rank-finite weight states for a displacement measure: density `Σ_j p_j |𝓕ψ_j|²`. -/
theorem mo_meas_mixture_l2_finite {Y K : Type*} [Fintype Y] [DecidableEq Y] [Fintype K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (p : K → ℝ) (ψ : K → MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    (∑ j, (p j : ℂ) • moMeasOutput ν A (ψ j) M) y y' =
      ∫ ξ, ((∑ j, p j * moL2Density (ψ j) ξ : ℝ) : ℂ) *
        (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mo_meas_mixture_l2 ν A hA]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ =>
    (mo_meas_entry_integrable_l2 ν A hA (ψ j) M y y').const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end L2Mixture

end Coelestis.Thermodynamics
