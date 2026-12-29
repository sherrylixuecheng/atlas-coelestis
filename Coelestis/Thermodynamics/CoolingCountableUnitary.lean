import Coelestis.Thermodynamics.CoolingCountableWeight
/-!
# TH-35 · Unitarity of `U = ∫ A_t ⊗ T_t dν(t)` on `ℓ²(system × countable bath) ⊗ L²(ℝ)`

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
The protocol of the paper is `U = ∫ dx A_x ⊗ e^{ixΠ}` on system ⊗ bath ⊗ weight, commuting with
weight translations (arXiv v4 eq. (6), Suppl. eq. (68)), with momentum blocks `u_k` (Suppl. eqs.
(72)–(73)); the bath may be infinite-dimensional with finitely many levels below each energy
(Suppl. §I.2, eq. (26)). Round 18 proved `U unitary ⇔ u_ξ unitary for every ξ` for a finite index
set; round 21 used "every `u_ξ` is unitary on `ℓ²(σ × ι)`" as the hypothesis for a countable bath.

**Setting.** A countable index set `Y` (system × bath levels); the Hilbert space
`ℓ²(Y; L²(ℝ)) = lp (fun _ : Y => MoWeightL2) 2` (`= ℓ²(Y) ⊗ L²(ℝ)`); a displacement measure `ν`
(s-finite) and a matrix family `A_t` on `Y` with `ν`-integrable entries. An operator `U` on
`ℓ²(Y; L²(ℝ))` *is the protocol* `∫ A_t ⊗ T_t dν(t)` when on every elementary tensor
`U(e_x ⊗ ψ)_y = ∫ A_t(y,x) T_t ψ dν(t)` (`hU`). A bounded operator is fixed by these values, since
the finitely supported vectors are dense.

**Results.**
* `mo_meas_symbol_hasSum_ae`: if `φ ↦ (∫ a_y(t) T_t φ dν)_y` multiplies `Σ_y ‖·‖²` by `C`, then
  `Σ_y |â_y(ξ)|² = C` for almost every `ξ` (test with `𝓕φ = 1_s` for every set `s` of finite
  measure; monotone convergence; uniqueness of densities).
* `mo_meas_lp_isometry_orthonormal_ae`: `U` isometric ⇒ the columns of `u_ξ` are orthonormal in
  `ℓ²(Y)` for almost every `ξ` (norms from the lemma above; cross terms by polarisation with
  `e_x ⊗ φ + c e_{x'} ⊗ φ`, `c ∈ {1, i}`).
* `mo_meas_lp_adjoint_single`: for unitary `U`, `U†(e_y ⊗ φ)_x = ∫ conj(A_{−s}(y,x)) T_s φ d(ν∘neg)`,
  so the rows of `u_ξ` are orthonormal for almost every `ξ` (`mo_meas_lp_unitary_symbol_ae`).
* `mo_meas_lp_unitary_symbol_unitary_ae`: `U` unitary ⇒ for almost every `ξ`, `u_ξ` is the matrix of
  a unitary operator on `ℓ²(Y)`.
* `mo_meas_lp_unitary_of_symbol_ae`: conversely, if `u_ξ` is the matrix of a unitary on `ℓ²(Y)` for
  almost every `ξ`, then there is a unitary `U` on `ℓ²(Y; L²(ℝ))` that is the protocol.
* `mo_meas_lp_unitary_iff`: the equivalence (`U` unitary ⇔ `u_ξ` unitary for a.e. `ξ`).
* The floor, the `T'` bound and the eq. (14) time law of round 21 with unitarity stated on `U`
  itself (`mo_meas_lp_countable_excited_population_floor`, `…_final_temperature_lower_bound`,
  `…_power_entropy_eventual_time_bound`, `…_radiation_eventual_time_bound`).
* **Coherent initial system states** (round 8's argument for the countable bath). For a system
  matrix `M`, `moMeasCohPop` is the population of `y` after `U` and the partial trace over the
  weight for the input `M ⊗ |b⟩⟨b| ⊗ |ψ⟩⟨ψ|`, and `moMeasFinalExcitedCohI` sums it against the bath
  Gibbs weights and the weight mixture: the final excited population of `U (ρ_S ⊗ γ_B ⊗ ρ_W) U†`
  with the partial trace over `ℓ²(bath)` and `L²(ℝ)`. For diagonal `M` it is round 20/21's
  `moFinalExcitedI` (`mo_meas_coh_final_diagonal`). With `λ_min • 1 ≤ ρ_S` (Loewner) the floor,
  the `T'` bound and the eq. (14) time law hold (`mo_meas_lp_coherent_excited_population_floor`,
  `mo_meas_lp_coherent_final_temperature_lower_bound`,
  `mo_meas_lp_coherent_radiation_eventual_time_bound`). Proof: Gram positivity
  `Re Σ R_{ss'} ⟨w_{s'}, w_s⟩ ≥ 0` for `R = ρ_S − λ_min 1 ⪰ 0` (`mo_coh_gram_nonneg`), the bound
  `≤ (Σ|ρ_{ss'}|) Σ_s ‖w_s‖²` for summability (`mo_coh_gram_le`), and monotone comparison of the
  three sums (weight, bath, final level) with round 20's diagonal output for populations `λ_min`.

**Almost every ξ, not every ξ.** For a finite index set `ξ ↦ u_ξ` is continuous, so round 18 gets
every `ξ`. For an infinite index set the column norm `Σ_y |u_ξ(y,x)|²` is only lower
semicontinuous; it can equal `1` off a null set and be smaller on it while `U` is unitary (see
the round-22 report). So the countable-bath equivalence is stated almost everywhere.

**Proof sketch for the converse.** For each `x`, `ψ ↦ (∫ A_t(y,x) T_t ψ dν)_y` is a linear isometry
`L²(ℝ) → ℓ²(Y; L²(ℝ))` (Fourier side: `Σ_y ∫ conj(𝓕ψ) 𝓕φ conj(u(y,x)) u(y,x') dξ`, dominated
convergence, orthonormal columns), and different `x` have orthogonal ranges; Mathlib's
`OrthogonalFamily.linearIsometry` assembles them into an isometry `T`. The same construction for
the reflected adjoint protocol gives `S`, and `⟨T e_x ⊗ a, e_y ⊗ b⟩ = ⟨e_x ⊗ a, S e_y ⊗ b⟩` on
elementary tensors extends by density, so `T S = 1` and `T` is onto
(`mo_lp_surjective_of_adjoint`).

Retained (as in round 21): finite system, bath with summable Gibbs weights, support-form work cap,
infinite-rank weight state, bath bridges and access laws as premises. The system state may now be
coherent (`λ_min • 1 ≤ ρ_S`). Catalogue: TH-35 (proposals TH-35.51–TH-35.57 in
`B-TH35/catalog-draft.toml`). The proofs are our own.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped ENNReal FourierTransform
namespace Coelestis.Thermodynamics

section CountableUnitary

/-! ### Real sums from `ℝ≥0∞` sums, and an almost-everywhere probability average -/

/-- `if x = x then a else b = a` (stated once to avoid the deprecated `if_pos`). -/
theorem mo_ite_self {Y : Type*} [DecidableEq Y] (x : Y) (a b : ℂ) :
    (if x = x then a else b) = a := by simp

theorem mo_hasSum_of_ennreal_tsum {Y : Type*} (f : Y → ℝ) (c : ℝ) (hf : ∀ y, 0 ≤ f y)
    (hc : 0 ≤ c) (h : ∑' y, ENNReal.ofReal (f y) = ENNReal.ofReal c) : HasSum f c := by
  have hne : ∑' y, ENNReal.ofReal (f y) ≠ ⊤ := by rw [h]; exact ENNReal.ofReal_ne_top
  have hs : Summable f := by
    have := ENNReal.summable_toReal hne
    simpa only [ENNReal.toReal_ofReal (hf _)] using this
  refine hs.hasSum_iff.2 ?_
  have h2 := ENNReal.ofReal_tsum_of_nonneg hf hs
  rw [h] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) hc).1 h2

/-- `Σ_y ∫ f g_y = C ∫ f` when `Σ_y g_y = C` almost everywhere (monotone convergence). -/
theorem mo_hasSum_integral_of_ae_hasSum {Y : Type*} [Countable Y] (f : ℝ → ℝ) (g : Y → ℝ → ℝ)
    (C : ℝ) (hf : Integrable f) (hf0 : ∀ ξ, 0 ≤ f ξ) (hg0 : ∀ y ξ, 0 ≤ g y ξ) (hC : 0 ≤ C)
    (hgc : ∀ y, Continuous (g y)) (hg : ∀ᵐ ξ, HasSum (fun y => g y ξ) C) :
    HasSum (fun y => ∫ ξ, f ξ * g y ξ) (C * ∫ ξ, f ξ) := by
  have hle : ∀ᵐ ξ, ∀ y, g y ξ ≤ C :=
    hg.mono fun ξ h y => le_hasSum h y (fun z _ => hg0 z ξ)
  have hint : ∀ y, Integrable (fun ξ => f ξ * g y ξ) := fun y =>
    (hf.mul_const C).mono (hf.aestronglyMeasurable.mul (hgc y).aestronglyMeasurable)
      (hle.mono fun ξ h => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ξ) (hg0 y ξ)),
          abs_of_nonneg (mul_nonneg (hf0 ξ) hC)]
        exact mul_le_mul_of_nonneg_left (h y) (hf0 ξ))
  have hnn : ∀ y, 0 ≤ ∫ ξ, f ξ * g y ξ := fun y =>
    integral_nonneg fun ξ => mul_nonneg (hf0 ξ) (hg0 y ξ)
  refine mo_hasSum_of_ennreal_tsum _ _ hnn (mul_nonneg hC (integral_nonneg hf0)) ?_
  have h1 : ∀ y, ENNReal.ofReal (∫ ξ, f ξ * g y ξ) = ∫⁻ ξ, ENNReal.ofReal (f ξ * g y ξ) :=
    fun y => ofReal_integral_eq_lintegral_ofReal (hint y)
      (Eventually.of_forall fun ξ => mul_nonneg (hf0 ξ) (hg0 y ξ))
  simp_rw [h1]
  rw [← lintegral_tsum fun y => (hint y).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hf.const_mul C)
      (Eventually.of_forall fun ξ => mul_nonneg hC (hf0 ξ))]
  refine lintegral_congr_ae (hg.mono fun ξ hξ => ?_)
  beta_reduce
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf0 ξ) (hg0 y ξ))
    (hξ.summable.mul_left (f ξ)), tsum_mul_left, hξ.tsum_eq, mul_comm]

/-! ### From an isometric family of coefficients to its symbols -/

/-- **Symbols of an isometric family, almost everywhere.** If the map
`φ ↦ (∫ a_y(t) T_t φ dν(t))_y` multiplies `Σ_y ‖·‖²` by `C ≥ 0` for every `φ ∈ L²(ℝ)`, then
`Σ_y |â_y(ξ)|² = C` for almost every `ξ`. -/
theorem mo_meas_symbol_hasSum_ae {Y : Type*} [Countable Y] (ν : Measure ℝ) [SFinite ν]
    (a : Y → ℝ → ℂ) (ha : ∀ y, Integrable (a y) ν) {C : ℝ} (hC : 0 ≤ C)
    (hIso : ∀ φ : MoWeightL2, HasSum (fun y => ‖moMeasApply ν (a y) φ‖ ^ 2) (C * ‖φ‖ ^ 2)) :
    ∀ᵐ ξ, HasSum (fun y => ‖moMeasSymbol ν (a y) ξ‖ ^ 2) C := by
  have hgc : ∀ y, Continuous fun ξ => ‖moMeasSymbol ν (a y) ξ‖ ^ 2 := fun y =>
    (mo_meas_symbol_continuous ν _ (ha y)).norm.pow 2
  have hFm : Measurable fun ξ => ∑' y, ENNReal.ofReal (‖moMeasSymbol ν (a y) ξ‖ ^ 2) :=
    Measurable.tsum fun y => (hgc y).measurable.ennreal_ofReal
  have hkey : ∀ φ : MoWeightL2, ∫⁻ ξ, ENNReal.ofReal (moL2Density φ ξ) *
      ∑' y, ENNReal.ofReal (‖moMeasSymbol ν (a y) ξ‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (C * moL2Density φ ξ) := by
    intro φ
    have hρ := mo_l2_density_integrable φ
    have hρ0 := mo_l2_density_nonneg φ
    have hint : ∀ y, Integrable (fun ξ => moL2Density φ ξ * ‖moMeasSymbol ν (a y) ξ‖ ^ 2) :=
      fun y => (hρ.mul_const ((∫ t, ‖a y t‖ ∂ν) ^ 2)).mono
        (hρ.aestronglyMeasurable.mul (hgc y).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ0 ξ) (sq_nonneg _)),
            abs_of_nonneg (mul_nonneg (hρ0 ξ) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (mo_meas_symbol_norm_le ν _ (ha y) ξ) 2) (hρ0 ξ))
    have h1 : ∀ y, ENNReal.ofReal (‖moMeasApply ν (a y) φ‖ ^ 2) =
        ∫⁻ ξ, ENNReal.ofReal (moL2Density φ ξ * ‖moMeasSymbol ν (a y) ξ‖ ^ 2) := fun y => by
      rw [mo_meas_apply_norm_sq ν (a y) (ha y) φ, ofReal_integral_eq_lintegral_ofReal (hint y)
        (Eventually.of_forall fun ξ => mul_nonneg (hρ0 ξ) (sq_nonneg _))]
    have h2 := congrArg ENNReal.ofReal (hIso φ).tsum_eq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => sq_nonneg _) (hIso φ).summable] at h2
    simp_rw [h1] at h2
    rw [← lintegral_tsum fun y => (hint y).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      ← mo_l2_density_integral φ, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hρ.const_mul C)
        (Eventually.of_forall fun ξ => mul_nonneg hC (hρ0 ξ))] at h2
    rw [← h2]
    refine lintegral_congr fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => (ENNReal.ofReal_mul (hρ0 ξ)).symm
  have hset : ∀ s : Set ℝ, MeasurableSet s → volume s < ∞ →
      ∫⁻ ξ in s, ∑' y, ENNReal.ofReal (‖moMeasSymbol ν (a y) ξ‖ ^ 2) =
        ∫⁻ ξ in s, ENNReal.ofReal C := by
    intro s hs hsf
    set g0 : MoWeightL2 := indicatorConstLp 2 hs hsf.ne (1 : ℂ)
    have hρs : moL2Density (𝓕⁻ g0) =ᵐ[volume] s.indicator fun _ => (1 : ℝ) := by
      unfold moL2Density
      rw [FourierInvPair.fourier_fourierInv_eq]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (s := s) (hs := hs)
        (hμs := hsf.ne) (c := (1 : ℂ))] with ξ hξ
      rw [hξ]
      by_cases hm : ξ ∈ s <;> simp [hm]
    rw [← lintegral_indicator hs, ← lintegral_indicator hs]
    calc ∫⁻ ξ, s.indicator (fun ξ => ∑' y, ENNReal.ofReal (‖moMeasSymbol ν (a y) ξ‖ ^ 2)) ξ
        = ∫⁻ ξ, ENNReal.ofReal (moL2Density (𝓕⁻ g0) ξ) *
            ∑' y, ENNReal.ofReal (‖moMeasSymbol ν (a y) ξ‖ ^ 2) :=
          lintegral_congr_ae (hρs.mono fun ξ hξ => by
            beta_reduce
            rw [hξ]
            by_cases hm : ξ ∈ s <;> simp [hm])
      _ = ∫⁻ ξ, ENNReal.ofReal (C * moL2Density (𝓕⁻ g0) ξ) := hkey _
      _ = ∫⁻ ξ, s.indicator (fun _ => ENNReal.ofReal C) ξ :=
          lintegral_congr_ae (hρs.mono fun ξ hξ => by
            beta_reduce
            rw [hξ]
            by_cases hm : ξ ∈ s <;> simp [hm])
  have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hFm measurable_const hset
  filter_upwards [hae] with ξ hξ
  exact mo_hasSum_of_ennreal_tsum _ _ (fun y => sq_nonneg _) hC hξ

/-! ### Linearity of the protocol entries -/

theorem mo_meas_apply_add_smul (ν : Measure ℝ) (a b : ℝ → ℂ) (ha : Integrable a ν)
    (hb : Integrable b ν) (c : ℂ) (φ : MoWeightL2) :
    moMeasApply ν (fun t => a t + c * b t) φ = moMeasApply ν a φ + c • moMeasApply ν b φ := by
  unfold moMeasApply
  simp_rw [add_smul, mul_smul]
  have hb' : Integrable (fun t => c • (b t • moShiftL2 t φ)) ν :=
    (mo_meas_smul_integrable ν b hb φ).smul c
  rw [integral_add (mo_meas_smul_integrable ν a ha φ) hb', integral_smul]

theorem mo_meas_symbol_add_smul (ν : Measure ℝ) (a b : ℝ → ℂ) (ha : Integrable a ν)
    (hb : Integrable b ν) (c : ℂ) (ξ : ℝ) :
    moMeasSymbol ν (fun t => a t + c * b t) ξ = moMeasSymbol ν a ξ + c * moMeasSymbol ν b ξ := by
  have hc : Continuous fun t : ℝ => moChi (-(t * ξ)) := by unfold moChi; fun_prop
  have hint : ∀ f : ℝ → ℂ, Integrable f ν → Integrable (fun t => moChi (-(t * ξ)) * f t) ν :=
    fun f hf => Integrable.mono' hf.norm (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun t => le_of_eq (by rw [norm_mul, mo_chi_norm, one_mul]))
  unfold moMeasSymbol
  have hfun : (fun t => moChi (-(t * ξ)) * (a t + c * b t)) =
      fun t => moChi (-(t * ξ)) * a t + c * (moChi (-(t * ξ)) * b t) := by
    funext t; ring
  rw [hfun, integral_add (hint a ha) ((hint b hb).const_mul c), integral_const_mul]

theorem mo_meas_apply_add_state (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν)
    (ψ φ : MoWeightL2) : moMeasApply ν a (ψ + φ) = moMeasApply ν a ψ + moMeasApply ν a φ := by
  unfold moMeasApply
  simp_rw [map_add, smul_add]
  exact integral_add (mo_meas_smul_integrable ν a ha ψ) (mo_meas_smul_integrable ν a ha φ)

theorem mo_meas_apply_smul_state (ν : Measure ℝ) (a : ℝ → ℂ) (c : ℂ) (ψ : MoWeightL2) :
    moMeasApply ν a (c • ψ) = c • moMeasApply ν a ψ := by
  unfold moMeasApply
  simp_rw [map_smul, smul_comm (a _) c]
  exact integral_smul c _

/-! ### `ℓ²` helpers -/

theorem mo_lp_hasSum_norm_sq {Y E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : Y => E) 2) : HasSum (fun y => ‖f y‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem mo_hasSum_norm_sq_of_star {Y : Type*} (f : Y → ℂ)
    (h : HasSum (fun y => star (f y) * f y) 1) : HasSum (fun y => ‖f y‖ ^ 2) 1 := by
  have h2 : HasSum (fun y => ((‖f y‖ ^ 2 : ℝ) : ℂ)) ((1 : ℝ) : ℂ) := by
    convert h using 1
    funext y
    rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
  exact Complex.hasSum_ofReal.1 h2

theorem mo_hasSum_star_of_norm_sq {Y : Type*} (f : Y → ℂ)
    (h : HasSum (fun y => ‖f y‖ ^ 2) 1) : HasSum (fun y => star (f y) * f y) 1 := by
  have h2 := Complex.hasSum_ofReal.2 h
  convert h2 using 1
  funext y
  rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']

/-- Polarisation for square-summable sequences: unit norms and `‖u + v‖² = ‖u + i v‖² = 2` give
`Σ_y conj(u_y) v_y = 0`. -/
theorem mo_hasSum_inner_of_polar {Y : Type*} (u v : Y → ℂ)
    (hu : HasSum (fun y => ‖u y‖ ^ 2) 1) (hv : HasSum (fun y => ‖v y‖ ^ 2) 1)
    (h1 : HasSum (fun y => ‖u y + 1 * v y‖ ^ 2) 2)
    (hI : HasSum (fun y => ‖u y + Complex.I * v y‖ ^ 2) 2) :
    HasSum (fun y => star (u y) * v y) 0 := by
  have hre : ∀ y, (star (u y) * v y).re =
      (‖u y + 1 * v y‖ ^ 2 - ‖u y‖ ^ 2 - ‖v y‖ ^ 2) / 2 := fun y => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have him : ∀ y, (star (u y) * v y).im =
      (‖u y‖ ^ 2 + ‖v y‖ ^ 2 - ‖u y + Complex.I * v y‖ ^ 2) / 2 := fun y => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [Complex.hasSum_iff]
  refine ⟨?_, ?_⟩
  · simp only [hre, Complex.zero_re]
    have := ((h1.sub hu).sub hv).div_const 2
    convert this using 1
    norm_num
  · simp only [him, Complex.zero_im]
    have := ((hu.add hv).sub hI).div_const 2
    convert this using 1
    norm_num

/-- Two continuous linear functionals on `ℓ²(Y; G)` that agree on every `e_y ⊗ g` are equal. -/
theorem mo_lp_clm_ext {Y G : Type*} [DecidableEq Y] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f₁ f₂ : lp (fun _ : Y => G) 2 →L[ℂ] ℂ)
    (h : ∀ y g, f₁ (lp.single 2 y g) = f₂ (lp.single 2 y g)) : f₁ = f₂ := by
  refine ContinuousLinearMap.ext fun Ψ => ?_
  have hs := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top Ψ
  exact (hs.mapL f₁).unique (by simpa only [h] using hs.mapL f₂)

/-- **Onto from an isometric adjoint.** If two isometries `T, S` of `ℓ²(Y; G)` satisfy
`⟨T(e_x ⊗ a), e_y ⊗ b⟩ = ⟨e_x ⊗ a, S(e_y ⊗ b)⟩` on elementary tensors, then `T S = 1`, so `T` is onto. -/
theorem mo_lp_surjective_of_adjoint {Y G : Type*} [DecidableEq Y] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (T S : lp (fun _ : Y => G) 2 →ₗᵢ[ℂ] lp (fun _ : Y => G) 2)
    (h : ∀ x y (a b : G), inner ℂ (T (lp.single 2 x a)) (lp.single 2 y b) =
      inner ℂ (lp.single 2 x a) (S (lp.single 2 y b))) :
    Function.Surjective T := by
  have h1 : ∀ x a Ψ, inner ℂ (T (lp.single 2 x a)) Ψ = inner ℂ (lp.single 2 x a) (S Ψ) := by
    intro x a Ψ
    have := mo_lp_clm_ext (innerSL ℂ (T (lp.single 2 x a)))
      ((innerSL ℂ (lp.single 2 x a)).comp S.toContinuousLinearMap) (fun y b => by
        simpa only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap] using h x y a b)
    simpa only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] using DFunLike.congr_fun this Ψ
  have h2 : ∀ Ψ Φ, inner ℂ Ψ (T Φ) = inner ℂ (S Ψ) Φ := by
    intro Ψ Φ
    have := mo_lp_clm_ext ((innerSL ℂ Ψ).comp T.toContinuousLinearMap) (innerSL ℂ (S Ψ))
      (fun x a => by
        simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap]
        rw [← inner_conj_symm, h1, inner_conj_symm])
    simpa only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] using DFunLike.congr_fun this Φ
  intro Ψ
  refine ⟨S Ψ, ?_⟩
  have h3 : inner ℂ (T (S Ψ)) Ψ = inner ℂ (S Ψ) (S Ψ) := by
    rw [← inner_conj_symm, h2, inner_conj_symm]
  have h4 : ‖T (S Ψ) - Ψ‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), h3, inner_self_eq_norm_sq, LinearIsometry.norm_map,
      LinearIsometry.norm_map]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

/-- Pythagoras for two elementary tensors on different sites. -/
theorem mo_lp_single_add_norm_sq {Y G : Type*} [DecidableEq Y] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {x x' : Y} (hxx : x ≠ x') (φ : G) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖(lp.single 2 x φ + c • lp.single 2 x' φ : lp (fun _ : Y => G) 2)‖ ^ 2 = 2 * ‖φ‖ ^ 2 := by
  have h0 : inner ℂ (lp.single 2 x φ) (c • lp.single 2 x' φ : lp (fun _ : Y => G) 2) = 0 := by
    rw [lp.inner_single_left, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Pi.single_eq_of_ne hxx, smul_zero, inner_zero_right]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, norm_smul, hc, one_mul,
    lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
  ring

/-! ### `U` isometric or unitary ⇒ the symbols -/

variable {Y : Type*} [Countable Y] [DecidableEq Y]

/-- **`U` isometric ⇒ orthonormal columns of `u_ξ` for almost every `ξ`.** If an isometry `U` of
`ℓ²(Y; L²(ℝ))` is the protocol `∫ A_t ⊗ T_t dν(t)` on elementary tensors, then for almost every
`ξ` and all `x, x'`: `Σ_y conj(u_ξ(y,x)) u_ξ(y,x') = δ_{xx'}`. -/
theorem mo_meas_lp_isometry_orthonormal_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0) := by
  -- column norms
  have hcol : ∀ x, ∀ᵐ ξ, HasSum (fun y => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1 := by
    intro x
    refine mo_meas_symbol_hasSum_ae ν (fun y t => A t y x) (fun y => hA y x) zero_le_one
      fun φ => ?_
    have h := mo_lp_hasSum_norm_sq (U (lp.single 2 x φ))
    rw [LinearIsometry.norm_map, lp.norm_single (by norm_num)] at h
    simpa only [hU, one_mul] using h
  -- polarisation families
  have hpol : ∀ x x', x ≠ x' → ∀ c : ℂ, ‖c‖ = 1 → ∀ᵐ ξ, HasSum (fun y =>
      ‖moMeasSymbol ν (fun t => A t y x) ξ + c * moMeasSymbol ν (fun t => A t y x') ξ‖ ^ 2) 2 := by
    intro x x' hxx c hc
    have h := mo_meas_symbol_hasSum_ae ν (fun y t => A t y x + c * A t y x')
      (fun y => (hA y x).add ((hA y x').const_mul c)) zero_le_two fun φ => by
        have h := mo_lp_hasSum_norm_sq (U (lp.single 2 x φ + c • lp.single 2 x' φ))
        rw [LinearIsometry.norm_map, mo_lp_single_add_norm_sq hxx φ c hc] at h
        convert h using 2 with y
        rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, hU, hU,
          mo_meas_apply_add_smul ν _ _ (hA y x) (hA y x')]
    filter_upwards [h] with ξ hξ
    simpa only [mo_meas_symbol_add_smul ν _ _ (hA _ x) (hA _ x')] using hξ
  have hpair : ∀ p : Y × Y, ∀ᵐ ξ, HasSum (fun y => star (moMeasSymbol ν (fun t => A t y p.1) ξ) *
      moMeasSymbol ν (fun t => A t y p.2) ξ) (if p.1 = p.2 then 1 else 0) := by
    rintro ⟨x, x'⟩
    by_cases hxx : x = x'
    · subst hxx
      filter_upwards [hcol x] with ξ hξ
      rw [mo_ite_self]
      exact mo_hasSum_star_of_norm_sq _ hξ
    · filter_upwards [hcol x, hcol x', hpol x x' hxx 1 (by simp),
        hpol x x' hxx Complex.I (by simp)] with ξ h1 h2 h3 h4
      simp only [hxx, ite_false]
      exact mo_hasSum_inner_of_polar _ _ h1 h2 h3 h4
  have hall := ae_all_iff.2 hpair
  filter_upwards [hall] with ξ hξ x x'
  exact hξ (x, x')

omit [Countable Y] in
/-- **Adjoint on elementary tensors.** For a unitary `U` that is the protocol,
`U†(e_y ⊗ φ)_x = ∫ conj(A_{−s}(y,x)) T_s φ d(ν∘neg)(s)` (round 18's adjoint protocol). -/
theorem mo_meas_lp_adjoint_single (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ)
    (y : Y) (φ : MoWeightL2) (x : Y) :
    U.symm (lp.single 2 y φ) x = moMeasApply (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) φ := by
  refine ext_inner_right ℂ fun ψ => ?_
  rw [← lp.inner_single_right x ψ (U.symm (lp.single 2 y φ)),
    ← U.inner_map_map (U.symm (lp.single 2 y φ)) (lp.single 2 x ψ),
    LinearIsometryEquiv.apply_symm_apply, lp.inner_single_left, hU,
    ← inner_conj_symm, mo_meas_adj_entry ν A hA ψ φ y x, inner_conj_symm]

omit [Countable Y] [DecidableEq Y] in
/-- The reflected adjoint protocol has symbol `conj(u_ξ(y,x))` at `(x, y)`. -/
theorem mo_meas_adj_symbol (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (ξ : ℝ) (x y : Y) :
    moMeasSymbol (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) ξ =
      star (moMeasSymbol ν (fun t => A t y x) ξ) := by
  simp only [moMeasAdjMat, Matrix.star_apply]
  exact mo_meas_refl_symbol ν (fun t => A t y x) ξ

/-- **`U` unitary ⇒ orthonormal columns and rows of `u_ξ` for almost every `ξ`.** -/
theorem mo_meas_lp_unitary_orthonormal_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, (∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0)) ∧
      (∀ y y', HasSum (fun x => moMeasSymbol ν (fun t => A t y x) ξ *
        star (moMeasSymbol ν (fun t => A t y' x) ξ)) (if y = y' then 1 else 0)) := by
  have : SFinite (moMeasRefl ν) := by unfold moMeasRefl; infer_instance
  have hc := mo_meas_lp_isometry_orthonormal_ae ν A hA U.toLinearIsometry hU
  have hr := mo_meas_lp_isometry_orthonormal_ae (moMeasRefl ν) (moMeasAdjMat A)
    (fun x y => mo_meas_adj_integrable ν A hA x y) U.symm.toLinearIsometry
    (fun y φ x => mo_meas_lp_adjoint_single ν A hA U hU y φ x)
  filter_upwards [hc, hr] with ξ hcξ hrξ
  refine ⟨hcξ, fun y y' => ?_⟩
  simpa only [mo_meas_adj_symbol, star_star] using hrξ y y'

/-- **`U` unitary ⇒ `|u_ξ|²` doubly stochastic for almost every `ξ`.** -/
theorem mo_meas_lp_unitary_symbol_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, (∀ x, HasSum (fun y => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1) ∧
      (∀ y, HasSum (fun x => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1) := by
  filter_upwards [mo_meas_lp_unitary_orthonormal_ae ν A hA U hU] with ξ ⟨hc, hr⟩
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have h := hc x x
    rw [mo_ite_self] at h
    exact mo_hasSum_norm_sq_of_star _ h
  · have h := hr y y
    rw [mo_ite_self] at h
    refine mo_hasSum_norm_sq_of_star _ ?_
    convert h using 1
    funext x
    ring

/-! ### Matrices with orthonormal columns and rows are unitaries of `ℓ²(Y)` -/

omit [Countable Y] in
/-- A matrix `m` on a countable set whose columns and rows are orthonormal is the matrix of a
unitary operator on `ℓ²(Y)`. -/
theorem mo_lp_unitary_of_orthonormal (m : Y → Y → ℂ)
    (hcol : ∀ x x', HasSum (fun y => star (m y x) * m y x') (if x = x' then 1 else 0))
    (hrow : ∀ y y', HasSum (fun x => m y x * star (m y' x)) (if y = y' then 1 else 0)) :
    ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = m y x := by
  have hsq : ∀ f : Y → ℂ, HasSum (fun y => star (f y) * f y) 1 →
      Summable fun y => ‖f y‖ ^ (2 : ℝ≥0∞).toReal := by
    intro f hf
    have h := (Complex.hasSum_re hf).summable
    refine h.congr fun y => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  set col : Y → lp (fun _ : Y => ℂ) 2 := fun x =>
    ⟨fun y => m y x, memℓp_gen (hsq _ (by have h := hcol x x; rwa [mo_ite_self] at h))⟩
    with hcol_def
  set row : Y → lp (fun _ : Y => ℂ) 2 := fun y =>
    ⟨fun x => star (m y x), memℓp_gen (hsq _ (by
      have h := hrow y y
      rw [mo_ite_self] at h
      simpa only [star_star] using h))⟩
    with hrow_def
  have hon : ∀ (f : Y → lp (fun _ : Y => ℂ) 2) (g : Y → Y → ℂ), (∀ x y, f x y = g y x) →
      (∀ x x', HasSum (fun y => star (g y x) * g y x') (if x = x' then 1 else 0)) →
      Orthonormal ℂ f := by
    intro f g hfg hg
    rw [orthonormal_iff_ite]
    intro x x'
    refine (lp.hasSum_inner (f x) (f x')).unique ?_
    simpa only [hfg, RCLike.inner_apply', starRingEnd_apply] using hg x x'
  have hC : Orthonormal ℂ col := hon col m (fun _ _ => rfl) hcol
  have hR : Orthonormal ℂ row := hon row (fun x y => star (m y x)) (fun _ _ => rfl)
    (fun y y' => by simpa only [star_star] using hrow y y')
  set T := hC.orthogonalFamily.linearIsometry
  set S := hR.orthogonalFamily.linearIsometry
  have hT : ∀ x (a : ℂ), T (lp.single 2 x a) = a • col x := fun x a => by
    simp only [T, OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply]
  have hS : ∀ y (b : ℂ), S (lp.single 2 y b) = b • row y := fun y b => by
    simp only [S, OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply]
  have hsurj : Function.Surjective T := mo_lp_surjective_of_adjoint T S fun x y a b => by
    rw [lp.inner_single_right, lp.inner_single_left, hT, hS, lp.coeFn_smul, lp.coeFn_smul,
      Pi.smul_apply, Pi.smul_apply, RCLike.inner_apply', RCLike.inner_apply']
    simp only [hcol_def, hrow_def, smul_eq_mul, starRingEnd_apply, star_mul']
    ring
  refine ⟨LinearIsometryEquiv.ofSurjective T hsurj, fun y x => ?_⟩
  rw [LinearIsometryEquiv.coe_ofSurjective, hT, one_smul]

omit [Countable Y] in
/-- The matrix of a unitary on `ℓ²(Y)` has orthonormal columns and rows. -/
theorem mo_lp_orthonormal_of_unitary (v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2) :
    (∀ x x', HasSum (fun y => star (v (lp.single 2 x 1) y) * v (lp.single 2 x' 1) y)
      (if x = x' then 1 else 0)) ∧
    (∀ y y', HasSum (fun x => v (lp.single 2 x 1) y * star (v (lp.single 2 x 1) y'))
      (if y = y' then 1 else 0)) := by
  have hcolumn : ∀ (w : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2) (x x' : Y),
      HasSum (fun y => star (w (lp.single 2 x 1) y) * w (lp.single 2 x' 1) y)
        (if x = x' then 1 else 0) := by
    intro w x x'
    have h := lp.hasSum_inner (𝕜 := ℂ) (w (lp.single 2 x 1)) (w (lp.single 2 x' 1))
    rw [LinearIsometryEquiv.inner_map_map, lp.inner_single_left, lp.single_apply,
      Pi.single_apply, RCLike.inner_apply'] at h
    simp only [RCLike.inner_apply', starRingEnd_apply, star_one, one_mul] at h
    by_cases hxx : x = x'
    · subst hxx; simpa using h
    · simpa [hxx, Ne.symm hxx] using h
  have hflip : ∀ x y, v (lp.single 2 x 1) y = star (v.symm (lp.single 2 y 1) x) := by
    intro x y
    have h := LinearIsometryEquiv.inner_map_eq_flip v (lp.single 2 x (1 : ℂ))
      (lp.single 2 y 1)
    rw [lp.inner_single_right, lp.inner_single_left, RCLike.inner_apply',
      RCLike.inner_apply'] at h
    simp only [starRingEnd_apply, star_one, one_mul, mul_one] at h
    rw [← h, star_star]
  refine ⟨hcolumn v, fun y y' => ?_⟩
  simpa only [hflip, star_star, mul_comm] using hcolumn v.symm y y'

/-- **`U` unitary ⇒ `u_ξ` unitary on `ℓ²(Y)` for almost every `ξ`.** -/
theorem mo_meas_lp_unitary_symbol_unitary_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) ξ := by
  filter_upwards [mo_meas_lp_unitary_orthonormal_ae ν A hA U hU] with ξ ⟨hc, hr⟩
  exact mo_lp_unitary_of_orthonormal (fun y x => moMeasSymbol ν (fun t => A t y x) ξ) hc hr

/-! ### The converse: unitary symbols ⇒ a unitary protocol on `ℓ²(Y; L²(ℝ))` -/

/-- Fourier-side cross terms: with orthonormal columns of `u_ξ` for almost every `ξ`,
`Σ_y ⟨(U(e_x ⊗ ψ))_y, (U(e_{x'} ⊗ φ))_y⟩ = δ_{xx'} ⟨ψ, φ⟩`. -/
theorem mo_meas_cross_hasSum (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hON : ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0))
    (x x' : Y) (ψ φ : MoWeightL2) :
    HasSum (fun y => inner ℂ (moMeasApply ν (fun t => A t y x) ψ)
      (moMeasApply ν (fun t => A t y x') φ)) ((if x = x' then 1 else 0) * inner ℂ ψ φ) := by
  set u : Y → Y → ℝ → ℂ := fun y x ξ => moMeasSymbol ν (fun t => A t y x) ξ with hu_def
  have hcont : ∀ y x, Continuous (u y x) := fun y x => mo_meas_symbol_continuous ν _ (hA y x)
  have hnorm : ∀ᵐ ξ, ∀ x, HasSum (fun y => ‖u y x ξ‖ ^ 2) 1 := by
    filter_upwards [hON] with ξ hξ x
    have h := hξ x x
    rw [mo_ite_self] at h
    exact mo_hasSum_norm_sq_of_star _ h
  have hterm : ∀ y, inner ℂ (moMeasApply ν (fun t => A t y x) ψ)
      (moMeasApply ν (fun t => A t y x') φ) =
      ∫ ξ, moL2Cross ψ φ ξ * (star (u y x ξ) * u y x' ξ) := fun y =>
    mo_meas_inner_two ν ψ φ _ _ (hA y x') (hA y x)
  simp_rw [hterm]
  rw [← mo_l2_cross_integral, ← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun y ξ => ‖moL2Cross ψ φ ξ‖ * ((‖u y x ξ‖ ^ 2 + ‖u y x' ξ‖ ^ 2) / 2))
    (fun y => (mo_l2_cross_integrable ψ φ).aestronglyMeasurable.mul
      (((hcont y x).star.mul (hcont y x')).aestronglyMeasurable))
    (fun y => Eventually.of_forall fun ξ => ?_) ?_ ?_ ?_
  · rw [norm_mul, norm_mul, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖u y x ξ‖ - ‖u y x' ξ‖)]
  · filter_upwards [hnorm] with ξ hξ
    exact (((hξ x).add (hξ x')).div_const 2).summable.mul_left _
  · refine (mo_l2_cross_integrable ψ φ).norm.congr ?_
    filter_upwards [hnorm] with ξ hξ
    rw [(((hξ x).add (hξ x')).div_const 2).mul_left _ |>.tsum_eq]
    ring
  · filter_upwards [hON] with ξ hξ
    have := (hξ x x').mul_left (moL2Cross ψ φ ξ)
    convert this using 1
    ring

/-- **Isometry from orthonormal symbol columns.** If the columns of `u_ξ` are orthonormal for
almost every `ξ`, there is an isometry of `ℓ²(Y; L²(ℝ))` that is the protocol. -/
theorem mo_meas_lp_isometry_of_orthonormal_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hON : ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0)) :
    ∃ U : lp (fun _ : Y => MoWeightL2) 2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ := by
  have hX := mo_meas_cross_hasSum ν A hA hON
  have hsq : ∀ x ψ, HasSum (fun y => ‖moMeasApply ν (fun t => A t y x) ψ‖ ^ 2) (‖ψ‖ ^ 2) := by
    intro x ψ
    have h := hX x x ψ ψ
    rw [mo_ite_self, one_mul] at h
    simpa only [inner_self_eq_norm_sq] using RCLike.hasSum_re _ h
  have hmem : ∀ x ψ, Memℓp (fun y => moMeasApply ν (fun t => A t y x) ψ) 2 := fun x ψ =>
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hsq x ψ).summable)
  let V : Y → (MoWeightL2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2) := fun x =>
    { toFun := fun ψ => ⟨_, hmem x ψ⟩
      map_add' := fun ψ φ => by
        apply lp.ext
        funext y
        exact mo_meas_apply_add_state ν _ (hA y x) ψ φ
      map_smul' := fun c ψ => by
        apply lp.ext
        funext y
        exact mo_meas_apply_smul_state ν _ c ψ
      norm_map' := fun ψ => by
        have h1 := mo_lp_hasSum_norm_sq (⟨_, hmem x ψ⟩ : lp (fun _ : Y => MoWeightL2) 2)
        have h2 := h1.unique (hsq x ψ)
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2 }
  have hV : ∀ x ψ y, V x ψ y = moMeasApply ν (fun t => A t y x) ψ := fun _ _ _ => rfl
  have hOF : OrthogonalFamily ℂ (fun _ : Y => MoWeightL2) V := by
    intro x x' hxx ψ φ
    refine (lp.hasSum_inner (V x ψ) (V x' φ)).unique ?_
    simpa only [hV, hxx, ite_false, zero_mul] using hX x x' ψ φ
  refine ⟨hOF.linearIsometry, fun x ψ y => ?_⟩
  rw [OrthogonalFamily.linearIsometry_apply_single, hV]

/-- **Converse: unitary symbols ⇒ unitary protocol.** If for almost every `ξ` the symbol `u_ξ` is
the matrix of a unitary on `ℓ²(Y)`, then there is a unitary of `ℓ²(Y; L²(ℝ))` that is the
protocol `∫ A_t ⊗ T_t dν(t)`. -/
theorem mo_meas_lp_unitary_of_symbol_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hv : ∀ᵐ ξ, ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) ξ) :
    ∃ U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ := by
  have : SFinite (moMeasRefl ν) := by unfold moMeasRefl; infer_instance
  have hON : ∀ᵐ ξ, (∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0)) ∧
      (∀ y y', HasSum (fun x => moMeasSymbol ν (fun t => A t y x) ξ *
        star (moMeasSymbol ν (fun t => A t y' x) ξ)) (if y = y' then 1 else 0)) := by
    filter_upwards [hv] with ξ ⟨v, hvξ⟩
    have h := mo_lp_orthonormal_of_unitary v
    simp only [hvξ] at h
    exact h
  obtain ⟨T, hT⟩ := mo_meas_lp_isometry_of_orthonormal_ae ν A hA (hON.mono fun _ h => h.1)
  obtain ⟨S, hS⟩ := mo_meas_lp_isometry_of_orthonormal_ae (moMeasRefl ν) (moMeasAdjMat A)
    (fun x y => mo_meas_adj_integrable ν A hA x y) (hON.mono fun ξ h y y' => by
      simpa only [mo_meas_adj_symbol, star_star] using h.2 y y')
  have hsurj : Function.Surjective T := mo_lp_surjective_of_adjoint T S fun x y a b => by
    rw [lp.inner_single_right, lp.inner_single_left, hT, hS]
    exact mo_meas_adj_entry ν A hA a b y x
  exact ⟨LinearIsometryEquiv.ofSurjective T hsurj, fun x ψ y => hT x ψ y⟩

/-- **The `ℓ²` version of `mo_meas_unitary_iff`** (countable index set): the protocol `∫ A_t ⊗ T_t dν(t)` is
realised by a unitary of `ℓ²(Y; L²(ℝ))` exactly when `u_ξ` is the matrix of a unitary on `ℓ²(Y)`
for almost every `ξ`. -/
theorem mo_meas_lp_unitary_iff (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∃ U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ↔
    ∀ᵐ ξ, ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) ξ :=
  ⟨fun ⟨U, hU⟩ => mo_meas_lp_unitary_symbol_unitary_ae ν A hA U hU,
    mo_meas_lp_unitary_of_symbol_ae ν A hA⟩

/-- **Isometric version**: the protocol is realised by an isometry of `ℓ²(Y; L²(ℝ))` exactly when
the columns of `u_ξ` are orthonormal for almost every `ξ`. -/
theorem mo_meas_lp_isometry_iff (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∃ U : lp (fun _ : Y => MoWeightL2) 2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ↔
    ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0) :=
  ⟨fun ⟨U, hU⟩ => mo_meas_lp_isometry_orthonormal_ae ν A hA U hU,
    mo_meas_lp_isometry_of_orthonormal_ae ν A hA⟩

end CountableUnitary

/-! ### Round 21's floor and time law with unitarity stated on `U` -/

section CountableUnitaryTimeLaw

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- The weight-averaged transition is doubly stochastic when `|u_ξ|²` is for almost every `ξ`. -/
theorem mo_meas_transition_doubly_stochastic_ae {Y K : Type*} [Countable Y] [Countable K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hsym : ∀ᵐ ξ, (∀ x, HasSum (fun y => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1) ∧
      (∀ y, HasSum (fun x => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1))
    (p : K → ℝ) (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1)
    (hψ : ∀ j, ‖ψ j‖ = 1) :
    (∀ y x, 0 ≤ moMeasTransitionI ν A p ψ y x) ∧
      (∀ y, HasSum (fun x => moMeasTransitionI ν A p ψ y x) 1) ∧
      (∀ x, HasSum (fun y => moMeasTransitionI ν A p ψ y x) 1) := by
  have hψ1 : ∀ j, ‖ψ j‖ ≤ 1 := fun j => (hψ j).le
  have hps : Summable p := hp1.summable
  have hf : Integrable (moL2MixDensity p ψ) := mo_l2_mix_density_integrable p ψ hp hps hψ1
  have hf0 : ∀ ξ, 0 ≤ moL2MixDensity p ψ ξ := mo_l2_mix_density_nonneg p ψ hp
  have hf1 : ∫ ξ, moL2MixDensity p ψ ξ = 1 := by
    rw [mo_l2_mix_density_integral p ψ hp hps hψ1]
    simp only [hψ, one_pow, mul_one]
    exact hp1.tsum_eq
  have hP : ∀ y x, moMeasTransitionI ν A p ψ y x =
      ∫ ξ, moL2MixDensity p ψ ξ * ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2 :=
    fun y x => (mo_meas_transition_hasSum ν A hA p ψ hp hps hψ1 y x).tsum_eq
  have hcont : ∀ y x, Continuous fun ξ => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2 :=
    fun y x => (mo_meas_symbol_continuous ν _ (hA y x)).norm.pow 2
  refine ⟨fun y x => ?_, fun y => ?_, fun x => ?_⟩
  · unfold moMeasTransitionI
    exact tsum_nonneg fun j => mul_nonneg (hp j) (sq_nonneg _)
  · have h := mo_hasSum_integral_of_ae_hasSum (moL2MixDensity p ψ)
      (fun x ξ => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1 hf hf0
      (fun _ _ => sq_nonneg _) zero_le_one (fun x => hcont y x) (hsym.mono fun ξ h => h.2 y)
    rw [hf1, one_mul] at h
    simpa only [hP] using h
  · have h := mo_hasSum_integral_of_ae_hasSum (moL2MixDensity p ψ)
      (fun y ξ => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1 hf hf0
      (fun _ _ => sq_nonneg _) zero_le_one (fun y => hcont y x) (hsym.mono fun ξ h => h.1 x)
    rw [hf1, one_mul] at h
    simpa only [hP] using h

/-- **Counting floor with unitarity on `U` itself**: countable bath (finite `Z_B`), real-line weight
in an infinite-rank state, `U` a unitary of `ℓ²(σ × ι; L²(ℝ))` that is the protocol
`∫ A_t ⊗ T_t dν(t)`, work cap in support form, diagonal system state `lam ≥ lamMin`. -/
theorem mo_meas_lp_countable_excited_population_floor [Nonempty ι] [DecidableEq ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) {β J w X lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hlam : ∀ s, lamMin ≤ lam s) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloorI β E G lamMin J w X ≤
      moFinalExcitedI β lam E G (moMeasTransitionI ν A p ψ) := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic_ae ν A hA
    (mo_meas_lp_unitary_symbol_ae ν A hA U hU) p ψ hp hp1 hψ
  exact mo_countable_excited_population_floor ε E lam G _ hSum hβ hlamMin hlam hn hrow hcol
    hGround hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν A p ψ y x (hCap y x (not_le.1 hlt))))

/-- Final-temperature bound `T' ≥ Δ / log(d/(g L))` with unitarity on `U` itself. -/
theorem mo_meas_lp_countable_final_temperature_lower_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) {β Δ J w X lamMin T' : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν A p ψ) = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloorI β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic_ae ν A hA
    (mo_meas_lp_unitary_symbol_ae ν A hA U hU) p ψ hp hp1 hψ
  exact mo_countable_final_temperature_lower_bound ε E lam G _ hSum hβ hΔ hT' hlamMin hlam hn
    hrow hcol hGne hGround hGap hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν A p ψ y x (hCap y x (not_le.1 hlt)))) hFinal hL

/-- Eventual time law (general `ν`) with unitarity on `U` itself:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`, `p = 1/(1-ν)`, for `t ≥ t₀`. -/
theorem mo_meas_lp_countable_power_entropy_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ)
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν' (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν' A p ψ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic_ae ν' A hA
    (mo_meas_lp_unitary_symbol_ae ν' A hA U hU) p ψ hp hp1 hψ
  exact mo_countable_power_entropy_eventual_time_bound ε E lam G _ D hSum hβ hΔ hT' hlamMin hlam
    hn hrow hcol hGne hGround hGap hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν' A p ψ y x (hCap y x (not_le.1 hlt))))
    hFinal hα hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V
    hu₀ hGrow ht₀

/-- **Masanes–Oppenheim time law (arXiv v4 eq. (14) form) with unitarity on `U` itself**: radiation
bath `ν = D/(D+1)` with countably many levels and finite `Z_B`, weight `L²(ℝ)` in an infinite-rank
state, `U` a unitary of `ℓ²(σ × ι) ⊗ L²(ℝ)` that is the protocol `∫ A_t ⊗ T_t dν'(t)`, work cap `w`:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_meas_lp_countable_radiation_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν' (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν' A p ψ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic_ae ν' A hA
    (mo_meas_lp_unitary_symbol_ae ν' A hA U hU) p ψ hp hp1 hψ
  exact mo_countable_radiation_eventual_time_bound ε E lam G _ D hD hνD hSum hβ hΔ hT' hlamMin
    hlam hn hrow hcol hGne hGround hGap hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν' A p ψ y x (hCap y x (not_le.1 hlt))))
    hFinal hα hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀
    hGrow ht₀

end CountableUnitaryTimeLaw

/-! ### Coherent initial system states with the countable bath (item (c), round-8 analogue) -/

section CountableCoherent

open scoped MatrixOrder ComplexOrder

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- Population of `y` after `U` and the partial trace over the weight, for the input
`M ⊗ |b⟩⟨b| ⊗ |ψ⟩⟨ψ|` with a (possibly non-diagonal) system matrix `M`:
`Tr_W ⟨y| U (M ⊗ |b⟩⟨b| ⊗ |ψ⟩⟨ψ|) U† |y⟩ = Σ_{s,s'} M_{ss'} ⟨(U(e_{s'b} ⊗ ψ))_y, (U(e_{sb} ⊗ ψ))_y⟩`
with `(U(e_x ⊗ ψ))_y = ∫ A_t(y,x) T_t ψ dν(t)` (real part; it is real for Hermitian `M`). -/
noncomputable def moMeasCohPop (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (M : Matrix σ σ ℂ) (ψ : MoWeightL2) (b : ι) (y : σ × ι) : ℝ :=
  (∑ s, ∑ s', M s s' * inner ℂ (moMeasApply ν (fun t => A t y (s', b)) ψ)
    (moMeasApply ν (fun t => A t y (s, b)) ψ)).re

/-- Final system population outside `G` for the coherent input `ρ_S ⊗ γ_B ⊗ ρ_W`,
`γ_B = Σ_b e^{-βE_b}/Z_B |b⟩⟨b|`, `ρ_W = Σ_j p_j |ψ_j⟩⟨ψ_j|`: the partial trace over the bath
`ℓ²(ι)` and the weight `L²(ℝ)` of `U (ρ_S ⊗ γ_B ⊗ ρ_W) U†`, summed over excited `y`. -/
noncomputable def moMeasFinalExcitedCohI {K : Type*} (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (M : Matrix σ σ ℂ) : ℝ :=
  ∑' y : σ × ι, if y.1 ∉ G then ∑' b, Real.exp (-β * E b) / moBathPartitionI β E *
    ∑' j, p j * moMeasCohPop ν A M (ψ j) b y else 0

omit [DecidableEq σ] in
/-- Gram positivity: `Re Σ_{s,s'} R_{ss'} ⟨w_{s'}, w_s⟩ ≥ 0` for positive semidefinite `R` and
vectors `w_s` of any complex inner product space. -/
theorem mo_coh_gram_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : Matrix σ σ ℂ} (hR : R.PosSemidef) (w : σ → H) :
    0 ≤ (∑ s, ∑ s', R s s' * inner ℂ (w s') (w s)).re := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hR
  have key : (∑ s, ∑ s', (∑ i, Matrix.vecMulVec (v i) (star (v i))) s s' *
      inner ℂ (w s') (w s)) = ∑ i, inner ℂ (∑ s, v i s • w s) (∑ s, v i s • w s) := by
    calc _ = ∑ s, ∑ s', ∑ i, v i s * star (v i s') * inner ℂ (w s') (w s) := by
          simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      _ = ∑ s, ∑ i, ∑ s', v i s * star (v i s') * inner ℂ (w s') (w s) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ s', v i s * star (v i s') * inner ℂ (w s') (w s) := Finset.sum_comm
      _ = ∑ i, ∑ s', ∑ s, v i s * star (v i s') * inner ℂ (w s') (w s) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, inner ℂ (∑ s, v i s • w s) (∑ s, v i s • w s) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by ring
  rw [key, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [← RCLike.re_to_complex]
    exact inner_self_nonneg

omit [DecidableEq σ] in
/-- `Re Σ_{s,s'} M_{ss'} ⟨w_{s'}, w_s⟩ ≤ (Σ_{s,s'} |M_{ss'}|) Σ_s ‖w_s‖²`. -/
theorem mo_coh_gram_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Matrix σ σ ℂ) (w : σ → H) :
    (∑ s, ∑ s', M s s' * inner ℂ (w s') (w s)).re ≤
      (∑ s, ∑ s', ‖M s s'‖) * ∑ s, ‖w s‖ ^ 2 := by
  have hQ : ∀ s, ‖w s‖ ^ 2 ≤ ∑ r, ‖w r‖ ^ 2 := fun s =>
    Finset.single_le_sum (f := fun r => ‖w r‖ ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ s)
  calc _ ≤ ‖∑ s, ∑ s', M s s' * inner ℂ (w s') (w s)‖ := Complex.re_le_norm _
    _ ≤ ∑ s, ∑ s', ‖M s s'‖ * (‖w s'‖ * ‖w s‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => ?_))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ ∑ s, ∑ s', ‖M s s'‖ * ∑ r, ‖w r‖ ^ 2 := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
          mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [hQ s, hQ s', sq_nonneg (‖w s'‖ - ‖w s‖), norm_nonneg (w s),
          norm_nonneg (w s')]
    _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm

omit [DecidableEq σ] in
/-- The coherent population is linear in the system matrix. -/
theorem mo_coh_pop_sub (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (M N : Matrix σ σ ℂ) (ψ : MoWeightL2) (b : ι) (y : σ × ι) :
    moMeasCohPop ν A M ψ b y - moMeasCohPop ν A N ψ b y = moMeasCohPop ν A (M - N) ψ b y := by
  unfold moMeasCohPop
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Matrix.sub_apply, sub_mul]

/-- **Consistency for a diagonal system matrix**: `M = diag(lam)` gives the incoherent populations
`Σ_s lam_s ‖(U(e_{sb} ⊗ ψ))_y‖²` of round 21. -/
theorem mo_coh_pop_diagonal (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (lam : σ → ℝ) (ψ : MoWeightL2) (b : ι) (y : σ × ι) :
    moMeasCohPop ν A (Matrix.diagonal fun s => (lam s : ℂ)) ψ b y =
      ∑ s, lam s * ‖moMeasApply ν (fun t => A t y (s, b)) ψ‖ ^ 2 := by
  unfold moMeasCohPop
  have h : ∀ s, ∑ s', Matrix.diagonal (fun s => (lam s : ℂ)) s s' *
      inner ℂ (moMeasApply ν (fun t => A t y (s', b)) ψ)
        (moMeasApply ν (fun t => A t y (s, b)) ψ) =
      ((lam s * ‖moMeasApply ν (fun t => A t y (s, b)) ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    rw [Finset.sum_eq_single s (fun s' _ hs' => by
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hs'), zero_mul]) (by simp),
      Matrix.diagonal_apply_eq, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp_rw [h]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Fibre decomposition of a sum over `σ × ι` with `σ` finite. -/
theorem mo_hasSum_slices (F : σ × ι → ℝ) (hF : ∀ s, Summable fun b => F (s, b)) :
    HasSum F (∑ s, ∑' b, F (s, b)) := by
  have h : ∀ s, HasSum (fun x : σ × ι => if x.1 = s then F (s, x.2) else 0)
      (∑' b, F (s, b)) := by
    intro s
    have hinj : Function.Injective (fun b : ι => (s, b)) := fun b b' hbb => (Prod.mk.inj hbb).2
    refine (hinj.hasSum_iff fun x hx => ?_).1 ?_
    · have hxs : x.1 ≠ s := fun h1 => hx ⟨x.2, by ext <;> simp [h1]⟩
      simp [hxs]
    · simpa [Function.comp_def] using (hF s).hasSum
  have := hasSum_sum fun s (_ : s ∈ Finset.univ) => h s
  convert this using 1
  funext x
  simp [Finset.sum_ite_eq]

/-- A probability-type distribution pushed through a column-stochastic kernel is summable. -/
theorem mo_summable_final_dist {Y : Type*} (q : Y → ℝ) (P : Y → Y → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hqS : Summable q) (hn : ∀ y x, 0 ≤ P y x) (hP1 : ∀ y x, P y x ≤ 1)
    (hcol : ∀ x, HasSum (fun y => P y x) 1) : Summable fun y => ∑' x, q x * P y x := by
  have hinner : ∀ y, Summable fun x => q x * P y x := fun y =>
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hq x) (hn y x))
      (fun x => by simpa using mul_le_mul_of_nonneg_left (hP1 y x) (hq x)) hqS
  refine summable_of_sum_le (c := ∑' x, q x)
    (fun y => tsum_nonneg fun x => mul_nonneg (hq x) (hn y x)) fun u => ?_
  rw [← Summable.tsum_finsetSum (fun y _ => hinner y)]
  refine Summable.tsum_le_tsum (fun x => ?_) (summable_sum fun y _ => hinner y) hqS
  rw [← Finset.mul_sum]
  calc q x * ∑ y ∈ u, P y x ≤ q x * 1 :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum u (fun y _ => hn y x) (hcol x)) (hq x)
    _ = q x := mul_one _

/-- The bath sum of the diagonal populations is round 20's final distribution:
`Σ_b g_b Σ_s lam_s P_{y,(s,b)} = Σ_x moInitialI(lam) x · P_{yx}`. -/
theorem mo_coh_bath_sum_eq (β : ℝ) (E : ι → ℝ) (P : σ × ι → σ × ι → ℝ) (lam : σ → ℝ)
    (y : σ × ι) (hSum : Summable fun b => Real.exp (-β * E b)) (hn : ∀ y x, 0 ≤ P y x)
    (hP1 : ∀ y x, P y x ≤ 1) :
    ∑' b, Real.exp (-β * E b) / moBathPartitionI β E * ∑ s, lam s * P y (s, b) =
      ∑' x, moInitialI β lam E x * P y x := by
  have hg : Summable fun b => Real.exp (-β * E b) / moBathPartitionI β E := hSum.div_const _
  have hslice : ∀ s, Summable fun b =>
      lam s * (Real.exp (-β * E b) / moBathPartitionI β E) * P y (s, b) := by
    intro s
    refine Summable.of_norm_bounded ((hg.norm).mul_left ‖lam s‖) fun b => ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖P y (s, b)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]; exact hP1 _ _
    calc ‖lam s‖ * ‖Real.exp (-β * E b) / moBathPartitionI β E‖ * ‖P y (s, b)‖
        ≤ ‖lam s‖ * ‖Real.exp (-β * E b) / moBathPartitionI β E‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  have hH := mo_hasSum_slices (fun x : σ × ι =>
    lam x.1 * (Real.exp (-β * E x.2) / moBathPartitionI β E) * P y x) hslice
  rw [show (fun x => moInitialI β lam E x * P y x) = fun x : σ × ι =>
    lam x.1 * (Real.exp (-β * E x.2) / moBathPartitionI β E) * P y x from rfl, hH.tsum_eq,
    ← Summable.tsum_finsetSum fun s _ => hslice s]
  refine tsum_congr fun b => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Consistency with round 21**: for a diagonal system matrix `diag(lam)` the coherent final
population is round 20/21's `moFinalExcitedI` with the weight-averaged transition `P`. -/
theorem mo_meas_coh_final_diagonal {K : Type*} (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (P : σ × ι → σ × ι → ℝ) (lam : σ → ℝ) (hSum : Summable fun b => Real.exp (-β * E b))
    (hT : ∀ y x, HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2) (P y x))
    (hn : ∀ y x, 0 ≤ P y x) (hP1 : ∀ y x, P y x ≤ 1) :
    moMeasFinalExcitedCohI β E G ν A p ψ (Matrix.diagonal fun s => (lam s : ℂ)) =
      moFinalExcitedI β lam E G P := by
  unfold moMeasFinalExcitedCohI moFinalExcitedI
  refine tsum_congr fun y => ?_
  split_ifs
  · rfl
  · rw [← mo_coh_bath_sum_eq β E P lam y hSum hn hP1]
    refine tsum_congr fun b => ?_
    congr 1
    simp_rw [mo_coh_pop_diagonal]
    have h := hasSum_sum fun s (_ : s ∈ Finset.univ) => (hT y (s, b)).mul_left (lam s)
    refine (HasSum.tsum_eq ?_)
    convert h using 1
    funext j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- **Coherent states: the output dominates `λ_min` times the incoherent output.** If
`λ_min • 1 ≤ ρ_S` (Loewner) and the weight-averaged transition `P` is doubly stochastic with the
momentum-average form of `mo_meas_transition_hasSum`, then round 20's final excited population for the populations
`λ_min` is at most the coherent final excited population `Tr(P_exc U (ρ_S ⊗ γ_B ⊗ ρ_W) U†)`. -/
theorem mo_meas_coh_final_ge [Nonempty ι] {K : Type*} (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (ρS : Matrix σ σ ℂ) (P : σ × ι → σ × ι → ℝ) {lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS) (hp : ∀ j, 0 ≤ p j)
    (hT : ∀ y x, HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2) (P y x))
    (hn : ∀ y x, 0 ≤ P y x) (hP1 : ∀ y x, P y x ≤ 1) (hcol : ∀ x, HasSum (fun y => P y x) 1) :
    moFinalExcitedI β (fun _ => lamMin) E G P ≤ moMeasFinalExcitedCohI β E G ν A p ψ ρS := by
  have hZ : 0 < moBathPartitionI β E := moBathPartitionI_pos hSum
  have hg0 : ∀ b, 0 ≤ Real.exp (-β * E b) / moBathPartitionI β E := fun b =>
    div_nonneg (Real.exp_pos _).le hZ.le
  have hgS : Summable fun b => Real.exp (-β * E b) / moBathPartitionI β E := hSum.div_const _
  have hR : (ρS - (lamMin : ℂ) • (1 : Matrix σ σ ℂ)).PosSemidef := Matrix.le_iff.1 hLoewner
  have hKR0 : 0 ≤ ∑ s, ∑ s', ‖ρS s s'‖ :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => norm_nonneg _
  set KR : ℝ := ∑ s, ∑ s', ‖ρS s s'‖ with hKR
  -- pointwise bounds on the coherent populations
  have hlow : ∀ j b y, lamMin * ∑ s, ‖moMeasApply ν (fun t => A t y (s, b)) (ψ j)‖ ^ 2 ≤
      moMeasCohPop ν A ρS (ψ j) b y := by
    intro j b y
    have h1 := mo_coh_gram_nonneg hR (fun s => moMeasApply ν (fun t => A t y (s, b)) (ψ j))
    have h2 := mo_coh_pop_sub ν A ρS ((lamMin : ℂ) • (1 : Matrix σ σ ℂ)) (ψ j) b y
    have h3 := mo_coh_pop_diagonal ν A (fun _ => lamMin) (ψ j) b y
    rw [← Matrix.smul_one_eq_diagonal] at h3
    have h4 : 0 ≤ moMeasCohPop ν A (ρS - (lamMin : ℂ) • (1 : Matrix σ σ ℂ)) (ψ j) b y := h1
    rw [Finset.mul_sum]
    linarith
  have hup : ∀ j b y, moMeasCohPop ν A ρS (ψ j) b y ≤
      KR * ∑ s, ‖moMeasApply ν (fun t => A t y (s, b)) (ψ j)‖ ^ 2 := fun j b y =>
    mo_coh_gram_le ρS (fun s => moMeasApply ν (fun t => A t y (s, b)) (ψ j))
  have hpop0 : ∀ j b y, 0 ≤ moMeasCohPop ν A ρS (ψ j) b y := fun j b y =>
    (mul_nonneg hlamMin (Finset.sum_nonneg fun s _ => sq_nonneg _)).trans (hlow j b y)
  -- the weight sum
  have hS1 : ∀ b y, HasSum
      (fun j => p j * ∑ s, ‖moMeasApply ν (fun t => A t y (s, b)) (ψ j)‖ ^ 2)
      (∑ s, P y (s, b)) := fun b y => by
    simpa only [Finset.mul_sum] using hasSum_sum fun s (_ : s ∈ Finset.univ) => hT y (s, b)
  have hjS : ∀ b y, Summable fun j => p j * moMeasCohPop ν A ρS (ψ j) b y := fun b y =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hp j) (hpop0 j b y))
      (fun j => (mul_le_mul_of_nonneg_left (hup j b y) (hp j)).trans_eq (by ring))
      ((hS1 b y).summable.mul_left KR)
  have hGlow : ∀ b y, ∑ s, lamMin * P y (s, b) ≤
      ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y := fun b y => by
    rw [← Finset.mul_sum]
    refine hasSum_le (fun j => ?_) ((hS1 b y).mul_left lamMin) (hjS b y).hasSum
    calc lamMin * (p j * ∑ s, ‖moMeasApply ν (fun t => A t y (s, b)) (ψ j)‖ ^ 2)
        = p j * (lamMin * ∑ s, ‖moMeasApply ν (fun t => A t y (s, b)) (ψ j)‖ ^ 2) := by ring
      _ ≤ p j * moMeasCohPop ν A ρS (ψ j) b y := mul_le_mul_of_nonneg_left (hlow j b y) (hp j)
  have hGup : ∀ b y, ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y ≤ ∑ s, KR * P y (s, b) :=
    fun b y => by
      rw [← Finset.mul_sum]
      exact hasSum_le (fun j => (mul_le_mul_of_nonneg_left (hup j b y) (hp j)).trans_eq
        (by ring)) (hjS b y).hasSum ((hS1 b y).mul_left KR)
  have hG0 : ∀ b y, 0 ≤ ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y := fun b y =>
    tsum_nonneg fun j => mul_nonneg (hp j) (hpop0 j b y)
  have hPs : ∀ (c : ℝ), 0 ≤ c → ∀ b y, ∑ s, c * P y (s, b) ≤ c * Fintype.card σ := by
    intro c hc b y
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc ∑ s, P y (s, b) ≤ ∑ _s : σ, (1 : ℝ) := Finset.sum_le_sum fun s _ => hP1 _ _
      _ = Fintype.card σ := by simp
  have hcS : ∀ (c : ℝ), 0 ≤ c → ∀ y, Summable fun b =>
      Real.exp (-β * E b) / moBathPartitionI β E * ∑ s, c * P y (s, b) := fun c hc y =>
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (hg0 b) (Finset.sum_nonneg fun s _ => mul_nonneg hc (hn _ _)))
      (fun b => mul_le_mul_of_nonneg_left (hPs c hc b y) (hg0 b))
      (hgS.mul_right (c * Fintype.card σ))
  -- the bath sum
  have hbS : ∀ y, Summable fun b => Real.exp (-β * E b) / moBathPartitionI β E *
      ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y := fun y =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg (hg0 b) (hG0 b y))
      (fun b => mul_le_mul_of_nonneg_left (hGup b y) (hg0 b)) (hcS KR hKR0 y)
  have hFlow : ∀ y, ∑' x, moInitialI β (fun _ => lamMin) E x * P y x ≤
      ∑' b, Real.exp (-β * E b) / moBathPartitionI β E *
        ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y := fun y => by
    rw [← mo_coh_bath_sum_eq β E P (fun _ => lamMin) y hSum hn hP1]
    exact Summable.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left (hGlow b y) (hg0 b))
      (hcS lamMin hlamMin y) (hbS y)
  have hFup : ∀ y, ∑' b, Real.exp (-β * E b) / moBathPartitionI β E *
      ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y ≤
        ∑' x, moInitialI β (fun _ => KR) E x * P y x := fun y => by
    rw [← mo_coh_bath_sum_eq β E P (fun _ => KR) y hSum hn hP1]
    exact Summable.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left (hGup b y) (hg0 b))
      (hbS y) (hcS KR hKR0 y)
  have hF0 : ∀ y, 0 ≤ ∑' b, Real.exp (-β * E b) / moBathPartitionI β E *
      ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y := fun y =>
    tsum_nonneg fun b => mul_nonneg (hg0 b) (hG0 b y)
  -- the sum over final levels
  have hq : ∀ (c : ℝ), 0 ≤ c → Summable fun y : σ × ι =>
      if y.1 ∉ G then ∑' x, moInitialI β (fun _ => c) E x * P y x else 0 := by
    intro c hc
    have hfin := mo_summable_final_dist (moInitialI β (fun _ => c) E) P
      (fun x => mul_nonneg hc (hg0 x.2))
      ((Summable.of_finite (f := fun _ : σ => c)).mul_of_nonneg hgS (fun _ => hc) hg0)
      hn hP1 hcol
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) hfin
    · split_ifs
      · exact le_rfl
      · exact tsum_nonneg fun x => mul_nonneg (mul_nonneg hc (hg0 x.2)) (hn y x)
    · split_ifs
      · exact tsum_nonneg fun x => mul_nonneg (mul_nonneg hc (hg0 x.2)) (hn y x)
      · exact le_rfl
  have hcohS : Summable fun y : σ × ι => if y.1 ∉ G then ∑' b, Real.exp (-β * E b) /
      moBathPartitionI β E * ∑' j, p j * moMeasCohPop ν A ρS (ψ j) b y else 0 := by
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) (hq KR hKR0)
    · split_ifs
      · exact le_rfl
      · exact hF0 y
    · split_ifs
      · exact le_rfl
      · exact hFup y
  unfold moFinalExcitedI moMeasFinalExcitedCohI
  refine Summable.tsum_le_tsum (fun y => ?_) (hq lamMin hlamMin) hcohS
  split_ifs
  · exact le_rfl
  · exact hFlow y

/-- **Counting floor for a coherent initial system state** (countable bath, real-line weight,
unitarity on `U`): with `λ_min • 1 ≤ ρ_S` in the Loewner order, the final excited population of
`U (ρ_S ⊗ γ_B ⊗ ρ_W) U†` is at least `λ_min e^{-βX}/Z_B (d I(X) − g I(X + J + w))`. -/
theorem mo_meas_lp_coherent_excited_population_floor [Nonempty ι] [DecidableEq ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) (ρS : Matrix σ σ ℂ) {β J w X lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloorI β E G lamMin J w X ≤ moMeasFinalExcitedCohI β E G ν A p ψ ρS := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic_ae ν A hA
    (mo_meas_lp_unitary_symbol_ae ν A hA U hU) p ψ hp hp1 hψ
  have hP1 : ∀ y x, moMeasTransitionI ν A p ψ y x ≤ 1 := fun y x =>
    le_hasSum (hrow y) x (fun x' _ => hn y x')
  have hT : ∀ y x, HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2)
      (moMeasTransitionI ν A p ψ y x) := fun y x =>
    (mo_meas_transition_hasSum ν A hA p ψ hp hp1.summable (fun j => (hψ j).le) y x).summable.hasSum
  refine (mo_countable_excited_population_floor ε E (fun _ => lamMin) G _ hSum hβ hlamMin
    (fun _ => le_rfl) hn hrow hcol hGround hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν A p ψ y x (hCap y x (not_le.1 hlt))))).trans ?_
  exact mo_meas_coh_final_ge β E G ν A p ψ ρS _ hSum hlamMin hLoewner hp hT hn hP1 hcol

/-- Final-temperature bound `T' ≥ Δ / log(d/(g L))` for a coherent initial system state. -/
theorem mo_meas_lp_coherent_final_temperature_lower_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) (ρS : Matrix σ σ ℂ) {β Δ J w X lamMin T' : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 ≤ lamMin) (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moMeasFinalExcitedCohI β E G ν A p ψ ρS = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloorI β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_meas_lp_coherent_excited_population_floor ν ε E G A U p ψ ρS hSum hβ hlamMin hLoewner
      hA hU hCap hp hp1 hψ hGround hTop).trans hFinal.le)).2

/-- **Masanes–Oppenheim time law (arXiv v4 eq. (14) form) for a coherent initial system state**
with a countable bath, the real-line weight register and `U` unitary on `ℓ²(σ × ι) ⊗ L²(ℝ)`:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_meas_lp_coherent_radiation_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) (ρS : Matrix σ σ ℂ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν' (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moMeasFinalExcitedCohI β E G ν' A p ψ ρS = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hν0 : 0 < ν := by rw [hνD]; positivity
  have hν1 : ν < 1 := by
    rw [hνD, div_lt_one (by positivity)]
    linarith
  have hpow : 1 / (1 - ν) = (D : ℝ) + 1 := by
    rw [hνD]
    field_simp
    ring
  have hFloor := (mo_meas_lp_coherent_excited_population_floor ν' ε E G A U p ψ ρS (X := E₀)
    hSum hβ.le hlamMin.le hLoewner hA hU hCap hp hp1 hψ hGround hTop).trans hFinal.le
  unfold moExcitedFloorI at hFloor
  have key := mo_abstract_power_entropy_eventual_time_bound ε G D hβ hΔ hT' hlamMin hGne hGround
    hGap (moBathPartitionI_pos hSum) hFloor hα hν0 hν1 hJw hκ hdg hE₀ hLow
    (by rw [add_assoc]; exact hUp) ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀
  rw [hpow, show (D : ℝ) + ((D : ℝ) + 1) = 2 * D + 1 by ring] at key
  exact key

end CountableCoherent

end Coelestis.Thermodynamics
