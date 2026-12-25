import Coelestis.QuantumDynamics.WignerWeyl

/-!
# Stationary states, the oscillator ground state and its Wigner function (QD-13)

Theory. An eigenfunction `Ĥ φ = E φ` of the Schrödinger operator gives the stationary solution
`ψ_t = e^{-iEt/ħ} φ`; its Wigner function does not change in time, so by the Moyal evolution
equation the Moyal bracket `{H, W_φ}_M` vanishes. The harmonic-oscillator ground state
`φ(x) = e^{-x²/2}` (with `ħ = m = 1`, `V = x²/2`, `E = 1/2`) is the standard example: its Wigner
function is the phase-space Gaussian `e^{-x²-p²}/√π`, and stationarity reads `-p ∂ₓW + x ∂ₚW = 0`.

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`; `Ĥ = p̂²/2m + V(x̂)` is `schrodingerHam`
with `V` a real polynomial; differentiability of paths is in the Schwartz topology, as in
`moyal_evolution_wigner`. The Gaussian is not normalised (`‖φ‖² = √π`).

Results.
* `exists_schwartz_gaussian`: `x ↦ e^{-x²/2}` is a Schwartz function.
* `schrodingerHam_gaussian`: `Ĥ φ = φ/2` for `ħ = m = 1`, `V = x²/2`.
* `wigner_smul`: `W_{cψ} = |c|² W_ψ`.
* `stationary_solves_schrodinger`: if `Ĥ φ = E φ` then `e^{-iEt/ħ} φ` is Schwartz-differentiable
  and solves `iħ ∂ₜψ = Ĥ ψ`, i.e. it satisfies the hypotheses of `moyal_evolution_wigner`.
* `moyal_bracket_eq_zero_of_eigen`: the right-hand side of the Moyal equation vanishes at `W_φ`
  for every eigenfunction `φ`.
* `wigner_gaussian`: `W(x,p) = e^{-x²-p²}/√π` for `φ = e^{-x²/2}`, `ħ = 1`.
* `wigner_gaussian_moyal_stationary`: `-p ∂ₓW + x ∂ₚW = 0` for the oscillator ground state,
  obtained from the Moyal evolution equation.

Proof sketch. Derivatives of `e^{-x²/2}` are polynomials times `e^{-x²/2}`, and
`|x|ⁿ e^{-x²/2} ≤ 2ⁿ n!` from the exponential series, which gives the Schwartz seminorm bounds.
`φ'' = (x² - 1) φ` gives the eigen-equation. The stationary path is differentiable because the
phase `e^{-iEt/ħ}` is, and `t ↦ c(t) • φ` is continuous linear in `c`. The Wigner function of the
stationary path is constant (`|e^{-iEt/ħ}| = 1`), so uniqueness of derivatives turns the Moyal
evolution equation into the vanishing bracket. For the Gaussian, the correlation is
`e^{-x²} e^{-y²/4}` and Mathlib's Gaussian Fourier integral gives `2√π e^{-p²}`. For `V = x²/2`
only `V' = x` survives in the bracket.

Not covered: excited oscillator states, time-dependent (non-stationary) solutions, and existence
of Schrödinger dynamics for general initial data.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-! ### The Gaussian as a Schwartz function -/

private noncomputable def gaussW (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

private lemma gaussW_hasDerivAt (x : ℝ) : HasDerivAt gaussW (-x * gaussW x) x := by
  have hIn : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert h using 1
    push_cast; ring
  have h := hIn.exp
  unfold gaussW
  convert h using 1
  ring

private lemma gaussW_polynomial (n : ℕ) :
    ∃ P : ℝ[X], ∀ x, iteratedDeriv n gaussW x = P.eval x * gaussW x := by
  have hIter (j : ℕ) (q : ℝ[X]) :
      ∃ P : ℝ[X], ∀ x, iteratedDeriv j (fun y => q.eval y * gaussW y) x =
        P.eval x * gaussW x := by
    induction j generalizing q with
    | zero => exact ⟨q, fun x => by rw [iteratedDeriv_zero]⟩
    | succ j ih =>
      let d := derivative q - X * q
      have hNext : deriv (fun y => q.eval y * gaussW y) = fun y => d.eval y * gaussW y := by
        funext y
        have h := (q.hasDerivAt y).mul (gaussW_hasDerivAt y)
        calc _ = _ := h.deriv
          _ = _ := by
            simp only [d, eval_sub, eval_mul, eval_X]
            ring
      rw [iteratedDeriv_succ', hNext]
      exact ih d
  simpa only [eval_one, one_mul] using hIter n 1

private lemma gaussW_bound (n : ℕ) (x : ℝ) :
    |x| ^ n * gaussW x ≤ 2 ^ n * (n.factorial : ℝ) := by
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rcases le_total |x| 1 with hx | hx
  · have hw : gaussW x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    calc |x| ^ n * gaussW x ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (abs_nonneg x) hx) hw (Real.exp_pos _).le zero_le_one
      _ ≤ 2 ^ n * (n.factorial : ℝ) := by nlinarith
  · have hcmp : gaussW x ≤ Real.exp (-(|x| / 2)) := by
      apply Real.exp_le_exp.mpr
      have : |x| ≤ x ^ 2 := by
        rw [← sq_abs]; nlinarith
      linarith
    have hpos : (0 : ℝ) < n.factorial := by positivity
    have hexp := (div_le_iff₀ hpos).mp
      (Real.pow_div_factorial_le_exp (|x| / 2) (by positivity) n)
    have hpow : |x| ^ n = 2 ^ n * (|x| / 2) ^ n := by
      rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    calc |x| ^ n * gaussW x ≤ |x| ^ n * Real.exp (-(|x| / 2)) :=
          mul_le_mul_of_nonneg_left hcmp (by positivity)
      _ = 2 ^ n * ((|x| / 2) ^ n / Real.exp (|x| / 2)) := by
          rw [Real.exp_neg, hpow]; ring
      _ ≤ 2 ^ n * (n.factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (Real.exp_pos _)]
          linarith [mul_comm (n.factorial : ℝ) (Real.exp (|x| / 2))]

private lemma gaussW_decay (k : ℕ) (P : ℝ[X]) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖P.eval x * gaussW x‖ ≤ C := by
  refine ⟨∑ n ∈ P.support, |P.coeff n| * (2 ^ (k + n) * ((k + n).factorial : ℝ)), fun x => ?_⟩
  rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  calc _ ≤ ‖x‖ ^ k * ∑ n ∈ P.support, ‖P.coeff n * x ^ n * gaussW x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ n ∈ P.support, ‖x‖ ^ k * ‖P.coeff n * x ^ n * gaussW x‖ := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n _
      have hw : 0 < gaussW x := Real.exp_pos _
      calc _ = |P.coeff n| * (|x| ^ (k + n) * gaussW x) := by
            simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hw, pow_add]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gaussW_bound (k + n) x) (abs_nonneg _)

private noncomputable def gaussR : 𝓢(ℝ, ℝ) where
  toFun := gaussW
  smooth' := by unfold gaussW; fun_prop
  decay' := by
    intro k n
    obtain ⟨P, hP⟩ := gaussW_polynomial n
    obtain ⟨C, hC⟩ := gaussW_decay k P
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP]
    exact hC x

private noncomputable def gaussS : 𝓢(ℝ, ℂ) :=
  postcompCLM (𝕜 := ℝ) (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) gaussR

private lemma gaussS_apply (x : ℝ) : gaussS x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) := rfl

/-- **The Gaussian is a Schwartz function.** -/
theorem exists_schwartz_gaussian :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) :=
  ⟨gaussS, gaussS_apply⟩

/-! ### Harmonic-oscillator ground state -/

private lemma gaussC_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.exp (-(y ^ 2) / 2) : ℝ) : ℂ))
      (-(x : ℂ) * ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) x := by
  have h := (gaussW_hasDerivAt x).ofReal_comp
  simpa [gaussW] using h

/-- **Harmonic-oscillator ground state.** With `ħ = m = 1` and `V(x) = x²/2`, the Gaussian
`e^{-x²/2}` is an eigenfunction of `Ĥ = p̂²/2 + V(x̂)` with eigenvalue `1/2`. -/
theorem schrodingerHam_gaussian (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = (1 / 2 : ℂ) • φ := by
  have hFun : (φ : ℝ → ℂ) = fun y => ((Real.exp (-(y ^ 2) / 2) : ℝ) : ℂ) := funext hφ
  have hD : ∀ y, deriv (φ : ℝ → ℂ) y = -(y : ℂ) * φ y := by
    intro y; rw [hFun, (gaussC_hasDerivAt y).deriv]
  have hP1 : (momOpS 1 φ : ℝ → ℂ) = fun y : ℝ => Complex.I * ((y : ℂ) * φ y) := by
    funext y; rw [momOpS_apply, hD]; push_cast; ring
  have hP2 : ∀ z : ℝ, (momOpS 1 ^ 2) φ z = (1 - (z : ℂ) ^ 2) * φ z := by
    intro z
    rw [pow_two]
    change momOpS 1 (momOpS 1 φ) z = _
    rw [momOpS_apply, hP1]
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * ((y : ℂ) * φ y))
        (Complex.I * (1 * φ z + (z : ℂ) * (-(z : ℂ) * φ z))) z := by
      have hφd : HasDerivAt (φ : ℝ → ℂ) (-(z : ℂ) * φ z) z := by
        rw [← hD]; exact (φ.differentiableAt).hasDerivAt
      exact ((hasDerivAt_id z).ofReal_comp.mul hφd).const_mul Complex.I
    rw [h1.deriv]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hV : Polynomial.aeval posOpS ((C (1 / 2 : ℝ) * X ^ 2).map (algebraMap ℝ ℂ)) =
      (1 / 2 : ℂ) • posOpS ^ 2 := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    congr 1
    simp
  have hX2 : ∀ z : ℝ, (posOpS ^ 2) φ z = (z : ℂ) ^ 2 * φ z := by
    intro z
    rw [pow_two]
    change posOpS (posOpS φ) z = _
    rw [posOpS_apply, posOpS_apply]; ring
  ext z
  rw [schrodingerHam, hV, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    hP2, hX2]
  simp only [smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ### Stationary states -/

/-- The phase `e^{-iEt/ħ}`. -/
private noncomputable def statPhase (E ħ t : ℝ) : ℂ := Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))

private lemma statPhase_hasDerivAt (E ħ t : ℝ) :
    HasDerivAt (statPhase E ħ) (-(Complex.I * ((E / ħ : ℝ) : ℂ)) * statPhase E ħ t) t := by
  have hLin : HasDerivAt (fun s : ℝ => -(Complex.I * ((E * s / ħ : ℝ) : ℂ)))
      (-(Complex.I * ((E / ħ : ℝ) : ℂ))) t := by
    have h := (((hasDerivAt_id t).const_mul E).div_const ħ).ofReal_comp.const_mul Complex.I
    convert h.neg using 1
    · funext s; simp
    · push_cast; ring
  have h := hLin.cexp
  rw [mul_comm] at h
  exact h

private lemma norm_statPhase (E ħ t : ℝ) : ‖statPhase E ħ t‖ = 1 := by
  rw [statPhase, Complex.norm_exp]
  simp

/-- `W_{cψ} = |c|² W_ψ`. -/
theorem wigner_smul (ħ : ℝ) (c : ℂ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (c • ψ) x p = ((‖c‖ ^ 2 : ℝ) : ℂ) * wigner ħ ψ x p := by
  have hCorr : ∀ y, wignerCorr (c • ψ) x y = ((‖c‖ ^ 2 : ℝ) : ℂ) * wignerCorr ψ x y := by
    intro y
    simp only [wignerCorr, smul_apply, smul_eq_mul, map_mul]
    push_cast
    rw [← Complex.mul_conj']
    ring
  simp only [wigner, hCorr, mul_assoc, integral_const_mul]
  ring

/-- **Stationary states solve the Schrödinger equation.** If `Ĥ φ = E φ` with `E` real and
`ħ ≠ 0`, then `ψ_t = e^{-iEt/ħ} φ` is differentiable in the Schwartz topology with derivative
`-(iE/ħ) ψ_t`, and `iħ ∂ₜψ = Ĥ ψ`. -/
theorem stationary_solves_schrodinger (ħ m : ℝ) (hħ : ħ ≠ 0) (V : Polynomial ℝ) (E : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (hEig : schrodingerHam ħ m V φ = (E : ℂ) • φ) (t : ℝ) :
    Tendsto (fun s => (s - t)⁻¹ • (Complex.exp (-(Complex.I * ((E * s / ħ : ℝ) : ℂ))) • φ -
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))) • φ)) (𝓝[≠] t)
      (𝓝 ((-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))) • φ)) ∧
    (Complex.I * ħ) • ((-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))) • φ) =
      schrodingerHam ħ m V (Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))) • φ) := by
  constructor
  · have hSlope := (hasDerivAt_iff_tendsto_slope.mp (statPhase_hasDerivAt E ħ t))
    have hCont : Continuous fun z : ℂ => z • φ := continuous_id.smul continuous_const
    have h := (hCont.tendsto _).comp hSlope
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, slope_def_module, statPhase]
    rw [smul_assoc, sub_smul]
  · rw [map_smul, hEig, smul_smul, smul_smul]
    congr 1
    have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **Stationary Wigner functions have vanishing Moyal bracket.** If `Ĥ φ = E φ` with `E` real, the
right-hand side of the Moyal evolution equation vanishes at `W_φ`:
`-(p/m) ∂ₓW + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW = 0`. -/
theorem moyal_bracket_eq_zero_of_eigen (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (E : ℝ) (φ : 𝓢(ℝ, ℂ)) (hEig : schrodingerHam ħ m V φ = (E : ℂ) • φ) (x p : ℝ) :
    -((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ φ x' p) x +
        ∑ j ∈ Finset.range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner ħ φ x p') p = 0 := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  obtain ⟨hDeriv, hSchr⟩ := stationary_solves_schrodinger ħ m hħ0 V E φ hEig 0
  have h := moyal_evolution_wigner ħ m hħ hm V
    (fun s => Complex.exp (-(Complex.I * ((E * s / ħ : ℝ) : ℂ))) • φ)
    (fun s => (-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((E * s / ħ : ℝ) : ℂ)))) • φ) 0 hDeriv hSchr x p
  have h0 : Complex.exp (-(Complex.I * ((E * 0 / ħ : ℝ) : ℂ))) • φ = φ := by simp
  have hConst : (fun s : ℝ => wigner ħ (Complex.exp (-(Complex.I * ((E * s / ħ : ℝ) : ℂ))) • φ) x p) =
      fun _ => wigner ħ φ x p := by
    funext s
    rw [wigner_smul, ← statPhase, norm_statPhase]
    simp
  simp only [h0, hConst] at h
  exact h.unique (hasDerivAt_const 0 _)

/-! ### The Wigner function of the Gaussian -/

/-- **Wigner function of the oscillator ground state.** For `φ(x) = e^{-x²/2}` and `ħ = 1`,
`W(x,p) = e^{-x²-p²}/√π` (the normalised state `π^{-1/4} φ` has `W = e^{-x²-p²}/π`). -/
theorem wigner_gaussian (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ))
    (x p : ℝ) :
    wigner 1 φ x p = ((Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  have hPt : ∀ y : ℝ, wignerCorr φ x y * Complex.exp (((p * y / 1 : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-(x ^ 2)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * p * y) * Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2)) := by
    intro y
    simp only [wignerCorr, hφ, Complex.conj_ofReal]
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hPt), integral_const_mul,
    fourierIntegral_gaussian (by norm_num) (p : ℂ)]
  have hπ : 0 < Real.pi := Real.pi_pos
  have hSqrt : ((Real.pi : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / (1 / 4) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hExp : Complex.exp (-(p : ℂ) ^ 2 / (4 * (1 / 4))) = ((Real.exp (-(p ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hSqrt, hExp]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  have hss : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hπ.le
  have hReal : (2 * Real.pi * 1)⁻¹ * (Real.exp (-(x ^ 2)) * (2 * Real.sqrt Real.pi *
      Real.exp (-(p ^ 2)))) = Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi := by
    rw [sub_eq_add_neg, Real.exp_add]
    generalize Real.sqrt Real.pi = r at hs hss ⊢
    rw [← hss]
    field_simp
  rw [← hReal]
  push_cast
  ring

/-- **Moyal stationarity of the oscillator ground state.** For `φ(x) = e^{-x²/2}`, `ħ = m = 1` and
`V = x²/2`, the Moyal evolution equation applied to the stationary path `e^{-it/2} φ` gives
`-p ∂ₓW + x ∂ₚW = 0` (the Moyal bracket of `H = (p² + x²)/2` reduces to its Poisson bracket). -/
theorem wigner_gaussian_moyal_stationary (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    -(p : ℂ) * deriv (fun x' => wigner 1 φ x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 φ x p') p = 0 := by
  have h := moyal_bracket_eq_zero_of_eigen 1 1 one_pos one_ne_zero (C (1 / 2 : ℝ) * X ^ 2)
    (1 / 2) φ (by rw [schrodingerHam_gaussian φ hφ]; push_cast; rfl) x p
  have hV : (C (1 / 2 : ℝ) * X ^ 2 : ℝ[X]) = monomial 2 (1 / 2) := C_mul_X_pow_eq_monomial
  rw [hV, natDegree_monomial_eq 2 (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_monomial] at h
  norm_num [Nat.choose] at h
  simpa [iteratedDeriv_one] using h

end Coelestis.QuantumDynamics
