import Coelestis.QuantumDynamics.WignerWeyl

/-!
# The free Schrödinger flow on Schwartz space and Moyal evolution of arbitrary states (QD-13)

Theory. The free Schrödinger equation `iħ ∂ₜψ = -(ħ²/2m) ψ''` is solved for every Schwartz initial
datum by the Fourier multiplier `U_t = 𝓕⁻¹ ∘ e^{-2π²iħtξ²/m} ∘ 𝓕` (Mathlib's convention
`𝓕f(ξ) = ∫ e^{-2πixξ} f(x) dx`, so `d/dx ↔ 2πiξ`). `U_t` maps `𝓢(ℝ, ℂ)` to itself continuously,
`U_0 = 1`, and `t ↦ U_t ψ` is differentiable in the Schwartz topology with derivative
`(iħ/2m) (U_t ψ)''`. Feeding this path into the Moyal evolution theorem gives the free Moyal
(Liouville) equation `∂ₜW = -(p/m) ∂ₓW` for the Wigner function of every Schwartz state.

Version (one degree of freedom). `ħ > 0`, `m ≠ 0`; states in `𝓢(ℝ, ℂ)`; `V = 0`; the derivative of
the path is the limit of difference quotients in the Schwartz topology, as required by
`moyal_evolution_wigner`.

Results.
* `chirp_hasTemperateGrowth`: `ξ ↦ e^{-icξ²}` has temperate growth, so multiplication by it is a
  continuous linear map of `𝓢(ℝ, ℂ)` (Mathlib's `smulLeftCLM`).
* `freeFlow`: `U_t = fourierMultiplierCLM ℂ (ξ ↦ e^{-2π²iħtξ²/m})`; `freeFlow_zero`: `U_0 ψ = ψ`.
* `freeFlow_hasDeriv`: `(s - t)⁻¹ (U_s ψ - U_t ψ) → (iħ/2m) (U_t ψ)''` in `𝓢(ℝ, ℂ)`.
* `freeFlow_solves_schrodinger`: `iħ ∂ₜ U_t ψ = Ĥ₀ U_t ψ` with `Ĥ₀ = schrodingerHam ħ m 0`.
* `moyal_free_flow`: `∂ₜ W[U_t ψ](x,p) = -(p/m) ∂ₓ W[U_t ψ](x,p)` for every `ψ ∈ 𝓢(ℝ, ℂ)`.

Proof sketch. Write `M_c` for multiplication by `e^{-icξ²}` and `Z` for multiplication by `-iξ²`.
With `E_c Φ = M_c Φ - Φ - c ZΦ`, the bound `|e^{iθ} - 1 - iθ| ≤ 2θ²` gives the weighted sup bound
`‖ξ^k E_c Φ‖ ≤ 2c² ‖ξ^{k+4} Φ‖`; the identity
`(E_c Φ)' = E_c(Φ') - 2ic E_c(ξΦ) - 2c² ξ³Φ` and induction on the number of derivatives give
`seminorm_{k,n}(E_c Φ) ≤ C c²` for `|c| ≤ 1`. Hence `c⁻¹(M_c Φ - Φ) → ZΦ` in `𝓢`. Since
`M_{c+c'} = M_c M_{c'}` and `𝓕⁻¹` is continuous, the difference quotients of `U_t ψ` converge to
`𝓕⁻¹(κ Z 𝓕 U_t ψ)`, `κ = 2π²ħ/m`; Mathlib's `lineDeriv_eq_fourierMultiplierCLM` identifies this with
`(iħ/2m)(U_t ψ)''`.

Not covered: flows for nonzero potentials (in particular the oscillator flow for general data),
free transport `W_t(x,p) = W_0(x - pt/m, p)` for general data as a closed formula, unitarity of `U_t`
in `L²`, and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap Filter Topology Polynomial FourierTransform LineDeriv

/-! ### The chirp multiplier -/

/-- The chirp `ξ ↦ e^{-icξ²}`. -/
noncomputable def chirp (c ξ : ℝ) : ℂ := Complex.exp (Complex.I * ((-(c * ξ ^ 2) : ℝ) : ℂ))

/-- **The chirp has temperate growth.** -/
theorem chirp_hasTemperateGrowth (c : ℝ) : (chirp c).HasTemperateGrowth := by
  have h : chirp c = (fun x : ℝ => Complex.exp (x * Complex.I)) ∘ (fun ξ : ℝ => -(c * ξ ^ 2)) := by
    funext ξ; simp only [chirp, Function.comp_apply, mul_comm Complex.I]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- The generator `ξ ↦ -iξ²`. -/
private noncomputable def quad (ξ : ℝ) : ℂ := -Complex.I * ((ξ * ξ : ℝ) : ℂ)

private lemma quad_hasTemperateGrowth : quad.HasTemperateGrowth := by
  unfold quad; fun_prop

private lemma chirp_mul (a b : ℝ) : chirp a * chirp b = chirp (a + b) := by
  funext ξ
  simp only [Pi.mul_apply, chirp, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma chirp_zero : chirp 0 = fun _ => 1 := by
  funext ξ; simp [chirp]

/-- Multiplication by the chirp. -/
private noncomputable def Mc (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ (chirp c)

private noncomputable def Zq : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ quad

private lemma Mc_apply (c : ℝ) (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) : Mc c Φ x = chirp c x * Φ x := by
  rw [Mc, smulLeftCLM_apply_apply (chirp_hasTemperateGrowth c), smul_eq_mul]

private lemma Zq_apply (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) : Zq Φ x = quad x * Φ x := by
  rw [Zq, smulLeftCLM_apply_apply quad_hasTemperateGrowth, smul_eq_mul]

private lemma Mc_Mc (a b : ℝ) (Φ : 𝓢(ℝ, ℂ)) : Mc a (Mc b Φ) = Mc (a + b) Φ := by
  rw [Mc, Mc, Mc, smulLeftCLM_smulLeftCLM_apply (chirp_hasTemperateGrowth a)
    (chirp_hasTemperateGrowth b), chirp_mul]

/-! ### The quadratic estimate -/

private lemma norm_exp_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - 1 - Complex.I * θ‖ ≤ 2 * θ ^ 2 := by
  have hn : ‖Complex.I * (θ : ℂ)‖ = |θ| := by simp
  rcases le_or_gt |θ| 1 with hθ | hθ
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * θ) (by rw [hn]; exact hθ)
    rw [hn, sq_abs] at h
    nlinarith [sq_nonneg θ]
  · have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rw [Real.norm_eq_abs] at h1
    calc ‖Complex.exp (Complex.I * θ) - 1 - Complex.I * θ‖
        ≤ ‖Complex.exp (Complex.I * θ) - 1‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
      _ ≤ |θ| + |θ| := by rw [hn]; linarith
      _ ≤ 2 * θ ^ 2 := by nlinarith [sq_abs θ]

/-- `E_c Φ = M_c Φ - Φ - c ZΦ`. -/
private noncomputable def Ec (c : ℝ) (Φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  Mc c Φ - Φ - ((c : ℝ) : ℂ) • Zq Φ

private lemma Ec_apply (c : ℝ) (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Ec c Φ x = (chirp c x - 1 - c * quad x) * Φ x := by
  simp only [Ec, sub_apply, smul_apply, smul_eq_mul, Mc_apply, Zq_apply]; ring

private lemma chirp_hasDerivAt (c x : ℝ) :
    HasDerivAt (chirp c) (chirp c x * (Complex.I * ((-(2 * c * x)) : ℝ))) x := by
  have hin : HasDerivAt (fun y : ℝ => Complex.I * ((-(c * y ^ 2) : ℝ) : ℂ))
      (Complex.I * ((-(2 * c * x)) : ℝ)) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul c).neg.ofReal_comp).const_mul Complex.I
    refine h.congr_deriv ?_
    push_cast; ring
  exact hin.cexp

private lemma quad_hasDerivAt (x : ℝ) : HasDerivAt quad (-Complex.I * (2 * x)) x := by
  have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).ofReal_comp).const_mul (-Complex.I)
  refine h.congr_deriv ?_
  simp only [id]
  push_cast; ring

private lemma deriv_Ec (c : ℝ) (Φ : 𝓢(ℝ, ℂ)) :
    derivCLM ℂ ℂ (Ec c Φ) = Ec c (derivCLM ℂ ℂ Φ) - (2 * Complex.I * c) • Ec c (posOpS Φ) -
      (2 * (c : ℂ) ^ 2) • posOpS (posOpS (posOpS Φ)) := by
  ext x
  have hΦ : HasDerivAt (Φ : ℝ → ℂ) (deriv Φ x) x := (Φ.differentiableAt).hasDerivAt
  have hfun : (Ec c Φ : ℝ → ℂ) = fun y => (chirp c y - 1 - c * quad y) * Φ y :=
    funext (Ec_apply c Φ)
  have hD : HasDerivAt (fun y => (chirp c y - 1 - c * quad y) * Φ y)
      ((chirp c x * (Complex.I * ((-(2 * c * x)) : ℝ)) - c * (-Complex.I * (2 * x))) * Φ x +
        (chirp c x - 1 - c * quad x) * deriv Φ x) x :=
    ((((chirp_hasDerivAt c x).sub_const 1).sub ((quad_hasDerivAt x).const_mul (c : ℂ))).mul hΦ)
  rw [derivCLM_apply, hfun, hD.deriv]
  simp only [sub_apply, smul_apply, smul_eq_mul, Ec_apply, posOpS_apply, derivCLM_apply, quad]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma seminorm_succ_le' (k n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k (n + 1) f ≤ SchwartzMap.seminorm ℂ k n (derivCLM ℂ ℂ f) := by
  refine seminorm_le_bound ℂ k (n + 1) f (apply_nonneg _ _) fun x => ?_
  have h := le_seminorm ℂ k n (derivCLM ℂ ℂ f) x
  have hfun : ((derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv f :=
    funext fun y => by simp [derivCLM_apply]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfun, ← iteratedDeriv_succ'] at h
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private lemma Ec_bound (n : ℕ) : ∀ (k : ℕ) (Φ : 𝓢(ℝ, ℂ)), ∃ C, 0 ≤ C ∧ ∀ c : ℝ, |c| ≤ 1 →
    SchwartzMap.seminorm ℂ k n (Ec c Φ) ≤ C * c ^ 2 := by
  induction n with
  | zero =>
    intro k Φ
    refine ⟨2 * SchwartzMap.seminorm ℂ (k + 4) 0 Φ, by positivity, fun c _ => ?_⟩
    refine seminorm_le_bound ℂ k 0 _ (by positivity) fun x => ?_
    rw [norm_iteratedFDeriv_zero, Ec_apply, norm_mul]
    have hq : chirp c x - 1 - c * quad x =
        Complex.exp (Complex.I * ((-(c * x ^ 2) : ℝ) : ℂ)) - 1 -
          Complex.I * ((-(c * x ^ 2) : ℝ) : ℂ) := by
      simp only [chirp, quad]; push_cast; ring
    have hb := norm_exp_I_sub_one_sub_le (-(c * x ^ 2))
    rw [← hq] at hb
    have hΦ := le_seminorm ℂ (k + 4) 0 Φ x
    rw [norm_iteratedFDeriv_zero] at hΦ
    have hx : ‖x‖ ^ (k + 4) = ‖x‖ ^ k * (x ^ 2) ^ 2 := by
      rw [pow_add, Real.norm_eq_abs, show (x ^ 2) ^ 2 = |x| ^ 4 by
        rw [← sq_abs x]; ring]
    rw [hx] at hΦ
    have hk : 0 ≤ ‖x‖ ^ k := by positivity
    calc ‖x‖ ^ k * (‖chirp c x - 1 - c * quad x‖ * ‖Φ x‖)
        ≤ ‖x‖ ^ k * (2 * (-(c * x ^ 2)) ^ 2 * ‖Φ x‖) := by gcongr
      _ = 2 * c ^ 2 * (‖x‖ ^ k * (x ^ 2) ^ 2 * ‖Φ x‖) := by ring
      _ ≤ 2 * c ^ 2 * SchwartzMap.seminorm ℂ (k + 4) 0 Φ := by gcongr
      _ = 2 * SchwartzMap.seminorm ℂ (k + 4) 0 Φ * c ^ 2 := by ring
  | succ n ih =>
    intro k Φ
    obtain ⟨C1, hC1, h1⟩ := ih k (derivCLM ℂ ℂ Φ)
    obtain ⟨C2, hC2, h2⟩ := ih k (posOpS Φ)
    set S := SchwartzMap.seminorm ℂ k n (posOpS (posOpS (posOpS Φ)))
    have hS : 0 ≤ S := apply_nonneg _ _
    refine ⟨C1 + 2 * C2 + 2 * S, by positivity, fun c hc => ?_⟩
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have hcabs : ‖(2 * Complex.I * c : ℂ)‖ = 2 * |c| := by simp
    have hcsq : ‖(2 * (c : ℂ) ^ 2)‖ = 2 * c ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
    refine (seminorm_succ_le' k n _).trans ?_
    rw [deriv_Ec]
    set p : Seminorm ℂ 𝓢(ℝ, ℂ) := SchwartzMap.seminorm ℂ k n with hp_def
    set A : 𝓢(ℝ, ℂ) := Ec c (derivCLM ℂ ℂ Φ)
    set B : 𝓢(ℝ, ℂ) := Ec c (posOpS Φ)
    set T : 𝓢(ℝ, ℂ) := posOpS (posOpS (posOpS Φ))
    have e1 : p (A - (2 * Complex.I * c) • B - (2 * (c : ℂ) ^ 2) • T) ≤
        p A + ‖(2 * Complex.I * c : ℂ)‖ * p B + ‖(2 * (c : ℂ) ^ 2)‖ * p T := by
      rw [← map_smul_eq_mul p, ← map_smul_eq_mul p]
      calc p (A - (2 * Complex.I * c) • B - (2 * (c : ℂ) ^ 2) • T)
          ≤ p (A - (2 * Complex.I * c) • B) + p ((2 * (c : ℂ) ^ 2) • T) := map_sub_le_add p _ _
        _ ≤ p A + p ((2 * Complex.I * c) • B) + p ((2 * (c : ℂ) ^ 2) • T) := by
          gcongr; exact map_sub_le_add p _ _
    refine e1.trans ?_
    rw [hcabs, hcsq]
    have hb1 := h1 c hc
    have hb2 := h2 c hc
    have hp : 0 ≤ SchwartzMap.seminorm ℂ k n (Ec c (posOpS Φ)) := apply_nonneg _ _
    have hc' : 0 ≤ |c| := abs_nonneg c
    nlinarith [mul_le_mul_of_nonneg_left hb2 hc', mul_le_mul_of_nonneg_left hc hp]

/-! ### From the quadratic estimate to convergence in `𝓢` -/

private lemma tendsto_of_quadratic {F : ℝ → 𝓢(ℝ, ℂ)} {F₀ F' : 𝓢(ℝ, ℂ)}
    (h : ∀ k n, ∃ C, ∀ᶠ h in 𝓝 (0 : ℝ),
      SchwartzMap.seminorm ℂ k n (F h - F₀ - ((h : ℝ) : ℂ) • F') ≤ C * h ^ 2) :
    Tendsto (fun h : ℝ => h⁻¹ • (F h - F₀)) (𝓝[≠] 0) (𝓝 F') := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ _]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨C, hC⟩ := h k n
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < ε / (|C| + 1) := by
    have := Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / (|C| + 1))
    filter_upwards [this] with h hh
    simpa [Metric.mem_ball, Real.dist_eq] using hh
  filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin]
    with h hb hs hne
  have hh : h ≠ 0 := by simpa using hne
  have hEq : h⁻¹ • (F h - F₀) - F' = (((h⁻¹ : ℝ)) : ℂ) • (F h - F₀ - ((h : ℝ) : ℂ) • F') := by
    ext x
    simp only [sub_apply, smul_apply, Complex.real_smul, smul_eq_mul]
    have hh' : ((h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    push_cast at hh' ⊢
    field_simp
  rw [hEq]
  show SchwartzMap.seminorm ℂ k n _ < ε
  rw [map_smul_eq_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs]
  have hpos : 0 < |h| := abs_pos.mpr hh
  have hC' : C * h ^ 2 ≤ |C| * |h| ^ 2 := by
    rw [sq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg h)
  calc |h|⁻¹ * _ ≤ |h|⁻¹ * (|C| * |h| ^ 2) := mul_le_mul_of_nonneg_left (hb.trans hC') (by positivity)
    _ = |C| * |h| := by field_simp
    _ ≤ (|C| + 1) * |h| := by nlinarith
    _ < (|C| + 1) * (ε / (|C| + 1)) := by gcongr
    _ = ε := by field_simp

private lemma tendsto_Mc (κ : ℝ) (Φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun h : ℝ => h⁻¹ • (Mc (κ * h) Φ - Φ)) (𝓝[≠] 0) (𝓝 ((κ : ℂ) • Zq Φ)) := by
  refine tendsto_of_quadratic fun k n => ?_
  obtain ⟨C, hC0, hC⟩ := Ec_bound n k Φ
  refine ⟨C * κ ^ 2, ?_⟩
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), |κ * h| ≤ 1 := by
    have hc : Continuous fun h : ℝ => |κ * h| := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  filter_upwards [hsmall] with h hh
  have hEq : Mc (κ * h) Φ - Φ - ((h : ℝ) : ℂ) • ((κ : ℂ) • Zq Φ) = Ec (κ * h) Φ := by
    rw [Ec, smul_smul]; push_cast; ring_nf
  rw [hEq]
  calc _ ≤ C * (κ * h) ^ 2 := hC _ hh
    _ = C * κ ^ 2 * h ^ 2 := by ring

/-! ### The free flow -/

/-- The free Schrödinger propagator `U_t = 𝓕⁻¹ ∘ e^{-2π²iħtξ²/m} ∘ 𝓕` on `𝓢(ℝ, ℂ)`. -/
noncomputable def freeFlow (ħ m t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  fourierMultiplierCLM ℂ (chirp (2 * Real.pi ^ 2 * ħ / m * t))

/-- **Initial condition.** `U_0 ψ = ψ`. -/
theorem freeFlow_zero (ħ m : ℝ) (ψ : 𝓢(ℝ, ℂ)) : freeFlow ħ m 0 ψ = ψ := by
  rw [freeFlow, mul_zero, chirp_zero, fourierMultiplierCLM_const]
  simp

private lemma freeFlow_eq (ħ m t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    freeFlow ħ m t ψ = 𝓕⁻ (Mc (2 * Real.pi ^ 2 * ħ / m * t) (𝓕 ψ)) := by
  rw [freeFlow, fourierMultiplierCLM_apply]; rfl

/-- `𝓕⁻¹(-iξ² 𝓕f) = (i/4π²) f''`. -/
private lemma fourierInv_Zq (f : 𝓢(ℝ, ℂ)) :
    𝓕⁻ (Zq (𝓕 f)) =
      (Complex.I / (4 * (Real.pi : ℂ) ^ 2)) • derivCLM ℂ ℂ (derivCLM ℂ ℂ f) := by
  have hT0 : (fun ξ : ℝ => inner ℝ ξ (1 : ℝ)).HasTemperateGrowth := by fun_prop
  have hT : (fun ξ : ℝ => ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hl : ∀ g : 𝓢(ℝ, ℂ), derivCLM ℂ ℂ g = (2 * Real.pi * Complex.I) •
      fourierMultiplierCLM ℂ (fun ξ : ℝ => ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) g := by
    intro g
    have h2 := fourierMultiplierCLM_ofReal ℂ hT0 g
    have h3 : (fun ξ : ℝ => ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) =
        fun ξ : ℝ => RCLike.ofReal (K := ℂ) (inner ℝ ξ (1 : ℝ)) := rfl
    rw [h3, h2, ← lineDeriv_eq_fourierMultiplierCLM]
    ext x
    simp [lineDerivOp_apply_eq_fderiv, derivCLM_apply, fderiv_apply_one_eq_deriv]
  have hmul : ((fun ξ : ℝ => ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) *
      fun ξ : ℝ => ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) = fun ξ : ℝ => ((ξ * ξ : ℝ) : ℂ) := by
    funext ξ; simp
  have hR : (fun ξ : ℝ => ((ξ * ξ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hquad : quad = (-Complex.I) • fun ξ : ℝ => ((ξ * ξ : ℝ) : ℂ) := by
    funext ξ; simp [quad]
  have hZ : 𝓕⁻ (Zq (𝓕 f)) = fourierMultiplierCLM ℂ quad f := by
    rw [fourierMultiplierCLM_apply, Zq]
  rw [hZ, hl, hl, map_smul, smul_smul, fourierMultiplierCLM_fourierMultiplierCLM_apply hT hT, hmul,
    hquad, fourierMultiplierCLM_smul hR]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The free flow is differentiable in the Schwartz topology.** For `m ≠ 0`, the difference
quotients `(s - t)⁻¹ (U_s ψ - U_t ψ)` converge in `𝓢(ℝ, ℂ)` to `(iħ/2m) (U_t ψ)''`. -/
theorem freeFlow_hasDeriv (ħ m : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Tendsto (fun s => (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ)) (𝓝[≠] t)
      (𝓝 ((Complex.I * ħ / (2 * m)) •
        derivCLM ℂ ℂ (derivCLM ℂ ℂ (freeFlow ħ m t ψ)))) := by
  set κ : ℝ := 2 * Real.pi ^ 2 * ħ / m with hκ
  set Φ : 𝓢(ℝ, ℂ) := Mc (κ * t) (𝓕 ψ) with hΦ
  have hfun : ∀ s, (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ) =
      fourierInvCLM ℂ 𝓢(ℝ, ℂ) ((s - t)⁻¹ • (Mc (κ * (s - t)) Φ - Φ)) := by
    intro s
    rw [freeFlow_eq, freeFlow_eq, hΦ, Mc_Mc, show κ * (s - t) + κ * t = κ * s by ring,
      ContinuousLinearMap.map_smul_of_tower, map_sub]
    rfl
  simp_rw [hfun]
  have hsub : Tendsto (fun s : ℝ => s - t) (𝓝[≠] t) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (t - t)) := tendsto_id.sub_const t
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [sub_eq_zero] using hs
  have hlim := ((fourierInvCLM ℂ 𝓢(ℝ, ℂ)).continuous.tendsto _).comp
    ((tendsto_Mc κ Φ).comp hsub)
  have hF : 𝓕 (freeFlow ħ m t ψ) = Φ := by
    rw [freeFlow_eq, FourierTransform.fourier_fourierInv_eq]
  have hEq : fourierInvCLM ℂ 𝓢(ℝ, ℂ) ((κ : ℂ) • Zq Φ) = (Complex.I * ħ / (2 * m)) •
      derivCLM ℂ ℂ (derivCLM ℂ ℂ (freeFlow ħ m t ψ)) := by
    rw [map_smul, fourierInvCLM_apply, ← hF, fourierInv_Zq, smul_smul]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [hκ]
    push_cast
    field_simp
    ring
  rw [← hEq]
  exact hlim

private lemma schrodingerHam_free_apply (ħ m : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    schrodingerHam ħ m 0 φ =
      (-(ħ : ℂ) ^ 2 / (2 * m)) • derivCLM ℂ ℂ (derivCLM ℂ ℂ φ) := by
  rw [schrodingerHam, Polynomial.map_zero, map_zero, add_zero]
  ext x
  simp only [ContinuousLinearMap.smul_apply, smul_apply, smul_eq_mul, pow_two,
    ContinuousLinearMap.mul_apply, momOpS, map_smul]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The free flow solves the Schrödinger equation.** For `ħ > 0`, `m ≠ 0` and every Schwartz
initial datum `ψ`, the path `t ↦ U_t ψ` is differentiable in the Schwartz topology and its derivative
`ψ'` satisfies `iħ ψ' = Ĥ₀ U_t ψ`, `Ĥ₀ = p̂²/2m`. -/
theorem freeFlow_solves_schrodinger (ħ m : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ),
      Tendsto (fun s => (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m 0 (freeFlow ħ m t ψ) := by
  refine ⟨_, freeFlow_hasDeriv ħ m hm ψ t, ?_⟩
  rw [schrodingerHam_free_apply, smul_smul]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Moyal evolution of an arbitrary Schwartz state under the free flow.** For `ħ > 0`, `m ≠ 0`
and every `ψ ∈ 𝓢(ℝ, ℂ)`, the Wigner function of `U_t ψ` satisfies the free Moyal (Liouville)
equation `∂ₜW = -(p/m) ∂ₓW`. -/
theorem moyal_free_flow (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (freeFlow ħ m s ψ) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (freeFlow ħ m t ψ) x' p) x) t := by
  obtain ⟨ψ', hD, hS⟩ := freeFlow_solves_schrodinger ħ m hm ψ t
  have h := moyal_evolution_wigner ħ m hħ hm 0 (fun s => freeFlow ħ m s ψ) (fun _ => ψ') t hD hS
    x p
  simpa using h

end Coelestis.QuantumDynamics
