import Coelestis.QuantumDynamics.MandelstamTammBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# QD-03 · Mandelstam–Tamm orthogonalization time for finite-dimensional Schrödinger evolution

Theory: the Mandelstam–Tamm quantum speed limit (catalogue parent QD-03) in its
orthogonalization-time form: a state that evolves into an orthogonal state needs at least the
time `t ≥ πℏ/(2ΔE)`.

Setting and assumptions: a finite-dimensional complex inner-product space `V`, a fixed
Hermitian (symmetric) Hamiltonian `H`, a constant `ℏ > 0` and a trajectory `ψ : ℝ → V` that
satisfies the Schrödinger equation `ψ' = -(i/ℏ) H ψ` at every time, with a normalized initial
state `‖ψ 0‖ = 1`. The energy spread is `ΔE = quantumStdDev H (ψ 0) = ‖Hψ₀ - ⟨H⟩ψ₀‖`, the
convention of QD-30 (it equals `√(⟨H²⟩ - ⟨H⟩²)` for a unit vector, `quantumStdDev_sq`).
Positivity of `ΔE` is not assumed: it is part of the conclusion, since an energy eigenstate
never becomes orthogonal to itself. The bound is stated for `|t|`, so it covers evolution
forwards and backwards in time.

Version: pure states, time-independent Hamiltonian, the Mandelstam–Tamm (not the
Margolus–Levitin) bound. The intermediate results are the survival-probability speed bound
`|dp/dt| ≤ 2 (ΔE/ℏ) √p √(1-p)` for `p(t) = |⟨ψ₀|ψ(t)⟩|²` and the fidelity-angle bound
`arccos |⟨ψ₀|ψ(t)⟩| ≤ ΔE |t| / ℏ`.

Proof sketch: the norm is conserved. Writing `Hψ₀ = ⟨H⟩ψ₀ + v₀` with `v₀ ⟂ ψ₀` and
`‖v₀‖ = ΔE`, the amplitude `c(t) = ⟨ψ₀|ψ(t)⟩` satisfies `c' = -(i/ℏ)(⟨H⟩c + ⟨v₀|ψ(t) - cψ₀⟩)`;
Cauchy–Schwarz gives the survival-probability bound. For `0 < k < 1` the function
`arccos (k (2p - 1))` is differentiable with derivative bounded by `2ΔE/ℏ`, so by the mean value
theorem it is `2ΔE/ℏ`-Lipschitz; letting `k → 1` gives `arccos (2p - 1) ≤ 2ΔE|t|/ℏ`, and
`arccos (2r² - 1) = 2 arccos r`. Orthogonality `c(t) = 0` gives `π/2 ≤ ΔE|t|/ℏ`. The regularization
by `k` avoids the endpoints `p ∈ {0, 1}`, where `arccos √p` is not differentiable.

Not covered: the Margolus–Levitin bound `t ≥ πℏ/(2(⟨H⟩ - E₀))`; mixed states;
time-dependent, infinite-dimensional or unbounded Hamiltonians.

Catalogue id: QD-03 (remaining gap; extension after QD-30). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace ComplexConjugate

/-- Norm conservation along a Schrödinger trajectory with a Hermitian Hamiltonian. -/
private lemma norm_conserved {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (H : V →L[ℂ] V) (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (s : ℝ) :
    ‖ψ s‖ = ‖ψ 0‖ := by
  have hd : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun s => ⟪ψ s, ψ s⟫_ℂ) 0 Set.univ x := by
    intro x _
    have h := (hψ x).inner ℂ (hψ x)
    have hzero : ⟪ψ x, -((Complex.I / (ℏ : ℂ)) • H (ψ x))⟫_ℂ +
        ⟪-((Complex.I / (ℏ : ℂ)) • H (ψ x)), ψ x⟫_ℂ = 0 := by
      have hHx : ⟪H (ψ x), ψ x⟫_ℂ = ⟪ψ x, H (ψ x)⟫_ℂ := hH (ψ x) (ψ x)
      simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hHx,
        map_div₀, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hzero] at h
    exact h.hasDerivWithinAt
  have hle := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (fun _ _ => by simp) (Set.mem_univ 0) (Set.mem_univ s)
  have heq : ⟪ψ s, ψ s⟫_ℂ = ⟪ψ 0, ψ 0⟫_ℂ := by
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at heq
  have h2 : ‖ψ s‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast heq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- Survival-probability speed bound: along a Schrödinger trajectory with Hermitian `H` and
normalized initial state, `p(s) = |⟨ψ 0|ψ s⟩|²` is differentiable and
`|dp/ds| ≤ 2 (ΔE/ℏ) √p √(1-p)`, written with `r = |⟨ψ 0|ψ s⟩|` as `2 (ΔE/ℏ) r √(1 - r²)`. -/
theorem survival_probability_speed_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (hNorm : ‖ψ 0‖ = 1)
    (s : ℝ) :
    HasDerivAt (fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2) (deriv (fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2) s) s ∧
      |deriv (fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2) s| ≤
        2 * (quantumStdDev H (ψ 0) / ℏ) * ‖⟪ψ 0, ψ s⟫_ℂ‖ *
          Real.sqrt (1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) := by
  set ψ₀ := ψ 0 with hψ₀
  set c : ℂ := ⟪ψ₀, ψ s⟫_ℂ with hc
  set E : ℝ := (⟪ψ₀, H ψ₀⟫_ℂ).re with hE
  set v : V := H ψ₀ - (E : ℂ) • ψ₀ with hv
  -- derivative of the amplitude
  have hamp : HasDerivAt (fun u => ⟪ψ₀, ψ u⟫_ℂ)
      ⟪ψ₀, -((Complex.I / (ℏ : ℂ)) • H (ψ s))⟫_ℂ s := by
    have h := (hasDerivAt_const s ψ₀).inner ℂ (hψ s)
    simpa using h
  have hp := hamp.norm_sq
  have hderiv := hp.deriv
  refine ⟨hderiv ▸ hp, ?_⟩
  rw [hderiv]
  -- algebra of the amplitude derivative
  have hEc : ⟪ψ₀, H ψ₀⟫_ℂ = (E : ℂ) := by
    have h1 : conj ⟪ψ₀, H ψ₀⟫_ℂ = ⟪ψ₀, H ψ₀⟫_ℂ := by
      rw [inner_conj_symm]; exact hH ψ₀ ψ₀
    exact (Complex.conj_eq_iff_re.mp h1).symm
  have hψ₀₀ : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hNorm]; simp
  have hv0 : ⟪v, ψ₀⟫_ℂ = 0 := by
    have hH0 : ⟪H ψ₀, ψ₀⟫_ℂ = ⟪ψ₀, H ψ₀⟫_ℂ := hH ψ₀ ψ₀
    rw [hv, inner_sub_left, inner_smul_left, hH0, hEc, hψ₀₀, Complex.conj_ofReal]; ring
  have hsplit : ⟪ψ₀, H (ψ s)⟫_ℂ = ⟪v, ψ s - c • ψ₀⟫_ℂ + (E : ℂ) * c := by
    have hHs : ⟪H ψ₀, ψ s⟫_ℂ = ⟪ψ₀, H (ψ s)⟫_ℂ := hH ψ₀ (ψ s)
    rw [← hHs, inner_sub_right, inner_smul_right, hv0, hv, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal]
    ring
  set w : ℂ := ⟪v, ψ s - c • ψ₀⟫_ℂ with hw
  have hnormv : ‖v‖ = quantumStdDev H ψ₀ := rfl
  have hNs : ‖ψ s‖ = 1 := by rw [norm_conserved H hH hψ s, hNorm]
  have hperp : ‖ψ s - c • ψ₀‖ = Real.sqrt (1 - ‖c‖ ^ 2) := by
    have hsq : ‖ψ s - c • ψ₀‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hNs, hNorm, mul_one]
      have hcc : ⟪ψ s, ψ₀⟫_ℂ = conj c := by rw [hc, inner_conj_symm]
      rw [hcc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hwle : ‖w‖ ≤ quantumStdDev H ψ₀ * Real.sqrt (1 - ‖c‖ ^ 2) := by
    rw [← hnormv, ← hperp]; exact norm_inner_le_norm _ _
  -- the real-inner derivative
  have hre : ⟪c, ⟪ψ₀, -((Complex.I / (ℏ : ℂ)) • H (ψ s))⟫_ℂ⟫_ℝ =
      (-(Complex.I / (ℏ : ℂ)) * w * conj c).re := by
    rw [inner_neg_right, inner_smul_right, hsplit, Complex.inner]
    have hcc : (c * conj c) = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
    have : -(Complex.I / (ℏ : ℂ) * (w + (E : ℂ) * c)) * conj c =
        -(Complex.I / (ℏ : ℂ)) * w * conj c -
          Complex.I * (((E * Complex.normSq c / ℏ : ℝ)) : ℂ) := by
      push_cast
      rw [← hcc]
      field_simp
      ring
    rw [this, Complex.sub_re]
    simp
  rw [hre, abs_mul, abs_two]
  have hbound : |(-(Complex.I / (ℏ : ℂ)) * w * conj c).re| ≤
      quantumStdDev H ψ₀ / ℏ * ‖c‖ * Real.sqrt (1 - ‖c‖ ^ 2) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_conj, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℏ]
    calc 1 / ℏ * ‖w‖ * ‖c‖ ≤ 1 / ℏ * (quantumStdDev H ψ₀ * Real.sqrt (1 - ‖c‖ ^ 2)) * ‖c‖ := by
          gcongr
      _ = quantumStdDev H ψ₀ / ℏ * ‖c‖ * Real.sqrt (1 - ‖c‖ ^ 2) := by ring
  calc 2 * |(-(Complex.I / (ℏ : ℂ)) * w * conj c).re|
      ≤ 2 * (quantumStdDev H ψ₀ / ℏ * ‖c‖ * Real.sqrt (1 - ‖c‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- `arccos (2r² - 1) = 2 arccos r` for `0 ≤ r ≤ 1` (double-angle identity). -/
private lemma arccos_two_mul_sq_sub_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Real.arccos (2 * r ^ 2 - 1) = 2 * Real.arccos r := by
  have hcos : Real.cos (2 * Real.arccos r) = 2 * r ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith) h1]
  have hle : Real.arccos r ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr h0
  rw [← hcos, Real.arccos_cos (by positivity [Real.arccos_nonneg r]) (by linarith)]

/-- Fidelity-angle form of the Mandelstam–Tamm bound: along a Schrödinger trajectory with
Hermitian `H` and normalized initial state, the angle between the initial and the evolved state
grows at most at the rate `ΔE/ℏ`: `arccos |⟨ψ 0|ψ t⟩| ≤ ΔE |t| / ℏ`. -/
theorem mandelstam_tamm_angle_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (hNorm : ‖ψ 0‖ = 1)
    (t : ℝ) :
    Real.arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ quantumStdDev H (ψ 0) * |t| / ℏ := by
  set ω : ℝ := quantumStdDev H (ψ 0) / ℏ with hω
  have hω0 : 0 ≤ ω := div_nonneg (norm_nonneg _) hℏ.le
  set r : ℝ → ℝ := fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ with hr
  set p : ℝ → ℝ := fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2 with hp
  have hr0 : ∀ u, 0 ≤ r u := fun u => norm_nonneg _
  have hr1 : ∀ u, r u ≤ 1 := by
    intro u
    calc r u ≤ ‖ψ 0‖ * ‖ψ u‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_conserved H hH hψ u, hNorm, mul_one]
  have hp0 : p 0 = 1 := by
    simp only [hp, inner_self_eq_norm_sq_to_K, hNorm]; simp
  have hspeed := survival_probability_speed_bound H hH hℏ hψ hNorm
  -- the regularized angle is `2ω`-Lipschitz for every `0 < k < 1`
  have hk : ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      Real.arccos (k * (2 * p t - 1)) - Real.arccos k ≤ 2 * ω * |t| := by
    rintro k ⟨hk0, hk1⟩
    have hX : ∀ u, |2 * p u - 1| ≤ 1 := by
      intro u
      have h0 := hr0 u
      have h1 := hr1 u
      have hpu : p u = r u ^ 2 := rfl
      rw [abs_le, hpu]
      constructor <;> nlinarith
    have hy : ∀ u, |k * (2 * p u - 1)| < 1 := by
      intro u
      rw [abs_mul, abs_of_pos hk0]
      calc k * |2 * p u - 1| ≤ k * 1 := mul_le_mul_of_nonneg_left (hX u) hk0.le
        _ < 1 := by linarith
    have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (fun u => Real.arccos (k * (2 * p u - 1)))
          (-(1 / Real.sqrt (1 - (k * (2 * p x - 1)) ^ 2)) *
            (k * (2 * deriv p x))) Set.univ x := by
      intro x _
      have hyx := abs_lt.mp (hy x)
      have hin : HasDerivAt (fun u => k * (2 * p u - 1)) (k * (2 * deriv p x)) x := by
        have := (((hspeed x).1.const_mul 2).sub_const 1).const_mul k
        simpa using this
      exact ((Real.hasDerivAt_arccos (by linarith [hyx.1]) (by linarith [hyx.2])).comp x
        hin).hasDerivWithinAt
    have hbound : ∀ x ∈ (Set.univ : Set ℝ),
        ‖-(1 / Real.sqrt (1 - (k * (2 * p x - 1)) ^ 2)) * (k * (2 * deriv p x))‖ ≤
          2 * ω := by
      intro x _
      set X := 2 * p x - 1 with hXdef
      have hyx := hy x
      have hD : 0 < 1 - (k * X) ^ 2 := by
        have : (k * X) ^ 2 < 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (k * X)]
        linarith
      have hsD : 0 < Real.sqrt (1 - (k * X) ^ 2) := Real.sqrt_pos.mpr hD
      have hsp := (hspeed x).2
      have hpx : p x = r x ^ 2 := rfl
      have h1r : 0 ≤ 1 - r x ^ 2 := by nlinarith [hr0 x, hr1 x]
      -- `2 r √(1 - r²) ≤ √(1 - (kX)²)`
      have hkey : 2 * r x * Real.sqrt (1 - r x ^ 2) ≤ Real.sqrt (1 - (k * X) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        have hsq : (2 * r x * Real.sqrt (1 - r x ^ 2)) ^ 2 = 1 - X ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1r, hXdef, hpx]; ring
        rw [hsq]
        have hX2 : (k * X) ^ 2 ≤ X ^ 2 := by
          rw [mul_pow]
          have : k ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg X]
        linarith
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / Real.sqrt (1 - (k * X) ^ 2)),
        abs_mul, abs_of_pos hk0, abs_mul, abs_two]
      rw [one_div, inv_mul_le_iff₀ hsD]
      have hdp : |deriv p x| ≤ 2 * ω * r x * Real.sqrt (1 - r x ^ 2) := hsp
      calc k * (2 * |deriv p x|) ≤ 1 * (2 * |deriv p x|) :=
            mul_le_mul_of_nonneg_right hk1.le (by positivity)
        _ ≤ 2 * (2 * ω * r x * Real.sqrt (1 - r x ^ 2)) := by linarith
        _ = 2 * ω * (2 * r x * Real.sqrt (1 - r x ^ 2)) := by ring
        _ ≤ 2 * ω * Real.sqrt (1 - (k * X) ^ 2) := by gcongr
        _ = Real.sqrt (1 - (k * X) ^ 2) * (2 * ω) := by ring
    have hlip := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (Set.mem_univ 0) (Set.mem_univ t)
    simp only [hp0, sub_zero, Real.norm_eq_abs] at hlip
    have : 2 * (1 : ℝ) - 1 = 1 := by norm_num
    rw [this, mul_one] at hlip
    exact (le_abs_self _).trans hlip
  -- let `k → 1⁻`
  have hlim : Filter.Tendsto (fun k : ℝ => Real.arccos (k * (2 * p t - 1)) - Real.arccos k)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.arccos (1 * (2 * p t - 1)) - Real.arccos 1)) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub
      Real.continuous_arccos).continuousAt.tendsto
  have hev : ∀ᶠ k in nhdsWithin (1 : ℝ) (Set.Iio 1),
      Real.arccos (k * (2 * p t - 1)) - Real.arccos k ≤ 2 * ω * |t| :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) hk
  have hfin := le_of_tendsto hlim hev
  rw [one_mul, Real.arccos_one, sub_zero] at hfin
  have hpt : p t = r t ^ 2 := rfl
  rw [hpt, arccos_two_mul_sq_sub_one (hr0 t) (hr1 t)] at hfin
  have : Real.arccos (r t) ≤ ω * |t| := by linarith
  calc Real.arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ = Real.arccos (r t) := rfl
    _ ≤ ω * |t| := this
    _ = quantumStdDev H (ψ 0) * |t| / ℏ := by rw [hω]; ring

/-- Mandelstam–Tamm orthogonalization time: along a Schrödinger trajectory `iℏ ψ' = Hψ` of a
finite-dimensional system with Hermitian Hamiltonian `H` and normalized initial state, if the
evolved state `ψ t` is orthogonal to the initial state then the energy spread
`ΔE = quantumStdDev H (ψ 0)` is positive and `|t| ≥ πℏ/(2ΔE)`. -/
theorem mandelstam_tamm_orthogonalization_time {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (hNorm : ‖ψ 0‖ = 1)
    {t : ℝ} (hOrth : ⟪ψ 0, ψ t⟫_ℂ = 0) :
    0 < quantumStdDev H (ψ 0) ∧
      Real.pi * ℏ / (2 * quantumStdDev H (ψ 0)) ≤ |t| := by
  have hang := mandelstam_tamm_angle_bound H hH hℏ hψ hNorm t
  rw [hOrth, norm_zero, Real.arccos_zero, le_div_iff₀ hℏ] at hang
  have hΔ0 : 0 ≤ quantumStdDev H (ψ 0) := norm_nonneg _
  have hpos : 0 < Real.pi / 2 * ℏ := by positivity
  have hΔ : 0 < quantumStdDev H (ψ 0) := by
    rcases hΔ0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hang; linarith
  refine ⟨hΔ, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

end Coelestis.QuantumDynamics
