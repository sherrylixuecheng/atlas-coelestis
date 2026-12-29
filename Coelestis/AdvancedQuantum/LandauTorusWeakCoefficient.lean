import Coelestis.AdvancedQuantum.LandauTorusRegularity
import Coelestis.AdvancedQuantum.WeylOneDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# QA-19 · Coefficient-wise weak eigenfunctions on the flux-`N` torus

**Theory.** Round 2 (`AdvancedQuantum.LandauTorusRegularity`) counted the `C²` magnetic-periodic
solutions of `H ψ = ħ ω_c (n + 1/2) ψ`. Here the eigenvalue equation is only required in a weak,
coefficient-wise sense: `ψ` is `C¹` on `ℝ²`, obeys both magnetic boundary conditions, and each
`y`-Fourier coefficient `c_k(x) = ∫₀^{Ly} e^{−i k_y t} ψ(x, t) dt` (`k_y = 2πk/Ly`) solves the
Weber equation `c_k'' = Q_k c_k`, `Q_k(x) = ((ħ k_y − e B x)² − 2 m E_n)/ħ²`, in the sense of
distributions on `ℝ`: `∫ c_k φ'' = ∫ φ Q_k c_k` for every real `C^∞` test function `φ` with
compact support. Every such `ψ` is one of round 1's smooth level states, and the span of these
weak states again has dimension `N`.

**Weak notion reached.** `C¹` regularity on `ℝ²` plus the coefficient-wise distributional Weber
equation. Not covered: `ψ ∈ L²_loc(ℝ²)` with weak derivatives, and `H ψ = E ψ` in `𝒟'(ℝ²)`
(passing from the two-dimensional distributional equation to the coefficient equation is not
formalized).

**Setting and assumptions.** As round 2: `m, e, B, Lx, Ly > 0`, Landau gauge (`α = 0`),
rectangular torus with `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`), integer flux
`e B Lx Ly = 2π ħ N`.

**Proof.** The coefficient `c_k` is continuous (`ψ` is `C¹`), so the one-dimensional Weyl lemma
`weyl_second_order_ode` makes it equal everywhere to a classical `C²` solution of
`c_k'' = Q_k c_k`; differentiation under the integral gives `c_k' = c_k[∂ₓψ]`. This is the
coefficient system used in round 2, and the same Wronskian / Riemann–Lebesgue / ODE-uniqueness
argument bounds the dimension by `N`. Conversely, the coefficients of a smooth level state solve
the Weber equation classically, hence weakly (integration by parts against compactly supported
test functions), so round 1's smooth level space (dimension `N`) is contained in the weak space.

Catalogue: QA-19 (builds on QA-19.44, QA-19.46 and the unnumbered `weyl_second_order_ode`).
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter
open scoped ContDiff Topology Real Interval

namespace Coelestis.AdvancedQuantum

section C1

variable {ψ : ℝ → ℝ → ℂ} {Ly Lx : ℝ} {N : ℕ}

private lemma wk_sliceX (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x t : ℝ) :
    HasDerivAt (fun x' => ψ x' t) (rgDX ψ x t) x :=
  hasDerivAt_sliceX (((hψ.differentiable (by norm_num)) (x, t)).hasFDerivAt)

private lemma wk_DX_cont (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (rgDX ψ)) :=
  (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma wk_DX_cov (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hcov : ∀ x t, ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x - Lx) t) (x t : ℝ) :
    rgDX ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * rgDX ψ (x - Lx) t := by
  have h1 : HasDerivAt (fun x' => cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x' - Lx) t)
      (cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * rgDX ψ (x - Lx) t) x :=
    ((wk_sliceX hψ (x - Lx) t).comp_sub_const x Lx).const_mul _
  have h2 : (fun x' => cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x' - Lx) t) =
      fun x' => ψ x' t := funext fun x' => (hcov x' t).symm
  rw [h2] at h1
  exact (wk_sliceX hψ x t).unique h1

private lemma wk_coeff_deriv (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (k : ℤ) (x : ℝ) :
    HasDerivAt (ltdCoeff Ly k ψ) (ltdCoeff Ly k (rgDX ψ) x) x :=
  rgCoeff_hasDerivAt hψ.continuous (wk_DX_cont hψ) (fun x t => wk_sliceX hψ x t) k x

end C1

/-! ## Classical solutions are weak solutions -/

private lemma wk_int {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) {c : ℝ → ℂ}
    (hc : Continuous c) : Integrable (fun x => (g x : ℂ) * c x) :=
  ((continuous_ofReal.comp hg).mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hgc.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])

/-- A classical solution of `c'' = Q c` solves it against every test function. -/
private lemma wk_weak_of_classical {Q c c₁ : ℝ → ℂ} (hQ : Continuous Q)
    (hc : ∀ x, HasDerivAt c (c₁ x) x) (hc₁ : ∀ x, HasDerivAt c₁ (Q x * c x) x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * c x = ∫ x, (φ x : ℂ) * (Q x * c x) := by
  have hφ1 := contDiff_infty_iff_deriv.1 hφ
  have hφ2 := contDiff_infty_iff_deriv.1 hφ1.2
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun x => (hc x).continuousAt
  have hc1c : Continuous c₁ := continuous_iff_continuousAt.2 fun x => (hc₁ x).continuousAt
  have hf : ∀ x, HasDerivAt (fun x => ((deriv φ x : ℝ) : ℂ) * c x - (φ x : ℂ) * c₁ x)
      (((deriv (deriv φ) x : ℝ) : ℂ) * c x - (φ x : ℂ) * (Q x * c x)) x := fun x => by
    have a := ((hφ2.1 x).hasDerivAt.ofReal_comp).mul (hc x)
    have b := ((hφ1.1 x).hasDerivAt.ofReal_comp).mul (hc₁ x)
    convert a.sub b using 1
    ring
  have i1 := wk_int hφ2.2.continuous hφc.deriv.deriv hcc
  have i2 := wk_int (c := fun x => Q x * c x) hφ.continuous hφc (hQ.mul hcc)
  have i3 := wk_int hφ1.2.continuous hφc.deriv hcc
  have i4 := wk_int hφ.continuous hφc hc1c
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hf (i1.sub i2) (i3.sub i4)
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  exact h0

/-! ## Weak torus states and their coefficient system -/

section Torus

variable {m e B Lx Ly : ℝ} {N n : ℕ}

/-- `C¹` magnetic-periodic states whose `y`-coefficients solve the Weber equation weakly. -/
private def IsTorusWeak (m e B Lx Ly : ℝ) (n : ℕ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry ψ) ∧
    magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
    ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * ltdCoeff Ly k ψ x =
        ∫ x, (φ x : ℂ) * (rgQ m e B Ly (landauLevel m e B n) k x * ltdCoeff Ly k ψ x)

/-- **Weyl step.** The coefficients of a weak torus state solve `c'' = Q_k c` classically. -/
private lemma wk_coeff_ode {ψ : ℝ → ℝ → ℂ} (h : IsTorusWeak m e B Lx Ly n ψ) (k : ℤ) :
    (∀ x, HasDerivAt (ltdCoeff Ly k ψ) (ltdCoeff Ly k (rgDX ψ) x) x) ∧
      ∀ x, HasDerivAt (ltdCoeff Ly k (rgDX ψ))
        (rgQ m e B Ly (landauLevel m e B n) k x * ltdCoeff Ly k ψ x) x := by
  obtain ⟨hψ, -, -, hw⟩ := h
  have h1 := wk_coeff_deriv (Ly := Ly) hψ k
  have hc : Continuous (ltdCoeff Ly k ψ) :=
    continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  obtain ⟨v, hv, hode, hae⟩ := weyl_second_order_ode isOpen_univ ordConnected_univ
    (rgQ_continuous m e B Ly (landauLevel m e B n) k).continuousOn
    (hc.locallyIntegrable.locallyIntegrableOn _) (fun φ hφ hφc _ => hw k φ hφ hφc)
  rw [contDiffOn_univ] at hv
  have hcv : ltdCoeff Ly k ψ = v :=
    (Continuous.ae_eq_iff_eq volume hc hv.continuous).1
      (by filter_upwards [hae] with x hx using hx (mem_univ x))
  subst hcv
  have hd : deriv (ltdCoeff Ly k ψ) = ltdCoeff Ly k (rgDX ψ) := funext fun x => (h1 x).deriv
  have hv' : ContDiff ℝ (1 + 1) (ltdCoeff Ly k ψ) := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact hv
  have hv1 := (contDiff_succ_iff_deriv.1 hv').2.2
  refine ⟨h1, fun x => ?_⟩
  have h2 := ((hv1.differentiable (by norm_num)) x).hasDerivAt
  rw [hd] at h2 hode
  rw [hode x (mem_univ x)] at h2
  exact h2

/-- **The Wronskian vanishes** for two weak states of the same level (as in round 2). -/
private lemma wk_wronskian_zero (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    {ψ₁ ψ₂ : ℝ → ℝ → ℂ} (h₁ : IsTorusWeak m e B Lx Ly n ψ₁)
    (h₂ : IsTorusWeak m e B Lx Ly n ψ₂) (r : ℤ) (x : ℝ) :
    ltdCoeff Ly r ψ₁ x * ltdCoeff Ly r (rgDX ψ₂) x -
      ltdCoeff Ly r (rgDX ψ₁) x * ltdCoeff Ly r ψ₂ x = 0 := by
  have hN := flux_pos hCharge hField hLx hLy hFlux
  obtain ⟨o1, o1'⟩ := wk_coeff_ode h₁ r
  obtain ⟨o2, o2'⟩ := wk_coeff_ode h₂ r
  obtain ⟨hψ₁, hTx₁, -, -⟩ := h₁
  obtain ⟨hψ₂, hTx₂, -, -⟩ := h₂
  have c₁ := cov_shift hLy hFlux hTx₁
  have c₂ := cov_shift hLy hFlux hTx₂
  have d₁ := wk_DX_cov hψ₁ c₁
  have d₂ := wk_DX_cov hψ₂ c₂
  obtain ⟨M₁, hM₁⟩ := ltdCoeff_bounded (Ly := Ly) (wk_DX_cont hψ₁) x
  obtain ⟨M₂, hM₂⟩ := ltdCoeff_bounded (Ly := Ly) (wk_DX_cont hψ₂) x
  have hinj : Function.Injective (fun j : ℕ => r - (j : ℤ) * N) := by
    intro a b hab
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have : (a : ℤ) * N = b * N := by simp only at hab; linarith
    exact_mod_cast mul_right_cancel₀ hNz this
  have hlab : Tendsto (fun j : ℕ => r - (j : ℤ) * N) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have hA := (rg_coeff_tendsto hLy (slice_continuous hψ₁.continuous x)).comp hlab
  have hB := (rg_coeff_tendsto hLy (slice_continuous hψ₂.continuous x)).comp hlab
  have hlim : Tendsto (fun j : ℕ => ‖ltdCoeff Ly (r - j * N) ψ₁ x‖ * M₂ +
      M₁ * ‖ltdCoeff Ly (r - j * N) ψ₂ x‖) atTop (𝓝 0) := by
    have := (hA.norm.mul_const M₂).add (hB.norm.const_mul M₁)
    simp only [norm_zero, zero_mul, mul_zero, add_zero] at this
    exact this
  have hconst := rg_wronskian_const o1 o1' o2 o2'
  have hbound : ∀ j : ℕ, ‖ltdCoeff Ly r ψ₁ x * ltdCoeff Ly r (rgDX ψ₂) x -
      ltdCoeff Ly r (rgDX ψ₁) x * ltdCoeff Ly r ψ₂ x‖ ≤
      ‖ltdCoeff Ly (r - j * N) ψ₁ x‖ * M₂ + M₁ * ‖ltdCoeff Ly (r - j * N) ψ₂ x‖ := by
    intro j
    rw [hconst x (x + j * Lx), rgCoeff_iter c₁ j r x, rgCoeff_iter c₂ j r x,
      rgCoeff_iter d₁ j r x, rgCoeff_iter d₂ j r x]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hM₂ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hM₁ _) (norm_nonneg _))
  have hle := ge_of_tendsto' hlim hbound
  exact norm_le_zero_iff.1 hle

private lemma wk_coeff_dependent (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    {ψ₁ ψ₂ : ℝ → ℝ → ℂ} (h₁ : IsTorusWeak m e B Lx Ly n ψ₁)
    (h₂ : IsTorusWeak m e B Lx Ly n ψ₂)
    (r : ℤ) {x₁ : ℝ} (hx₁ : ltdCoeff Ly r ψ₂ x₁ ≠ 0) (x : ℝ) :
    ltdCoeff Ly r ψ₁ x = ltdCoeff Ly r ψ₁ x₁ / ltdCoeff Ly r ψ₂ x₁ * ltdCoeff Ly r ψ₂ x := by
  obtain ⟨o1, o1'⟩ := wk_coeff_ode h₁ r
  obtain ⟨o2, o2'⟩ := wk_coeff_ode h₂ r
  exact rg_dependent (rgQ_continuous _ _ _ _ _ r) o1 o1' o2 o2'
    (wk_wronskian_zero hCharge hField hLx hLy hFlux h₁ h₂ r) hx₁ x

end Torus

/-! ## The weak state space and its dimension -/

section Space

variable {m e B Lx Ly : ℝ} {N n : ℕ}

/-- The coefficient-wise weak torus states of level `n`. -/
private def wkSpace (m e B Lx Ly : ℝ) (n : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | IsTorusWeak m e B Lx Ly n ψ}
  add_mem' {ψ φ} hψ hφ := by
    have oψ := fun k => wk_coeff_ode hψ k
    have oφ := fun k => wk_coeff_ode hφ k
    obtain ⟨h1, h3, h4, -⟩ := hψ
    obtain ⟨k1, k3, k4, -⟩ := hφ
    refine ⟨?_, ?_, ?_, fun k χ hχ hχc => ?_⟩
    · show ContDiff ℝ 1 (fun p : ℝ × ℝ => ψ p.1 p.2 + φ p.1 p.2)
      exact h1.add k1
    · rw [magneticTranslation_add, h3, k3]
    · rw [magneticTranslation_add, h4, k4]
    · have hadd : ltdCoeff Ly k (ψ + φ) = fun x => ltdCoeff Ly k ψ x + ltdCoeff Ly k φ x :=
        funext (ltdCoeff_add h1.continuous k1.continuous k)
      rw [hadd]
      exact wk_weak_of_classical (rgQ_continuous _ _ _ _ _ k)
        (fun x => ((oψ k).1 x).add ((oφ k).1 x))
        (fun x => (((oψ k).2 x).add ((oφ k).2 x)).congr_deriv
          (by simp only [Pi.add_apply]; ring)) hχ hχc
  zero_mem' := by
    have h0 : ∀ k x, ltdCoeff Ly k (0 : ℝ → ℝ → ℂ) x = 0 := fun k x => by simp [ltdCoeff]
    refine ⟨?_, ?_, ?_, fun k χ _ _ => by simp [h0]⟩
    · show ContDiff ℝ 1 (fun _ : ℝ × ℝ => (0 : ℂ))
      exact contDiff_const
    · funext x y; simp [magneticTranslation]
    · funext x y; simp [magneticTranslation]
  smul_mem' c {ψ} hψ := by
    have oψ := fun k => wk_coeff_ode hψ k
    obtain ⟨h1, h3, h4, -⟩ := hψ
    refine ⟨?_, ?_, ?_, fun k χ hχ hχc => ?_⟩
    · show ContDiff ℝ 1 (fun p : ℝ × ℝ => c * ψ p.1 p.2)
      exact contDiff_const.mul h1
    · rw [magneticTranslation_smul, h3]
    · rw [magneticTranslation_smul, h4]
    · have hsm : ltdCoeff Ly k (c • ψ) = fun x => c * ltdCoeff Ly k ψ x :=
        funext (ltdCoeff_smul c k)
      rw [hsm]
      exact wk_weak_of_classical (rgQ_continuous _ _ _ _ _ k)
        (fun x => ((oψ k).1 x).const_mul c)
        (fun x => (((oψ k).2 x).const_mul c).congr_deriv (by ring)) hχ hχc

/-- **Dimension bound** for the weak space (round 2's argument). -/
private lemma wkSpace_finite_le (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    FiniteDimensional ℂ (wkSpace m e B Lx Ly n) ∧
      Module.finrank ℂ (wkSpace m e B Lx Ly n) ≤ N := by
  have hN := flux_pos hCharge hField hLx hLy hFlux
  have hwit : ∀ r : Fin N, ∃ x₀ : ℝ, ∀ ψ ∈ wkSpace m e B Lx Ly n,
      ltdCoeff Ly (r : ℕ) ψ x₀ = 0 → ∀ x, ltdCoeff Ly (r : ℕ) ψ x = 0 := by
    intro r
    by_cases h : ∃ φ ∈ wkSpace m e B Lx Ly n, ∃ x₁, ltdCoeff Ly (r : ℕ) φ x₁ ≠ 0
    · obtain ⟨φ, hφ, x₁, hx₁⟩ := h
      refine ⟨x₁, fun ψ hψ h0 x => ?_⟩
      rw [wk_coeff_dependent hCharge hField hLx hLy hFlux hψ hφ _ hx₁ x, h0, zero_div,
        zero_mul]
    · push Not at h
      exact ⟨0, fun ψ hψ _ x => h ψ hψ x⟩
  choose x₀ hx₀ using hwit
  let Φ : wkSpace m e B Lx Ly n →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun ψ r => ltdCoeff Ly (r : ℕ) ψ.1 (x₀ r)
      map_add' := fun ψ φ => by
        funext r
        exact ltdCoeff_add ψ.2.1.continuous φ.2.1.continuous _ _
      map_smul' := fun c ψ => by
        funext r
        exact ltdCoeff_smul c _ _ }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ0
    obtain ⟨hψ, hTx, hTy, -⟩ := ψ.2
    have hr : ∀ r : ℕ, r < N → ∀ x, ltdCoeff Ly r ψ.1 x = 0 := fun r hr =>
      hx₀ ⟨r, hr⟩ ψ.1 ψ.2 (congrFun hψ0 ⟨r, hr⟩)
    have hall := rg_all_coeff_zero hN (cov_shift hLy hFlux hTx) hr
    apply Subtype.ext
    funext x t
    exact congrFun (ltd_eq_zero_of_coeff hLy (slice_continuous hψ.continuous x)
      (fun t => cov_period hTy x t) (fun k => hall k x)) t
  have : FiniteDimensional ℂ (wkSpace m e B Lx Ly n) := FiniteDimensional.of_injective Φ hinj
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank ℂ (wkSpace m e B Lx Ly n) ≤ Module.finrank ℂ (Fin N → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = N := Module.finrank_fin_fun ℂ

/-- The smooth level space lies in the weak one. -/
private lemma wk_smooth_le (hMass : 0 < m) (hLy : 0 < Ly) :
    landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n ≤
      wkSpace m e B Lx Ly n := by
  intro φ hφ
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hφ
  obtain ⟨hsm, hH⟩ := mem_landauLevelSpace.1 hlev
  have hTx : magneticTranslation 0 e B Lx 0 φ = φ := by simpa using hcov (Lx, 0) (by simp)
  have hTy : magneticTranslation 0 e B 0 Ly φ = φ := by simpa using hcov (0, Ly) (by simp)
  have hC2 : IsTorusC2 m e B Lx Ly n φ := ⟨landauLadder_contDiff_two hsm, hH, hTx, hTy⟩
  refine ⟨hC2.1.of_le (by norm_num), hTx, hTy, fun k χ hχ hχc => ?_⟩
  obtain ⟨o1, o2⟩ := rg_coeff_ode hMass hLy hC2 k
  exact wk_weak_of_classical (rgQ_continuous _ _ _ _ _ k) o1 o2 hχ hχc

private lemma wk_space_eq (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n =
      wkSpace m e B Lx Ly n := by
  obtain ⟨hfin, hle⟩ := wkSpace_finite_le (n := n) (m := m) hCharge hField hLx hLy hFlux
  exact Submodule.eq_of_le_of_finrank_le (wk_smooth_le hMass hLy)
    (by rw [landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n]; exact hle)

end Space

/-- **Coefficient-wise weak torus eigenfunctions are smooth Landau states.** For
`m, e, B, Lx, Ly > 0` and integer flux `e B Lx Ly = 2π ħ N`, let `ψ` be `C¹` on `ℝ²` with
`T_(Lx,0) ψ = ψ` and `T_(0,Ly) ψ = ψ` (Landau gauge), and suppose every `y`-Fourier coefficient
`c_k(x) = ∫₀^{Ly} e^{−i (2πk/Ly) t} ψ(x, t) dt` solves the Weber equation
`c_k'' = ((ħ·2πk/Ly − e B x)² − 2 m ħ ω_c (n + 1/2))/ħ² · c_k` against every real `C^∞` test
function with compact support. Then `ψ` lies in round 1's smooth level space of level `n`. -/
theorem landau_torus_weak_coeff_mem {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (hweak : ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
          ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t =
        ∫ x, (φ x : ℂ) *
          (((((ℏ : ℝ) : ℂ) * ((2 * π * k / Ly : ℝ) : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 -
              2 * (m : ℂ) * (landauLevel m e B n : ℂ)) / ((ℏ : ℝ) : ℂ) ^ 2 *
            ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t)) :
    ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n := by
  rw [wk_space_eq hMass hCharge hField hLx hLy hFlux n]
  exact ⟨hψ, hTx, hTy, hweak⟩

/-- **Every coefficient-wise weak Landau level on the flux-`N` torus has `N` states.** The span
of the `C¹` magnetic-periodic functions whose `y`-coefficients solve the level-`n` Weber equation
weakly (which is already their set) has dimension `N`. -/
theorem landau_torus_weak_coeff_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ | ContDiff ℝ 1 (Function.uncurry ψ) ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
      ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
            ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t =
          ∫ x, (φ x : ℂ) *
            (((((ℏ : ℝ) : ℂ) * ((2 * π * k / Ly : ℝ) : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 -
                2 * (m : ℂ) * (landauLevel m e B n : ℂ)) / ((ℏ : ℝ) : ℂ) ^ 2 *
              ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t)}) = N := by
  have hspan : Submodule.span ℂ {ψ : ℝ → ℝ → ℂ | ContDiff ℝ 1 (Function.uncurry ψ) ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
      ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
            ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t =
          ∫ x, (φ x : ℂ) *
            (((((ℏ : ℝ) : ℂ) * ((2 * π * k / Ly : ℝ) : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 -
                2 * (m : ℂ) * (landauLevel m e B n : ℂ)) / ((ℏ : ℝ) : ℂ) ^ 2 *
              ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t)} =
      wkSpace m e B Lx Ly n :=
    Submodule.span_eq (wkSpace m e B Lx Ly n)
  rw [hspan, ← wk_space_eq hMass hCharge hField hLx hLy hFlux n]
  exact landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n

end Coelestis.AdvancedQuantum
