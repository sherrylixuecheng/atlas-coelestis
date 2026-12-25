import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# PP-10 · Smooth magnetic-torus functions and the lowest Landau level (shared)

Shared, fully proved definitions and lemmas for PP-10 (axial anomaly, torus index), imported by
both `Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`/`AxialAnomalyTorusDirac` and their
`CoelestisStatements` twins.

They live here because contract definitions of PP-10 carry their proofs: `torusSmooth_le`,
`landauLower_mem_smooth` and `landauRaise_mem_smooth` inside `smoothLower`/`smoothRaise`, and
`lllState_mem`, `lllState_lower` and `mem_torusLLL_iff` inside `lllBasisVec`; the frame
`torusLLLFrame` (`AxialAnomalyTorusLandauBasis`) embeds `exists_torusLLLFrame`, whose proof uses
`smoothLower_ker_finrank` and `lllBasisVec_linearIndependent`. The comparator compares such
embedded proofs constant by constant, so they and their proof closure must be one copy on both
sides. Names, statements and definitions are unchanged from the reviewed statement files.

Contents (setting and assumptions as in `AxialAnomalyTorusLLL` and `AxialAnomalyTorusDirac`):

* Partial derivatives through the Fréchet derivative; the space `torusSpace K Lₓ L_y` of `C¹`
  functions with the magnetic boundary conditions; the lowering operator `a = ∂ₓ + i∂_y + Kx`
  and its kernel `torusLLL`.
* Fourier coefficients in `y` of kernel elements (Gaussian form, magnetic shift) and the
  injective coefficient map; the theta states `lllState`, their smoothness, membership in
  `torusSpace`, annihilation by `a`, and linear independence (`lllBasisVec`).
* The raising operator, the space `torusSmooth` of smooth magnetic-torus functions, the
  ladder operators on it, and `dim ker a = N` on `torusSmooth`; the spinor type `TorusSpinor`.

Proof sketch: as in the source files (Fourier reduction and integration by parts in `y`; Jacobi
theta function for the states; eigenvalues of the magnetic translation for independence).

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

/-! ## From `AxialAnomalyTorusLLL` -/

section

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory intervalIntegral

noncomputable section

/-! ## Partial derivatives -/

/-- `∂ₓψ` of a function of `(x, y)`, through the Fréchet derivative of the uncurried map. -/
def partialX (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0)

/-- `∂_yψ` of a function of `(x, y)`. -/
def partialY (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1)

/-- `∂ₓψ` is the derivative along the `x`-line where `ψ` is differentiable. -/
theorem hasDerivAt_partialX {ψ : ℝ → ℝ → ℂ} {x y : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    HasDerivAt (fun x' => ψ x' y) (partialX ψ x y) x := by
  have hpath : HasDerivAt (fun x' : ℝ => (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hψ.hasFDerivAt.comp_hasDerivAt x hpath

/-- `∂_yψ` is the derivative along the `y`-line where `ψ` is differentiable. -/
theorem hasDerivAt_partialY {ψ : ℝ → ℝ → ℂ} {x y : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    HasDerivAt (fun y' => ψ x y') (partialY ψ x y) y := by
  have hpath : HasDerivAt (fun y' : ℝ => (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hψ.hasFDerivAt.comp_hasDerivAt y hpath

/-- `∂ₓψ` is continuous for `C¹` functions. -/
theorem continuous_partialX {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (partialX ψ)) :=
  (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `∂_yψ` is continuous for `C¹` functions. -/
theorem continuous_partialY {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (partialY ψ)) :=
  (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ## The torus space and the lowering operator -/

/-- Wave functions on the torus `Lₓ × L_y` in a constant field `K = eB`, Landau gauge
`A = (0, Bx)`: continuously differentiable, periodic in `y`, and quasi-periodic in `x` with
the magnetic phase, `ψ(x + Lₓ, y) = e^{iKLₓy} ψ(x, y)`. -/
def torusSpace (K Lx Ly : ℝ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ 1 (Function.uncurry ψ) ∧ (∀ x y, ψ x (y + Ly) = ψ x y) ∧
    ∀ x y, ψ (x + Lx) y = cexp (↑(K * Lx * y) * I) * ψ x y}
  add_mem' := by
    rintro ψ φ ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨?_, fun x y => ?_, fun x y => ?_⟩
    · exact (h1.add g1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => ψ p.1 p.2 + φ p.1 p.2))
    · simp only [Pi.add_apply, h2, g2]
    · simp only [Pi.add_apply, h3, g3]; ring
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c ψ ⟨h1, h2, h3⟩
    refine ⟨?_, fun x y => ?_, fun x y => ?_⟩
    · exact (contDiff_const.mul h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => c * ψ p.1 p.2))
    · simp only [Pi.smul_apply, h2]
    · simp only [Pi.smul_apply, h3, smul_eq_mul]; ring

/-- The lowering operator `a = ∂ₓ + i∂_y + Kx` (Landau gauge, `K = eB`); its kernel is the
lowest Landau level. -/
def landauLower (K : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  partialX ψ x y + I * partialY ψ x y + ↑(K * x) * ψ x y

/-- `a` as a linear map on the torus space. -/
def torusLower (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) where
  toFun ψ := landauLower K ψ.1
  map_add' ψ φ := by
    have hψ := ψ.2.1.differentiable one_ne_zero
    have hφ := φ.2.1.differentiable one_ne_zero
    have hu : Function.uncurry (ψ.1 + φ.1) = Function.uncurry ψ.1 + Function.uncurry φ.1 := rfl
    funext x y
    show landauLower K (ψ.1 + φ.1) x y = landauLower K ψ.1 x y + landauLower K φ.1 x y
    simp only [landauLower, partialX, partialY, hu, fderiv_add (hψ (x, y)) (hφ (x, y)),
      FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    have hψ := ψ.2.1.differentiable one_ne_zero
    have hu : Function.uncurry (c • ψ.1) = c • Function.uncurry ψ.1 := rfl
    funext x y
    show landauLower K (c • ψ.1) x y = c * landauLower K ψ.1 x y
    simp only [landauLower, partialX, partialY, hu, fderiv_const_smul (hψ (x, y)) c,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-! ## Fourier modes in `y` -/

/-- The allowed `y`-momenta `k_n = 2πn/L_y`. -/
def kMode (Ly : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / Ly

/-- The plane wave `e^{−ikt}`. -/
def phase (k t : ℝ) : ℂ := cexp (↑(-(k * t)) * I)

/-- Fourier coefficient of `ψ(x, ·)`: `c_n(x) = ∫₀^{L_y} e^{−ik_n t} ψ(x, t) dt`. -/
def modeCoeff (Ly : ℝ) (ψ : ℝ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * ψ x t

/-- The plane-wave phase `t ↦ e^{−ikt}` is continuous. -/
theorem continuous_phase (k : ℝ) : Continuous (phase k) := by
  unfold phase; fun_prop

/-- Fourier uniqueness: a continuous `L`-periodic function with vanishing coefficients is zero. -/
theorem periodic_eq_zero_of_coeff {L : ℝ} (hL : 0 < L) (g : ℝ → ℂ) (hg : Continuous g)
    (hper : ∀ t, g (t + L) = g t)
    (hc : ∀ n : ℤ, ∫ t in (0 : ℝ)..L, cexp (↑(-(kMode L n * t)) * I) * g t = 0) (t : ℝ) :
    g t = 0 := by
  have : Fact (0 < L) := ⟨hL⟩
  have h0 : g 0 = g (0 + L) := by rw [hper 0]
  let F : C(AddCircle L, ℂ) := ⟨AddCircle.liftIco L 0 g,
    AddCircle.liftIco_continuous h0 hg.continuousOn⟩
  have hcoef : ∀ n, AddCircle.fourierCoeff F n = 0 := by
    intro n
    change AddCircle.fourierCoeff (AddCircle.liftIco L 0 g) n = 0
    rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
    have hI : ∫ x in (0 : ℝ)..0 + L, AddCircle.fourier (-n) (x : AddCircle (0 + L - 0)) • g x =
        ∫ t in (0 : ℝ)..L, cexp (↑(-(kMode L n * t)) * I) * g t := by
      rw [zero_add]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [AddCircle.fourier_coe_apply, smul_eq_mul, kMode]
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      congr 2
      push_cast
      field_simp
      ring
    rw [hI, hc n, smul_zero]
  have hcoef' : AddCircle.fourierCoeff (⇑F) = 0 := funext hcoef
  have hsum := AddCircle.hasSum_fourier_series_of_summable (f := F)
    (by rw [hcoef']; exact summable_zero)
  have hzero : (fun i => AddCircle.fourierCoeff (⇑F) i • AddCircle.fourier (T := L) i) =
      (0 : ℤ → C(AddCircle L, ℂ)) := by
    funext i; rw [hcoef i, zero_smul]; rfl
  rw [hzero] at hsum
  have hF : F = 0 := (hasSum_zero.unique hsum).symm
  have hPer : Function.Periodic g L := hper
  have hmem := toIcoMod_mem_Ico hL 0 t
  have hval : g (toIcoMod hL 0 t) = F ((toIcoMod hL 0 t : ℝ) : AddCircle L) :=
    (AddCircle.liftIco_coe_apply hmem).symm
  rw [hF, zero_apply] at hval
  rw [← hval, toIcoMod, hPer.sub_zsmul_eq]

/-! ## Each Fourier mode of a lowest-Landau-level state is a Gaussian -/

section ModeAnalysis

variable {K Lx Ly : ℝ}

/-- A `C¹` function of `(x, y)` is continuous in `y` at fixed `x`. -/
theorem continuous_slice {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (x : ℝ) : Continuous fun t => ψ x t :=
  hψ.continuous.comp (continuous_const.prodMk continuous_id)

private lemma phase_hasDerivAt (k t : ℝ) :
    HasDerivAt (phase k) (phase k t * (↑(-k) * I)) t := by
  unfold phase
  have h : HasDerivAt (fun t : ℝ => (↑(-(k * t)) * I : ℂ)) (↑(-k) * I) t := by
    have h1 := ((hasDerivAt_id t).const_mul k).neg.ofReal_comp
    simpa using h1.mul_const I
  exact h.cexp

private lemma phase_period (Ly : ℝ) (hLy : Ly ≠ 0) (n : ℤ) :
    phase (kMode Ly n) Ly = 1 := by
  unfold phase
  have h : (↑(-(kMode Ly n * Ly)) * I : ℂ) = ↑(-n) * (2 * ↑Real.pi * I) := by
    simp only [kMode]
    push_cast
    field_simp
  rw [h]
  exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (-n)

/-- Integration by parts in `y` on a period. -/
theorem mode_ibp {Ly : ℝ} (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 1 (Function.uncurry ψ)) (hper : ∀ x y, ψ x (y + Ly) = ψ x y) (n : ℤ)
    (x : ℝ) :
    ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * partialY ψ x t =
      (I * ↑(kMode Ly n)) * modeCoeff Ly ψ n x := by
  have hD : Differentiable ℝ (Function.uncurry ψ) := hC.differentiable one_ne_zero
  have hPy := continuous_partialY hC
  have he : Continuous (phase (kMode Ly n)) := continuous_phase _
  have hu : ∀ t ∈ Set.uIcc 0 Ly, HasDerivAt (phase (kMode Ly n))
      (phase (kMode Ly n) t * (↑(-kMode Ly n) * I)) t := fun t _ => phase_hasDerivAt _ t
  have hv : ∀ t ∈ Set.uIcc 0 Ly, HasDerivAt (fun t => ψ x t) (partialY ψ x t) t :=
    fun t _ => hasDerivAt_partialY (hD (x, t))
  have hu' : IntervalIntegrable (fun t => phase (kMode Ly n) t * (↑(-kMode Ly n) * I))
      volume 0 Ly := (he.mul continuous_const).intervalIntegrable _ _
  have hv' : IntervalIntegrable (partialY ψ x) volume 0 Ly :=
    (hPy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
  have hb : phase (kMode Ly n) Ly * ψ x Ly - phase (kMode Ly n) 0 * ψ x 0 = 0 := by
    have h1 : phase (kMode Ly n) Ly = 1 := phase_period Ly hLy.ne' n
    have h2 : ψ x Ly = ψ x 0 := by simpa using hper x 0
    rw [h1, h2]; simp [phase]
  rw [hb, zero_sub, modeCoeff]
  have : ∀ t, phase (kMode Ly n) t * (↑(-kMode Ly n) * I) * ψ x t =
      (-(I * ↑(kMode Ly n))) * (phase (kMode Ly n) t * ψ x t) := by
    intro t; push_cast; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Mode equation: for `ψ` in the torus space with `aψ = 0`, the Fourier coefficient obeys
`c_n'(x) = (k_n − Kx) c_n(x)`. -/
theorem modeCoeff_hasDerivAt (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly)
    (hker : ∀ x y, landauLower K ψ x y = 0) (n : ℤ) (x : ℝ) :
    HasDerivAt (modeCoeff Ly ψ n) ((↑(kMode Ly n) - ↑(K * x)) * modeCoeff Ly ψ n x) x := by
  obtain ⟨hC, hper, -⟩ := hψ
  have hD : Differentiable ℝ (Function.uncurry ψ) := hC.differentiable one_ne_zero
  have hPx := continuous_partialX hC
  have hPy := continuous_partialY hC
  have he : Continuous (phase (kMode Ly n)) := continuous_phase _
  -- Leibniz rule
  obtain ⟨C, hCb⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := Ly)))
    |>.exists_bound_of_continuousOn hPx.continuousOn
  have hLeib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun x t => phase (kMode Ly n) t * ψ x t)
    (F' := fun x t => phase (kMode Ly n) t * partialX ψ x t)
    (x₀ := x) (bound := fun _ => C) (a := 0) (b := Ly) (s := Metric.ball x 1)
    (Metric.ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun x' => (he.mul (continuous_slice hC x')).aestronglyMeasurable)
    ((he.mul (continuous_slice hC x)).intervalIntegrable _ _)
    ((he.mul (hPx.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (ae_of_all _ fun t ht x' hx' => by
      rw [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine hCb (x', t) ⟨Metric.ball_subset_closedBall hx', ?_⟩
      rw [Set.uIoc_of_le hLy.le] at ht
      exact Set.Ioc_subset_Icc_self ht)
    intervalIntegrable_const
    (ae_of_all _ fun t _ x' _ =>
      (hasDerivAt_partialX (hD (x', t))).const_mul (phase (kMode Ly n) t))
  have hIBP := mode_ibp hLy hC hper n x
  -- combine
  have hPx_eq : ∀ t, partialX ψ x t = -(I * partialY ψ x t) - ↑(K * x) * ψ x t := by
    intro t
    have := hker x t
    simp only [landauLower] at this
    linear_combination this
  have hderiv : ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * partialX ψ x t =
      (↑(kMode Ly n) - ↑(K * x)) * modeCoeff Ly ψ n x := by
    have : ∀ t, phase (kMode Ly n) t * partialX ψ x t =
        (-I) * (phase (kMode Ly n) t * partialY ψ x t) -
          ↑(K * x) * (phase (kMode Ly n) t * ψ x t) := by
      intro t; rw [hPx_eq]; ring
    simp_rw [this]
    have i1 : IntervalIntegrable (fun t => -I * (phase (kMode Ly n) t * partialY ψ x t))
        volume 0 Ly :=
      ((he.mul (hPy.comp (continuous_const.prodMk continuous_id))).const_mul _).intervalIntegrable
        _ _
    have i2 : IntervalIntegrable (fun t => ↑(K * x) * (phase (kMode Ly n) t * ψ x t))
        volume 0 Ly := ((he.mul (continuous_slice hC x)).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIBP]
    rw [show (∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * ψ x t) = modeCoeff Ly ψ n x from rfl]
    have hI2 : I * I = -1 := I_mul_I
    linear_combination (-(↑(kMode Ly n) * modeCoeff Ly ψ n x)) * hI2
  have h := hLeib.2
  rw [hderiv] at h
  exact h

/-- The Gaussian exponent `kx − Kx²/2`. -/
def gaussExponent (k K x : ℝ) : ℝ := k * x - K * x ^ 2 / 2

/-- Derivative of the Gaussian exponent: `d/dx (kx − Kx²/2) = k − Kx`. -/
theorem gaussExponent_hasDerivAt (k K x : ℝ) :
    HasDerivAt (gaussExponent k K) (k - K * x) x := by
  have := ((hasDerivAt_id x).const_mul k).sub (((hasDerivAt_pow 2 x).const_mul K).div_const 2)
  convert this using 1
  · funext y; simp [gaussExponent]
  · simp; ring

/-- Each Fourier mode of a lowest-Landau-level state is a Gaussian:
`c_n(x) = c_n(0) e^{k_n x − Kx²/2}`. -/
theorem modeCoeff_gaussian (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly)
    (hker : ∀ x y, landauLower K ψ x y = 0) (n : ℤ) (x : ℝ) :
    modeCoeff Ly ψ n x =
      modeCoeff Ly ψ n 0 * cexp (gaussExponent (kMode Ly n) K x : ℂ) := by
  let h : ℝ → ℂ := fun x => modeCoeff Ly ψ n x * cexp (-(gaussExponent (kMode Ly n) K x : ℂ))
  have hd : ∀ x, HasDerivAt h 0 x := by
    intro x
    have hE := (gaussExponent_hasDerivAt (kMode Ly n) K x).ofReal_comp.neg.cexp
    have := (modeCoeff_hasDerivAt hLy hψ hker n x).mul hE
    convert this using 1
    push_cast
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) x 0
  have h0 : gaussExponent (kMode Ly n) K 0 = 0 := by simp [gaussExponent]
  simp only [h, h0, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
  have hinv : cexp (-(gaussExponent (kMode Ly n) K x : ℂ)) *
      cexp (gaussExponent (kMode Ly n) K x : ℂ) = 1 := by
    rw [← Complex.exp_add]; simp
  calc modeCoeff Ly ψ n x
      = modeCoeff Ly ψ n x * cexp (-(gaussExponent (kMode Ly n) K x : ℂ)) *
          cexp (gaussExponent (kMode Ly n) K x : ℂ) := by rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [hconst]

/-- Magnetic boundary condition on the modes: `c_n(x + Lₓ) = c_{n−N}(x)`. -/
theorem modeCoeff_shift (hLy : 0 < Ly) (N : ℕ) (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) (n : ℤ) (x : ℝ) :
    modeCoeff Ly ψ n (x + Lx) = modeCoeff Ly ψ (n - N) x := by
  have hKL : K * Lx = 2 * Real.pi * N / Ly := by
    field_simp; linarith [hFlux]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [phase]
  rw [hψ.2.2, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have : -(kMode Ly n * t) + K * Lx * t = -(kMode Ly (n - N) * t) := by
    rw [hKL]; simp only [kMode]; push_cast; field_simp; ring
  rw [← this]; push_cast; ring

end ModeAnalysis

/-! ## Upper bound: `dim ker a ≤ N` -/

section Kernel

variable {K Lx Ly : ℝ}

/-- The lowest Landau level on the torus: the kernel of `a` in the torus space. -/
abbrev torusLLL (K Lx Ly : ℝ) : Submodule ℂ (torusSpace K Lx Ly) :=
  LinearMap.ker (torusLower K Lx Ly)

/-- Membership in the lowest Landau level: `aψ = 0` pointwise. -/
theorem mem_torusLLL_iff (ψ : torusSpace K Lx Ly) :
    ψ ∈ torusLLL K Lx Ly ↔ ∀ x y, landauLower K ψ.1 x y = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x y; exact congrFun (congrFun h x) y
  · intro h; funext x y; exact h x y

/-- The first `N` Fourier coefficients at `x = 0`, as a linear map on the lowest Landau
level. -/
def lllCoeffMap (K Lx Ly : ℝ) (N : ℕ) : torusLLL K Lx Ly →ₗ[ℂ] (Fin N → ℂ) where
  toFun ψ j := modeCoeff Ly ψ.1.1 j 0
  map_add' ψ φ := by
    funext j
    have hψ := continuous_slice ψ.1.2.1 0
    have hφ := continuous_slice φ.1.2.1 0
    simp only [modeCoeff, Submodule.coe_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add (((continuous_phase _).mul hψ).intervalIntegrable _ _)
      (((continuous_phase _).mul hφ).intervalIntegrable _ _)
  map_smul' c ψ := by
    funext j
    simp only [modeCoeff, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring

/-- A lowest-Landau-level state is determined by its first `N` Fourier coefficients at
`x = 0`: each mode is a Gaussian, the magnetic boundary condition links mode `n` to mode
`n − N`, and a continuous periodic function with vanishing Fourier coefficients is zero. -/
theorem lllCoeffMap_injective (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : Function.Injective (lllCoeffMap K Lx Ly N) := by
  refine (injective_iff_map_eq_zero _).mpr fun ψ hψ0 => ?_
  have hker := (mem_torusLLL_iff ψ.1).mp ψ.2
  have hmem := ψ.1.2
  have hj : ∀ j : Fin N, modeCoeff Ly ψ.1.1 j 0 = 0 := fun j => congrFun hψ0 j
  have hstep : ∀ n : ℤ, modeCoeff Ly ψ.1.1 n 0 = 0 ↔ modeCoeff Ly ψ.1.1 (n - N) 0 = 0 := by
    intro n
    have h1 := modeCoeff_shift hLy N hFlux hmem n 0
    rw [zero_add, modeCoeff_gaussian hLy hmem hker n Lx] at h1
    rw [← h1]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hall : ∀ n : ℤ, modeCoeff Ly ψ.1.1 n 0 = 0 := by
    intro n
    have hrem : ∀ q : ℤ, modeCoeff Ly ψ.1.1 (n % N + N * q) 0 = 0 := by
      intro q
      induction q with
      | zero =>
        have hnn : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n hN0
        have hlt : (n % (N : ℤ)).toNat < N := by
          have := Int.emod_lt_of_pos n (by exact_mod_cast hN : (0 : ℤ) < N)
          omega
        have := hj ⟨(n % (N : ℤ)).toNat, hlt⟩
        simp only [Int.toNat_of_nonneg hnn] at this
        simpa using this
      | succ i ih =>
        apply (hstep _).mpr
        convert ih using 2
        ring
      | pred i ih =>
        have := (hstep _).mp ih
        convert this using 2
        ring
    have := hrem (n / N)
    rwa [Int.emod_add_mul_ediv] at this
  have hcoef : ∀ n x, modeCoeff Ly ψ.1.1 n x = 0 := fun n x => by
    rw [modeCoeff_gaussian hLy hmem hker n x, hall n, zero_mul]
  have hf : ∀ x t, ψ.1.1 x t = 0 := fun x t =>
    periodic_eq_zero_of_coeff hLy (ψ.1.1 x) (continuous_slice hmem.1 x)
      (fun t => hmem.2.1 x t) (fun n => hcoef n x) t
  apply Subtype.ext
  apply Subtype.ext
  funext x t
  exact hf x t

end Kernel

/-! ## Lower bound: the theta-function guiding-centre states -/

section Theta

/-- Gaussian guiding-centre mode `e^{k_n w − k_n²/(2K)}`, `w = x + iy`. -/
def thetaTerm (K Ly : ℝ) (n : ℤ) (w : ℂ) : ℂ :=
  cexp (↑(kMode Ly n) * w - ↑(kMode Ly n) ^ 2 / (2 * ↑K))

/-- The theta function `f_j(w) = Σ_m e^{k_n w − k_n²/(2K)}`, `n = j + mN`. -/
@[irreducible] def lllTheta (K Ly : ℝ) (N : ℕ) (j : ℤ) (w : ℂ) : ℂ :=
  ∑' m : ℤ, thetaTerm K Ly (j + m * N) w

/-- Guiding-centre states `φ_j(x, y) = e^{−Kx²/2} f_j(x + iy)
= Σ_m e^{i k_n y − K(x − k_n/K)²/2}` (`n = j + mN`). -/
def lllState (K Ly : ℝ) (N : ℕ) (j : ℤ) (x y : ℝ) : ℂ :=
  cexp (-(↑K * ↑x ^ 2 / 2)) * lllTheta K Ly N j (↑x + ↑y * I)

/-- Modular parameter `τ = i k_N² / (2πK)` of the theta function. -/
def lllTau (K Ly : ℝ) (N : ℕ) : ℂ := I * ((kMode Ly N ^ 2 / (2 * Real.pi * K) : ℝ) : ℂ)

/-- Theta argument `z_j(w) = −i k_N (w − k_j/K) / (2π)`. -/
def lllZ (K Ly : ℝ) (N : ℕ) (j : ℤ) (w : ℂ) : ℂ :=
  -I * ↑(kMode Ly N) * (w - ↑(kMode Ly j) / ↑K) / (2 * ↑Real.pi)

variable {K Lx Ly : ℝ}

private lemma kMode_add (Ly : ℝ) (j m : ℤ) (N : ℕ) :
    kMode Ly (j + m * N) = kMode Ly j + m * kMode Ly N := by
  simp only [kMode]; push_cast; ring

private lemma thetaTerm_eq (hK : K ≠ 0) (N : ℕ) (j m : ℤ) (w : ℂ) :
    thetaTerm K Ly (j + m * N) w =
      thetaTerm K Ly j w * jacobiTheta₂_term m (lllZ K Ly N j w) (lllTau K Ly N) := by
  rw [thetaTerm, thetaTerm, jacobiTheta₂_term, ← Complex.exp_add, kMode_add]
  congr 1
  simp only [lllZ, lllTau]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma lllTau_im_pos (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) :
    0 < (lllTau K Ly N).im := by
  have hk : 0 < kMode Ly N := by
    simp only [kMode]; have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  simp only [lllTau, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
  positivity

private lemma lllTheta_eq (hK : K ≠ 0) (N : ℕ) (j : ℤ) (w : ℂ) :
    lllTheta K Ly N j w = thetaTerm K Ly j w * jacobiTheta₂ (lllZ K Ly N j w) (lllTau K Ly N) := by
  simp only [lllTheta, jacobiTheta₂, thetaTerm_eq hK]
  exact tsum_mul_left

/-- The theta functions are entire. -/
theorem lllTheta_differentiable (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (j : ℤ) :
    Differentiable ℂ (lllTheta K Ly N j) := by
  have hτ := lllTau_im_pos hK hLy N hN
  have he : lllTheta K Ly N j = fun w =>
      thetaTerm K Ly j w * jacobiTheta₂ (lllZ K Ly N j w) (lllTau K Ly N) :=
    funext (lllTheta_eq hK.ne' N j)
  rw [he]
  intro w
  have h1 : DifferentiableAt ℂ (thetaTerm K Ly j) w := by unfold thetaTerm; fun_prop
  have h2 : DifferentiableAt ℂ (lllZ K Ly N j) w := by unfold lllZ; fun_prop
  exact h1.mul ((differentiableAt_jacobiTheta₂_fst _ hτ).comp w h2)

/-- The guiding-centre states are smooth (`C^n` for every `n`). -/
theorem lllState_contDiff (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (j : ℤ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (Function.uncurry (lllState K Ly N j)) := by
  have hf : ContDiff ℝ n (lllTheta K Ly N j) :=
    ((lllTheta_differentiable hK hLy N hN j).contDiff (n := n)).restrict_scalars ℝ
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp contDiff_snd
  have haff : ContDiff ℝ n (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) :=
    h1.add (h2.mul contDiff_const)
  have hce : ContDiff ℝ n Complex.exp := Complex.contDiff_exp
  have hexp : ContDiff ℝ n (fun p : ℝ × ℝ => cexp (-(↑K * (p.1 : ℂ) ^ 2 / 2))) :=
    hce.comp
      ((contDiff_const.mul (h1.pow 2)).div_const 2).neg
  exact hexp.mul (hf.comp haff)

private lemma thetaTerm_add_I (hLy : Ly ≠ 0) (n : ℤ) (w : ℂ) :
    thetaTerm K Ly n (w + ↑Ly * I) = thetaTerm K Ly n w := by
  unfold thetaTerm
  have hLc : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.mpr hLy
  have : ↑(kMode Ly n) * (w + ↑Ly * I) - ↑(kMode Ly n) ^ 2 / (2 * ↑K) =
      (↑(kMode Ly n) * w - ↑(kMode Ly n) ^ 2 / (2 * ↑K)) + ↑n * (2 * ↑Real.pi * I) := by
    simp only [kMode]; push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma thetaTerm_add_Lx (hK : K ≠ 0) (N : ℕ) (hKL : K * Lx = kMode Ly N) (n : ℤ)
    (w : ℂ) :
    thetaTerm K Ly n (w + ↑Lx) =
      cexp (((K * Lx : ℝ) : ℂ) * w + ((K * Lx ^ 2 / 2 : ℝ) : ℂ)) * thetaTerm K Ly (n - N) w := by
  unfold thetaTerm
  rw [← Complex.exp_add]
  congr 1
  have hk : kMode Ly (n - N) = kMode Ly n - kMode Ly N := by simp only [kMode]; push_cast; ring
  have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK
  rw [hk, ← hKL]
  push_cast
  field_simp
  ring

/-- The guiding-centre states satisfy the magnetic boundary conditions. -/
theorem lllState_mem (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (j : ℤ) :
    lllState K Ly N j ∈ torusSpace K Lx Ly := by
  have hKL : K * Lx = kMode Ly N := by
    simp only [kMode]; push_cast; field_simp; linarith [hFlux]
  refine ⟨lllState_contDiff hK hLy N hN j, fun x y => ?_, fun x y => ?_⟩
  · unfold lllState lllTheta
    have hw : (↑x + ↑(y + Ly) * I : ℂ) = (↑x + ↑y * I) + ↑Ly * I := by push_cast; ring
    rw [hw]
    simp_rw [thetaTerm_add_I hLy.ne']
  · unfold lllState lllTheta
    have hw : (↑(x + Lx) + ↑y * I : ℂ) = (↑x + ↑y * I) + ↑Lx := by push_cast; ring
    rw [hw]
    simp_rw [thetaTerm_add_Lx hK.ne' N hKL]
    rw [tsum_mul_left]
    have hre := (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun m : ℤ => thetaTerm K Ly (j + m * N) (↑x + ↑y * I))
    have hidx : ∀ m : ℤ, (j + m * N - N : ℤ) = j + (Equiv.subRight (1 : ℤ) m) * N := by
      intro m; simp only [Equiv.subRight_apply]; ring
    simp_rw [hidx, hre]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

private lemma gauss_hasDerivAt (K x : ℝ) :
    HasDerivAt (fun x' : ℝ => cexp (-((K : ℂ) * (x' : ℂ) ^ 2 / 2)))
      (cexp (-((K : ℂ) * (x : ℂ) ^ 2 / 2)) * (-((K : ℂ) * (x : ℂ)))) x := by
  have hp : HasDerivAt (fun t : ℂ => -((K : ℂ) * t ^ 2 / 2)) (-((K : ℂ) * (x : ℂ))) (x : ℂ) := by
    have h := ((hasDerivAt_pow 2 (x : ℂ)).const_mul (K : ℂ)).div_const 2
    have h2 := h.neg
    convert h2 using 1
    simp only [Nat.cast_ofNat]; ring
  have h3 := HasDerivAt.cexp hp
  exact h3.comp_ofReal

/-- The guiding-centre states lie in the lowest Landau level: `aφ_j = 0`. -/
theorem lllState_lower (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (j : ℤ) (x y : ℝ) :
    landauLower K (lllState K Ly N j) x y = 0 := by
  have hf := lllTheta_differentiable hK hLy N hN j
  have hC : ContDiff ℝ 1 (Function.uncurry (lllState K Ly N j)) :=
    lllState_contDiff hK hLy N hN j
  have hD0 := hC.differentiable one_ne_zero
  have hD := hD0 (x, y)
  have hcx : HasDerivAt (fun t : ℂ => lllTheta K Ly N j (t + (y : ℂ) * I))
      (deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I)) (x : ℂ) :=
    HasDerivAt.comp_add_const (x : ℂ) ((y : ℂ) * I) (hf ((x : ℂ) + (y : ℂ) * I)).hasDerivAt
  have hθx : HasDerivAt (fun x' : ℝ => lllTheta K Ly N j ((x' : ℂ) + (y : ℂ) * I))
      (deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I)) x := hcx.comp_ofReal
  have hin : HasDerivAt (fun t : ℂ => (x : ℂ) + t * I) I (y : ℂ) := by
    simpa using (hasDerivAt_mul_const I (x := (y : ℂ))).const_add (x : ℂ)
  have hcy : HasDerivAt (fun t : ℂ => lllTheta K Ly N j (↑x + t * I))
      (deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I) * I) (y : ℂ) :=
    HasDerivAt.comp (h := fun t : ℂ => (x : ℂ) + t * I) (y : ℂ)
      (hf ((x : ℂ) + (y : ℂ) * I)).hasDerivAt hin
  have hθy : HasDerivAt (fun y' : ℝ => lllTheta K Ly N j ((x : ℂ) + (y' : ℂ) * I))
      (deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I) * I) y := hcy.comp_ofReal
  have hX : partialX (lllState K Ly N j) x y =
      cexp (-((K : ℂ) * (x : ℂ) ^ 2 / 2)) * (-((K : ℂ) * (x : ℂ))) *
        lllTheta K Ly N j ((x : ℂ) + (y : ℂ) * I) +
        cexp (-((K : ℂ) * (x : ℂ) ^ 2 / 2)) * deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I) :=
    (hasDerivAt_partialX hD).unique ((gauss_hasDerivAt K x).mul hθx)
  have hY : partialY (lllState K Ly N j) x y =
      cexp (-((K : ℂ) * (x : ℂ) ^ 2 / 2)) *
        (deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I) * I) :=
    (hasDerivAt_partialY hD).unique (hθy.const_mul _)
  rw [landauLower, hX, hY]
  simp only [lllState]
  push_cast
  linear_combination (cexp (-((K : ℂ) * (x : ℂ) ^ 2 / 2)) *
    deriv (lllTheta K Ly N j) ((x : ℂ) + (y : ℂ) * I)) * I_sq

end Theta

/-! ## Independence and the dimension count -/

section Dimension

variable {K Lx Ly : ℝ}

/-- Translation by `L_y/N` in `y`, a linear operator on all functions of `(x, y)`. -/
def yShift (Ly : ℝ) (N : ℕ) : Module.End ℂ (ℝ → ℝ → ℂ) where
  toFun ψ x y := ψ x (y + Ly / N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma thetaTerm_shift (hLy : Ly ≠ 0) (N : ℕ) (hN : N ≠ 0) (j : ℕ) (m : ℤ) (w : ℂ) :
    thetaTerm K Ly ((j : ℤ) + m * N) (w + ((Ly / N : ℝ) : ℂ) * I) =
      cexp (2 * ↑Real.pi * I / N) ^ j * thetaTerm K Ly ((j : ℤ) + m * N) w := by
  unfold thetaTerm
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  have hLc : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.mpr hLy
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have : ↑(kMode Ly ((j : ℤ) + m * N)) * (w + ((Ly / N : ℝ) : ℂ) * I) -
      ↑(kMode Ly ((j : ℤ) + m * N)) ^ 2 / (2 * ↑K) =
      ((j : ℂ) * (2 * ↑Real.pi * I / N) + (↑(kMode Ly ((j : ℤ) + m * N)) * w -
        ↑(kMode Ly ((j : ℤ) + m * N)) ^ 2 / (2 * ↑K))) + ↑m * (2 * ↑Real.pi * I) := by
    simp only [kMode]; push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The guiding-centre states are eigenvectors of the magnetic translation by `L_y/N`, with
eigenvalue `ω^j`, `ω = e^{2πi/N}`. -/
theorem lllState_yShift (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (j : ℕ) :
    yShift Ly N (lllState K Ly N j) = cexp (2 * ↑Real.pi * I / N) ^ j • lllState K Ly N j := by
  funext x y
  simp only [yShift, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, lllState]
  have hw : ((x : ℂ) + ((y + Ly / N : ℝ) : ℂ) * I) = ((x : ℂ) + (y : ℂ) * I) +
      ((Ly / N : ℝ) : ℂ) * I := by push_cast; ring
  rw [hw]
  unfold lllTheta
  simp_rw [thetaTerm_shift hLy.ne' N hN.ne' j]
  rw [tsum_mul_left]
  ring

/-- The guiding-centre states are nonzero: `φ_j(0, 0) = Σ_m e^{−k_n²/(2K)} > 0`. -/
theorem lllState_ne_zero (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (j : ℤ) :
    lllState K Ly N j ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun h0 0) 0
  have h : lllTheta K Ly N j 0 = 0 := by simpa [lllState] using h1
  have hτ := lllTau_im_pos hK hLy N hN
  let r : ℤ → ℝ := fun m => Real.exp (-(kMode Ly (j + m * N) ^ 2 / (2 * K)))
  have hterm : ∀ m : ℤ, thetaTerm K Ly (j + m * N) 0 = (r m : ℂ) := by
    intro m
    simp only [thetaTerm, r, mul_zero, zero_sub, Complex.ofReal_exp]
    push_cast; ring_nf
  have hsumC : Summable fun m : ℤ => (r m : ℂ) := by
    have hs := ((summable_jacobiTheta₂_term_iff (lllZ K Ly N j 0) (lllTau K Ly N)).mpr hτ).mul_left
      (thetaTerm K Ly j 0)
    refine hs.congr fun m => ?_
    rw [← thetaTerm_eq hK.ne', hterm]
  have hsum : Summable r := Complex.summable_ofReal.mp hsumC
  have hpos : 0 < ∑' m, r m := hsum.tsum_pos (fun m => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hval : lllTheta K Ly N j 0 = ((∑' m, r m : ℝ) : ℂ) := by
    unfold lllTheta
    simp_rw [hterm]
    rw [Complex.ofReal_tsum]
  rw [hval] at h
  exact hpos.ne' (by exact_mod_cast h)

/-- The `N` guiding-centre states as elements of the lowest Landau level. -/
def lllBasisVec (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (j : Fin N) : torusLLL K Lx Ly :=
  ⟨⟨lllState K Ly N (j : ℕ), lllState_mem hK hLy N hN hFlux _⟩,
    (mem_torusLLL_iff _).mpr fun x y => lllState_lower hK hLy N hN _ x y⟩

/-- The `N` guiding-centre states are linearly independent: they are eigenvectors of the
magnetic translation `y → y + L_y/N` with the distinct eigenvalues `ω^j`, `j < N`. -/
theorem lllBasisVec_linearIndependent (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    LinearIndependent ℂ (lllBasisVec hK hLy N hN hFlux) := by
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  have hinj : Function.Injective fun j : Fin N => cexp (2 * ↑Real.pi * I / N) ^ (j : ℕ) := by
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.2 b.2 hab)
  have hamb : LinearIndependent ℂ fun j : Fin N => lllState K Ly N (j : ℕ) :=
    Module.End.eigenvectors_linearIndependent' (yShift Ly N) _ hinj _ fun j =>
      Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (lllState_yShift hLy N hN j),
          lllState_ne_zero hK hLy N hN _⟩
  exact LinearIndependent.of_comp ((torusSpace K Lx Ly).subtype ∘ₗ (torusLLL K Lx Ly).subtype)
    hamb

end Dimension

end

end Coelestis.ParticlePhysics

end

/-! ## From `AxialAnomalyTorusDirac` -/

section

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory intervalIntegral

noncomputable section

/-- The raising operator `a† = −∂ₓ + i∂_y + Kx`, the formal adjoint of `a`. -/
def landauRaise (K : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -partialX ψ x y + I * partialY ψ x y + ↑(K * x) * ψ x y

/-! ## Second-order identities: the commutator and the square of the Dirac operator -/

section Ladder

variable {K : ℝ}

/-- A partial derivative of a `C^{n+1}` function is `Cⁿ`. -/
theorem contDiff_partialX {n : WithTop ℕ∞} {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (partialX f)) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- A partial derivative of a `C^{n+1}` function is `Cⁿ`. -/
theorem contDiff_partialY {n : WithTop ℕ∞} {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (partialY f)) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_Kx {n : WithTop ℕ∞} (K : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ => ((K * p.1 : ℝ) : ℂ)) :=
  (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp (contDiff_const.mul contDiff_fst)

/-- `a` maps `C^{n+1}` functions to `Cⁿ` functions. -/
theorem contDiff_landauLower {n : WithTop ℕ∞} {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (landauLower K f)) := by
  have h0 : ContDiff ℝ n (Function.uncurry f) := hf.of_le le_self_add
  have h := ((contDiff_partialX hf).add ((contDiff_const (c := I)).mul (contDiff_partialY hf))).add
    ((contDiff_Kx (n := n) K).mul h0)
  exact h

/-- `a†` maps `C^{n+1}` functions to `Cⁿ` functions. -/
theorem contDiff_landauRaise {n : WithTop ℕ∞} {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (landauRaise K f)) := by
  have h0 : ContDiff ℝ n (Function.uncurry f) := hf.of_le le_self_add
  have h := (((contDiff_partialX hf).neg).add ((contDiff_const (c := I)).mul (contDiff_partialY hf))).add
    ((contDiff_Kx (n := n) K).mul h0)
  exact h

end Ladder

/-! ## Smooth spinors: `D̸` as an endomorphism -/

section Smooth

variable {K Lx Ly : ℝ}

/-- Smooth wave functions on the magnetic torus. -/
def torusSmooth (K Lx Ly : ℝ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ψ) ∧
    (∀ x y, ψ x (y + Ly) = ψ x y) ∧ ∀ x y, ψ (x + Lx) y = cexp (↑(K * Lx * y) * I) * ψ x y}
  add_mem' := by
    rintro ψ φ ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨?_, fun x y => ?_, fun x y => ?_⟩
    · exact (h1.add g1 : ContDiff ℝ _ (fun p : ℝ × ℝ => ψ p.1 p.2 + φ p.1 p.2))
    · simp only [Pi.add_apply, h2, g2]
    · simp only [Pi.add_apply, h3, g3]; ring
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c ψ ⟨h1, h2, h3⟩
    refine ⟨?_, fun x y => ?_, fun x y => ?_⟩
    · exact (contDiff_const.mul h1 : ContDiff ℝ _ (fun p : ℝ × ℝ => c * ψ p.1 p.2))
    · simp only [Pi.smul_apply, h2]
    · simp only [Pi.smul_apply, h3, smul_eq_mul]; ring

private lemma top_add_one : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rfl

theorem torusSmooth_le : torusSmooth K Lx Ly ≤ torusSpace K Lx Ly :=
  fun _ h => ⟨h.1.of_le (by exact_mod_cast le_top), h.2⟩

end Smooth

/-! ## `a`, `a†` and `D̸` as endomorphisms of smooth torus wave functions -/

section SmoothOps

variable {K Lx Ly : ℝ}

private lemma cexp_phase_hasDerivAt (c y : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (↑(c * t) * I)) (cexp (↑(c * y) * I) * (↑c * I)) y := by
  have h : HasDerivAt (fun t : ℝ => (↑(c * t) * I : ℂ)) (↑c * I) y := by
    have h1 := ((hasDerivAt_id y).const_mul c).ofReal_comp
    simpa using h1.mul_const I
  exact h.cexp

/-- Covariance of the partial derivatives under the magnetic translations: `∂ₓ` commutes with
them, and `∂_y` picks up `iKLₓ` from the phase. -/
theorem partial_shift {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) (x y : ℝ) :
    partialX ψ (x + Lx) y = cexp (↑(K * Lx * y) * I) * partialX ψ x y ∧
    partialY ψ (x + Lx) y =
      cexp (↑(K * Lx * y) * I) * (↑(K * Lx) * I * ψ x y + partialY ψ x y) ∧
    partialX ψ x (y + Ly) = partialX ψ x y ∧ partialY ψ x (y + Ly) = partialY ψ x y := by
  obtain ⟨hC, hper, hqp⟩ := hψ
  have hD : Differentiable ℝ (Function.uncurry ψ) := hC.differentiable one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => ψ (t + Lx) y) (partialX ψ (x + Lx) y) x :=
      (hasDerivAt_partialX (hD (x + Lx, y))).comp_add_const x Lx
    have hfun : (fun t => ψ (t + Lx) y) = fun t => cexp (↑(K * Lx * y) * I) * ψ t y := by
      funext t; exact hqp t y
    rw [hfun] at h1
    exact h1.unique ((hasDerivAt_partialX (hD (x, y))).const_mul _)
  · have h1 : HasDerivAt (fun t => ψ (x + Lx) t) (partialY ψ (x + Lx) y) y :=
      hasDerivAt_partialY (hD (x + Lx, y))
    have hfun : (fun t => ψ (x + Lx) t) = fun t => cexp (↑(K * Lx * t) * I) * ψ x t := by
      funext t; exact hqp x t
    rw [hfun] at h1
    have h2 := (cexp_phase_hasDerivAt (K * Lx) y).mul (hasDerivAt_partialY (hD (x, y)))
    rw [h1.unique h2]
    ring
  · have h1 : HasDerivAt (fun t => ψ t (y + Ly)) (partialX ψ x (y + Ly)) x :=
      hasDerivAt_partialX (hD (x, y + Ly))
    have hfun : (fun t => ψ t (y + Ly)) = fun t => ψ t y := by funext t; exact hper t y
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_partialX (hD (x, y)))
  · have h1 : HasDerivAt (fun t => ψ x (t + Ly)) (partialY ψ x (y + Ly)) y :=
      (hasDerivAt_partialY (hD (x, y + Ly))).comp_add_const y Ly
    have hfun : (fun t => ψ x (t + Ly)) = fun t => ψ x t := by funext t; exact hper x t
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_partialY (hD (x, y)))

/-- `a` preserves smooth magnetic-torus wave functions. -/
theorem landauLower_mem_smooth {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSmooth K Lx Ly) :
    landauLower K ψ ∈ torusSmooth K Lx Ly := by
  have hS := torusSmooth_le hψ
  obtain ⟨hC, hper, hqp⟩ := hψ
  refine ⟨contDiff_landauLower (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by rw [top_add_one]; exact hC),
    fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨-, -, h3, h4⟩ := partial_shift hS x y
    simp only [landauLower, h3, h4, hper]
  · obtain ⟨h1, h2, -, -⟩ := partial_shift hS x y
    simp only [landauLower, h1, h2, hqp]
    generalize cexp (↑(K * Lx * y) * I) = E
    push_cast
    linear_combination (E * K * Lx * ψ x y) * I_mul_I

/-- `a†` preserves smooth magnetic-torus wave functions. -/
theorem landauRaise_mem_smooth {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSmooth K Lx Ly) :
    landauRaise K ψ ∈ torusSmooth K Lx Ly := by
  have hS := torusSmooth_le hψ
  obtain ⟨hC, hper, hqp⟩ := hψ
  refine ⟨contDiff_landauRaise (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by rw [top_add_one]; exact hC),
    fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨-, -, h3, h4⟩ := partial_shift hS x y
    simp only [landauRaise, h3, h4, hper]
  · obtain ⟨h1, h2, -, -⟩ := partial_shift hS x y
    simp only [landauRaise, h1, h2, hqp]
    generalize cexp (↑(K * Lx * y) * I) = E
    push_cast
    linear_combination (E * K * Lx * ψ x y) * I_mul_I

/-- `a` as an endomorphism of smooth torus wave functions. -/
def smoothLower (K Lx Ly : ℝ) : Module.End ℂ (torusSmooth K Lx Ly) :=
  LinearMap.codRestrict (torusSmooth K Lx Ly)
    ((torusLower K Lx Ly).comp (Submodule.inclusion torusSmooth_le))
    fun ψ => landauLower_mem_smooth ψ.2

/-- The smooth lowest Landau level sits inside the `C¹` one. -/
def smoothKerToLLL (K Lx Ly : ℝ) :
    LinearMap.ker (smoothLower K Lx Ly) →ₗ[ℂ] torusLLL K Lx Ly :=
  LinearMap.codRestrict (torusLLL K Lx Ly)
    ((Submodule.inclusion torusSmooth_le).comp (LinearMap.ker (smoothLower K Lx Ly)).subtype)
    fun ψ => by
      rw [mem_torusLLL_iff]
      intro x y
      exact congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp ψ.2)) x) y

theorem smoothKerToLLL_injective : Function.Injective (smoothKerToLLL K Lx Ly) := by
  intro a b h
  have h1 : a.1.1 = b.1.1 := congrArg (fun z : torusLLL K Lx Ly => (z : torusSpace K Lx Ly).1) h
  exact Subtype.ext (Subtype.ext h1)

/-- The theta states as smooth zero modes of `a`. -/
def lllSmoothVec (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (j : Fin N) : LinearMap.ker (smoothLower K Lx Ly) :=
  ⟨⟨lllState K Ly N (j : ℕ), lllState_contDiff hK hLy N hN _,
      (lllState_mem hK hLy N hN hFlux _).2⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (funext fun x => funext fun y =>
      lllState_lower hK hLy N hN _ x y))⟩

/-- The smooth lowest Landau level also has dimension `N`. -/
theorem smoothLower_ker_finrank (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (LinearMap.ker (smoothLower K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (smoothLower K Lx Ly)) = N := by
  have hinj := (lllCoeffMap_injective hLy N hN hFlux).comp
    (smoothKerToLLL_injective (K := K) (Lx := Lx) (Ly := Ly))
  have hinj' : Function.Injective ((lllCoeffMap K Lx Ly N).comp (smoothKerToLLL K Lx Ly)) := hinj
  have hfin : FiniteDimensional ℂ (LinearMap.ker (smoothLower K Lx Ly)) :=
    Module.Finite.of_injective _ hinj'
  refine ⟨hfin, le_antisymm ?_ ?_⟩
  · have := LinearMap.finrank_le_finrank_of_injective hinj'
    simpa using this
  · have hcomp : smoothKerToLLL K Lx Ly ∘ lllSmoothVec hK hLy N hN hFlux =
        lllBasisVec hK hLy N hN hFlux := by
      funext j; rfl
    have hli : LinearIndependent ℂ (lllSmoothVec hK hLy N hN hFlux) := by
      have h := lllBasisVec_linearIndependent hK hLy N hN hFlux
      rw [← hcomp] at h
      exact h.of_comp
    have := hli.fintype_card_le_finrank
    simpa using this

/-- Two-component smooth spinors on the magnetic torus, `(ψ₊, ψ₋)`. -/
abbrev TorusSpinor (K Lx Ly : ℝ) := torusSmooth K Lx Ly × torusSmooth K Lx Ly

end SmoothOps

end

end Coelestis.ParticlePhysics

end
