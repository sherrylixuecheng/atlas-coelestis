import Coelestis.ParticlePhysics.AxialAnomalyTorusLLL
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth

/-!
# Planar Dirac operator on the magnetic torus: ladder form, zero modes and index (PP-10)

Theory: the two-dimensional Dirac operator in a constant magnetic field on a torus with `N`
flux quanta. Its square is the Landau ladder Hamiltonian, its zero modes are the lowest Landau
level with chirality `+`, and its index is `N = (e/2π)∫F`. This replaces the "ladder form"
input of `AxialAnomalyAssembly` by a computation with the differential operators of
`AxialAnomalyTorusLLL`.

Setting. `K = eB > 0`, Landau gauge `A_y = Bx`, torus periods `Lₓ`, `L_y > 0`, flux
`KLₓL_y = 2πN`, `N > 0`. `a = ∂ₓ + i∂_y + Kx` (`landauLower`) and `a† = −∂ₓ + i∂_y + Kx`
(`landauRaise`, its formal adjoint). `D̸ = σ₁πₓ + σ₂π_y` with `πₓ = −i∂ₓ`, `π_y = −i∂_y − Kx`
acting on two-component functions; component `0` has chirality `+` (`γ⁵ = σ₃`).

Results.
* `D̸ = [[0, i a†], [−i a, 0]]` and `D̸² = diag(a†a, aa†)` as identities of differential
  operators; `[a, a†] = 2K` on `C²` functions (symmetry of mixed partials). Hence
  `D̸² = 2K diag(b†b, bb†)` with `b = a/√(2K)`, `[b, b†] = 1`: the ladder form, `λ = 2eB`.
* `ker a† = 0` on `C¹` wave functions with the magnetic boundary conditions: each Fourier mode
  of a solution grows like `e^{Kx²/2}`, which the boundary condition (`c_n(x + Lₓ) = c_{n−N}(x)`)
  and the bound `|c_n| ≤ ∫|ψ|` exclude.
* Zero modes: `D̸ψ = 0` iff `ψ₊ ∈ ker a` and `ψ₋ = 0`; `dim ker D̸₊ = N`, `dim ker D̸₋ = 0`, and
  `ind D̸₊ = N = eBLₓL_y/2π`.
* `a`, `a†` preserve smooth wave functions with the magnetic boundary conditions (gauge
  covariance of `∂ₓ`, `∂_y` under magnetic translations), so `D̸` and `γ⁵` are endomorphisms of
  smooth two-component spinors (`smoothDirac`, `smoothChirality`), with `γ⁵² = 1`,
  `γ⁵D̸ = −D̸γ⁵`; the smooth zero modes form an `N`-dimensional space of chirality `+`.

Not covered: the `L²` closure (here the spaces are `C¹` and `C^∞` quasi-periodic functions, and
the operators are not shown to be essentially self-adjoint); the abstract inner-product ladder
of `AxialAnomalyIndex` is not identified with these operators, so its heat-sum theorem is linked
only through `torus_index_eq_flux_concrete`.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `landauRaise`,
`contDiff_partialX`, `contDiff_partialY`, `contDiff_landauLower`, `contDiff_landauRaise`,
`torusSmooth`, `torusSmooth_le`, `partial_shift`, `landauLower_mem_smooth`,
`landauRaise_mem_smooth`, `smoothLower`, `smoothKerToLLL`, `smoothKerToLLL_injective`,
`lllSmoothVec`, `smoothLower_ker_finrank`, `TorusSpinor`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory intervalIntegral

noncomputable section

/-- `a†` as a linear map on the torus space. -/
def torusRaise (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) where
  toFun ψ := landauRaise K ψ.1
  map_add' ψ φ := by
    have hψ := ψ.2.1.differentiable one_ne_zero
    have hφ := φ.2.1.differentiable one_ne_zero
    have hu : Function.uncurry (ψ.1 + φ.1) = Function.uncurry ψ.1 + Function.uncurry φ.1 := rfl
    funext x y
    show landauRaise K (ψ.1 + φ.1) x y = landauRaise K ψ.1 x y + landauRaise K φ.1 x y
    simp only [landauRaise, partialX, partialY, hu, fderiv_add (hψ (x, y)) (hφ (x, y)),
      FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    have hψ := ψ.2.1.differentiable one_ne_zero
    have hu : Function.uncurry (c • ψ.1) = c • Function.uncurry ψ.1 := rfl
    funext x y
    show landauRaise K (c • ψ.1) x y = c * landauRaise K ψ.1 x y
    simp only [landauRaise, partialX, partialY, hu, fderiv_const_smul (hψ (x, y)) c,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

section RaiseKernel

variable {K Lx Ly : ℝ}

/-- Leibniz rule for a Fourier coefficient: `c_n'(x) = ∫₀^{L_y} e^{−ik_n t} ∂ₓψ(x, t) dt`. -/
theorem modeCoeff_hasDerivAt_partialX (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 1 (Function.uncurry ψ)) (n : ℤ) (x : ℝ) :
    HasDerivAt (modeCoeff Ly ψ n)
      (∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * partialX ψ x t) x := by
  have hD : Differentiable ℝ (Function.uncurry ψ) := hC.differentiable one_ne_zero
  have hPx := continuous_partialX hC
  have he : Continuous (phase (kMode Ly n)) := continuous_phase _
  obtain ⟨C, hCb⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := Ly)))
    |>.exists_bound_of_continuousOn hPx.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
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
      (hasDerivAt_partialX (hD (x', t))).const_mul (phase (kMode Ly n) t))).2

/-- Mode equation for `a†ψ = 0`: `c_n'(x) = (Kx − k_n) c_n(x)`. -/
theorem modeCoeff_raise_hasDerivAt (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ torusSpace K Lx Ly) (hker : ∀ x y, landauRaise K ψ x y = 0) (n : ℤ) (x : ℝ) :
    HasDerivAt (modeCoeff Ly ψ n) ((↑(K * x) - ↑(kMode Ly n)) * modeCoeff Ly ψ n x) x := by
  obtain ⟨hC, hper, -⟩ := hψ
  have hPy := continuous_partialY hC
  have he : Continuous (phase (kMode Ly n)) := continuous_phase _
  have hIBP := mode_ibp hLy hC hper n x
  have hPx_eq : ∀ t, partialX ψ x t = I * partialY ψ x t + ↑(K * x) * ψ x t := by
    intro t
    have := hker x t
    simp only [landauRaise] at this
    linear_combination -this
  have hderiv : ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * partialX ψ x t =
      (↑(K * x) - ↑(kMode Ly n)) * modeCoeff Ly ψ n x := by
    have : ∀ t, phase (kMode Ly n) t * partialX ψ x t =
        I * (phase (kMode Ly n) t * partialY ψ x t) +
          ↑(K * x) * (phase (kMode Ly n) t * ψ x t) := by
      intro t; rw [hPx_eq]; ring
    simp_rw [this]
    have i1 : IntervalIntegrable (fun t => I * (phase (kMode Ly n) t * partialY ψ x t))
        volume 0 Ly :=
      ((he.mul (hPy.comp (continuous_const.prodMk continuous_id))).const_mul _).intervalIntegrable
        _ _
    have i2 : IntervalIntegrable (fun t => ↑(K * x) * (phase (kMode Ly n) t * ψ x t))
        volume 0 Ly := ((he.mul (continuous_slice hC x)).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIBP]
    rw [show (∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * ψ x t) = modeCoeff Ly ψ n x from rfl]
    have hI2 : I * I = -1 := I_mul_I
    linear_combination (↑(kMode Ly n) * modeCoeff Ly ψ n x) * hI2
  have h := modeCoeff_hasDerivAt_partialX hLy hC n x
  rw [hderiv] at h
  exact h

/-- For `a†ψ = 0` each mode is an inverted Gaussian: `c_n(x) e^{k_n x − Kx²/2} = c_n(0)`. -/
theorem modeCoeff_raise_mul_gauss (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ torusSpace K Lx Ly) (hker : ∀ x y, landauRaise K ψ x y = 0) (n : ℤ) (x : ℝ) :
    modeCoeff Ly ψ n x * cexp (gaussExponent (kMode Ly n) K x : ℂ) = modeCoeff Ly ψ n 0 := by
  let h : ℝ → ℂ := fun x => modeCoeff Ly ψ n x * cexp (gaussExponent (kMode Ly n) K x : ℂ)
  have hd : ∀ x, HasDerivAt h 0 x := by
    intro x
    have hE := (gaussExponent_hasDerivAt (kMode Ly n) K x).ofReal_comp.cexp
    have := (modeCoeff_raise_hasDerivAt hLy hψ hker n x).mul hE
    convert this using 1
    push_cast
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) x 0
  have h0 : gaussExponent (kMode Ly n) K 0 = 0 := by simp [gaussExponent]
  simpa [h, h0] using hconst

/-- Every Fourier coefficient is bounded by the `L¹` norm of the slice. -/
theorem norm_modeCoeff_le (hLy : 0 < Ly) (ψ : ℝ → ℝ → ℂ) (n : ℤ) (x : ℝ) :
    ‖modeCoeff Ly ψ n x‖ ≤ ∫ t in (0 : ℝ)..Ly, ‖ψ x t‖ := by
  unfold modeCoeff
  refine (intervalIntegral.norm_integral_le_integral_norm hLy.le).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The raising operator has no kernel on the torus: `a†ψ = 0` forces every Fourier mode to
grow like `e^{Kx²/2}`, which the magnetic boundary condition and boundedness of the
coefficients exclude. -/
theorem torusRaise_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (torusRaise K Lx Ly) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro ψ hψ0
  have hker : ∀ x y, landauRaise K ψ.1 x y = 0 := fun x y => congrFun (congrFun hψ0 x) y
  have hmem := ψ.2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLx : 0 < Lx := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have h1 : 0 < K * Lx * Ly := by rw [hFlux]; positivity
    nlinarith [mul_pos hK hLy]
  have hshift : ∀ (m : ℕ) (n : ℤ),
      modeCoeff Ly ψ.1 n (m * Lx) = modeCoeff Ly ψ.1 (n - m * N) 0 := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      have hs := modeCoeff_shift hLy N hFlux hmem n (m * Lx)
      rw [show ((m + 1 : ℕ) : ℝ) * Lx = m * Lx + Lx by push_cast; ring, hs, ih]
      congr 1
      push_cast
      ring
  obtain ⟨B, hB⟩ : ∃ B, ∀ j, ‖modeCoeff Ly ψ.1 j 0‖ ≤ B :=
    ⟨_, fun j => norm_modeCoeff_le hLy ψ.1 j 0⟩
  have hall : ∀ n, modeCoeff Ly ψ.1 n 0 = 0 := by
    intro n
    by_contra hne
    have hc : 0 < ‖modeCoeff Ly ψ.1 n 0‖ := norm_pos_iff.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_ge (max (B / ‖modeCoeff Ly ψ.1 n 0‖)
      (2 * (1 + |kMode Ly n| * Lx) / (K * Lx ^ 2)))
    have hrel := modeCoeff_raise_mul_gauss hLy hmem hker n (m * Lx)
    rw [hshift m n] at hrel
    have hnorm : ‖modeCoeff Ly ψ.1 n 0‖ = ‖modeCoeff Ly ψ.1 (n - m * N) 0‖ *
        Real.exp (gaussExponent (kMode Ly n) K (m * Lx)) := by
      rw [← hrel, norm_mul, Complex.norm_exp_ofReal]
    have hm1 : B / ‖modeCoeff Ly ψ.1 n 0‖ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : 2 * (1 + |kMode Ly n| * Lx) / (K * Lx ^ 2) ≤ m := le_trans (le_max_right _ _) hm
    have hKL2 : 0 < K * Lx ^ 2 := by positivity
    have hm2' : 2 * (1 + |kMode Ly n| * Lx) ≤ m * (K * Lx ^ 2) := (div_le_iff₀ hKL2).mp hm2
    have hk : kMode Ly n * Lx ≤ |kMode Ly n| * Lx :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hLx.le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hin : 0 ≤ (m : ℝ) * (K * Lx ^ 2) / 2 - kMode Ly n * Lx - 1 := by linarith
    have hQ : (m : ℝ) ≤ -gaussExponent (kMode Ly n) K (m * Lx) := by
      have hid : -gaussExponent (kMode Ly n) K (m * Lx) - m =
          m * ((m : ℝ) * (K * Lx ^ 2) / 2 - kMode Ly n * Lx - 1) := by
        unfold gaussExponent; ring
      nlinarith [mul_nonneg hm0 hin]
    have hexp := Real.add_one_le_exp (-gaussExponent (kMode Ly n) K (m * Lx))
    have hlt : B / ‖modeCoeff Ly ψ.1 n 0‖ < Real.exp (-gaussExponent (kMode Ly n) K (m * Lx)) := by
      linarith
    have hBc : B < Real.exp (-gaussExponent (kMode Ly n) K (m * Lx)) * ‖modeCoeff Ly ψ.1 n 0‖ :=
      (div_lt_iff₀ hc).mp hlt
    have hle : Real.exp (-gaussExponent (kMode Ly n) K (m * Lx)) * ‖modeCoeff Ly ψ.1 n 0‖ ≤ B := by
      rw [hnorm, mul_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact hB _
    linarith
  have hcoef : ∀ n x, modeCoeff Ly ψ.1 n x = 0 := fun n x => by
    have h := modeCoeff_raise_mul_gauss hLy hmem hker n x
    rw [hall n] at h
    exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
  apply Subtype.ext
  funext x t
  exact periodic_eq_zero_of_coeff hLy (ψ.1 x) (continuous_slice hmem.1 x)
    (fun t => hmem.2.1 x t) (fun n => hcoef n x) t

end RaiseKernel


/-! ## Second-order identities: the commutator and the square of the Dirac operator -/

section Ladder

variable {K : ℝ}

private lemma partialX_of_hasDerivAt {g : ℝ → ℝ → ℂ} {x y : ℝ} {d : ℂ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (x, y))
    (h : HasDerivAt (fun t => g t y) d x) : partialX g x y = d :=
  (hasDerivAt_partialX hg).unique h

private lemma partialY_of_hasDerivAt {g : ℝ → ℝ → ℂ} {x y : ℝ} {d : ℂ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (x, y))
    (h : HasDerivAt (fun t => g x t) d y) : partialY g x y = d :=
  (hasDerivAt_partialY hg).unique h

/-- Symmetry of mixed partial derivatives for `C²` functions. -/
theorem partialX_partialY {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    partialX (partialY f) x y = partialY (partialX f) x y := by
  have hD1 : Differentiable ℝ (fderiv ℝ (Function.uncurry f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm := ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := (x, y))) (by simp)
  have key : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ (Function.uncurry f) p w) (x, y) v =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) v w := by
    intro v w
    rw [fderiv_clm_apply (hD1 (x, y)) (differentiableAt_const w)]
    simp
  have e1 : partialX (partialY f) x y =
      fderiv ℝ (fun p => fderiv ℝ (Function.uncurry f) p (0, 1)) (x, y) (1, 0) := rfl
  have e2 : partialY (partialX f) x y =
      fderiv ℝ (fun p => fderiv ℝ (Function.uncurry f) p (1, 0)) (x, y) (0, 1) := rfl
  rw [e1, e2, key, key]
  exact hsymm _ _

/-- The canonical commutator `[a, a†] = 2K` (with `K = eB`) on `C²` functions. -/
theorem landau_commutator {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    landauLower K (landauRaise K f) x y - landauRaise K (landauLower K f) x y =
      2 * K * f x y := by
  have hf1 : ContDiff ℝ (1 + 1) (Function.uncurry f) := by norm_num; exact hf
  have hD : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by norm_num)
  have hDX : Differentiable ℝ (Function.uncurry (partialX f)) :=
    (contDiff_partialX hf1).differentiable one_ne_zero
  have hDY : Differentiable ℝ (Function.uncurry (partialY f)) :=
    (contDiff_partialY hf1).differentiable one_ne_zero
  have hDR : Differentiable ℝ (Function.uncurry (landauRaise K f)) :=
    (contDiff_landauRaise (K := K) hf1).differentiable one_ne_zero
  have hDL : Differentiable ℝ (Function.uncurry (landauLower K f)) :=
    (contDiff_landauLower (K := K) hf1).differentiable one_ne_zero
  have hKx : HasDerivAt (fun t : ℝ => ((K * t : ℝ) : ℂ)) (K : ℂ) x := by
    simpa using ((hasDerivAt_id x).const_mul K).ofReal_comp
  -- x-derivatives along the line
  have hXR : partialX (landauRaise K f) x y =
      -partialX (partialX f) x y + I * partialX (partialY f) x y +
        ((K : ℂ) * f x y + ↑(K * x) * partialX f x y) :=
    partialX_of_hasDerivAt (hDR (x, y))
      ((((hasDerivAt_partialX (hDX (x, y))).neg).add
        ((hasDerivAt_partialX (hDY (x, y))).const_mul I)).add
        (hKx.mul (hasDerivAt_partialX (hD (x, y)))))
  have hXL : partialX (landauLower K f) x y =
      partialX (partialX f) x y + I * partialX (partialY f) x y +
        ((K : ℂ) * f x y + ↑(K * x) * partialX f x y) :=
    partialX_of_hasDerivAt (hDL (x, y))
      ((((hasDerivAt_partialX (hDX (x, y)))).add
        ((hasDerivAt_partialX (hDY (x, y))).const_mul I)).add
        (hKx.mul (hasDerivAt_partialX (hD (x, y)))))
  have hYR : partialY (landauRaise K f) x y =
      -partialY (partialX f) x y + I * partialY (partialY f) x y +
        ↑(K * x) * partialY f x y :=
    partialY_of_hasDerivAt (hDR (x, y))
      ((((hasDerivAt_partialY (hDX (x, y))).neg).add
        ((hasDerivAt_partialY (hDY (x, y))).const_mul I)).add
        ((hasDerivAt_partialY (hD (x, y))).const_mul _))
  have hYL : partialY (landauLower K f) x y =
      partialY (partialX f) x y + I * partialY (partialY f) x y +
        ↑(K * x) * partialY f x y :=
    partialY_of_hasDerivAt (hDL (x, y))
      ((((hasDerivAt_partialY (hDX (x, y)))).add
        ((hasDerivAt_partialY (hDY (x, y))).const_mul I)).add
        ((hasDerivAt_partialY (hD (x, y))).const_mul _))
  have hsym := partialX_partialY hf x y
  simp only [landauLower, landauRaise] at hXR hXL hYR hYL ⊢
  rw [hXR, hYR, hXL, hYL, hsym]
  push_cast
  ring

/-- Pauli matrix `σ₁`. -/
def pauliOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ₂`. -/
def pauliTwo : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Kinetic momentum `πₓ = −i∂ₓ`. -/
def momentumX (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -I * partialX ψ x y

/-- Kinetic momentum `π_y = −i∂_y − Kx` (charge absorbed in `K = eB`, `A_y = Bx`). -/
def momentumY (K : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -I * partialY ψ x y - ↑(K * x) * ψ x y

/-- The planar Dirac operator `D̸ = σ₁πₓ + σ₂π_y` on two-component functions; component `0` is
chirality `+` (`γ⁵ = σ₃`). -/
def torusDirac (K : ℝ) (ψ : Fin 2 → ℝ → ℝ → ℂ) : Fin 2 → ℝ → ℝ → ℂ :=
  fun α x y => ∑ β, (pauliOne α β * momentumX (ψ β) x y + pauliTwo α β * momentumY K (ψ β) x y)

/-- Upper component: `(D̸ψ)₊ = i a† ψ₋`. -/
theorem torusDirac_zero (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K ψ 0 = fun x y => I * landauRaise K (ψ 1) x y := by
  funext x y
  simp [torusDirac, Fin.sum_univ_two, pauliOne, pauliTwo, momentumX, momentumY, landauRaise]
  ring_nf

/-- Lower component: `(D̸ψ)₋ = −i a ψ₊`. -/
theorem torusDirac_one (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K ψ 1 = fun x y => -I * landauLower K (ψ 0) x y := by
  funext x y
  simp [torusDirac, Fin.sum_univ_two, pauliOne, pauliTwo, momentumX, momentumY, landauLower]
  ring_nf

private lemma landauLower_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) :
    landauLower K (fun x y => c * f x y) = fun x y => c * landauLower K f x y := by
  have hu : Function.uncurry (fun x y => c * f x y) = c • Function.uncurry f := rfl
  funext x y
  simp only [landauLower, partialX, partialY, hu, fderiv_const_smul_field,
    Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  push_cast
  ring

private lemma landauRaise_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) :
    landauRaise K (fun x y => c * f x y) = fun x y => c * landauRaise K f x y := by
  have hu : Function.uncurry (fun x y => c * f x y) = c • Function.uncurry f := rfl
  funext x y
  simp only [landauRaise, partialX, partialY, hu, fderiv_const_smul_field,
    Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  push_cast
  ring

/-- Ladder form of the squared Dirac operator: `D̸² = diag(a†a, aa†)` as differential
operators (for any two-component function; no smoothness needed for this identity). With
`[a, a†] = 2K` this is `D̸² = 2K diag(b†b, bb†)` for `b = a/√(2K)`. -/
theorem torusDirac_sq (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (torusDirac K ψ) 0 = landauRaise K (landauLower K (ψ 0)) ∧
      torusDirac K (torusDirac K ψ) 1 = landauLower K (landauRaise K (ψ 1)) := by
  constructor
  · rw [torusDirac_zero, torusDirac_one, landauRaise_const_mul]
    funext x y
    rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_mul]
  · rw [torusDirac_one, torusDirac_zero, landauLower_const_mul]
    funext x y
    rw [← mul_assoc, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_mul]

end Ladder


/-! ## Chirality blocks and the index on the torus -/

section Index

variable {K Lx Ly : ℝ}

/-- `D̸₊ = −i a`, the chirality-`+` block of `D̸`. -/
def torusDiracPlus (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) :=
  (-I) • torusLower K Lx Ly

/-- `D̸₋ = i a†`, the chirality-`−` block of `D̸`. -/
def torusDiracMinus (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) :=
  I • torusRaise K Lx Ly

/-- `D̸` in chiral blocks: `(D̸ψ)₊ = D̸₋ψ₋` and `(D̸ψ)₋ = D̸₊ψ₊`. -/
theorem torusDirac_blocks (ψ₀ ψ₁ : torusSpace K Lx Ly) :
    torusDirac K ![ψ₀.1, ψ₁.1] 0 = torusDiracMinus K Lx Ly ψ₁ ∧
      torusDirac K ![ψ₀.1, ψ₁.1] 1 = torusDiracPlus K Lx Ly ψ₀ := by
  constructor
  · rw [torusDirac_zero]; rfl
  · rw [torusDirac_one]; rfl

/-- `ker D̸₊` is the lowest Landau level. -/
theorem torusDiracPlus_ker : LinearMap.ker (torusDiracPlus K Lx Ly) = torusLLL K Lx Ly :=
  LinearMap.ker_smul _ _ (neg_ne_zero.mpr I_ne_zero)

/-- `ker D̸₋ = 0` on the torus. -/
theorem torusDiracMinus_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (torusDiracMinus K Lx Ly) = ⊥ := by
  rw [torusDiracMinus, LinearMap.ker_smul _ _ I_ne_zero, torusRaise_ker hK hLy N hN hFlux]

/-- Zero modes of the torus Dirac operator: `D̸ψ = 0` iff `ψ₊` is in the lowest Landau level and
`ψ₋ = 0`. -/
theorem torusDirac_eq_zero_iff (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (ψ₀ ψ₁ : torusSpace K Lx Ly) :
    torusDirac K ![ψ₀.1, ψ₁.1] = 0 ↔ ψ₀ ∈ torusLLL K Lx Ly ∧ ψ₁ = 0 := by
  obtain ⟨h0, h1⟩ := torusDirac_blocks ψ₀ ψ₁
  rw [funext_iff, Fin.forall_fin_two, h0, h1, Pi.zero_apply, Pi.zero_apply,
    ← LinearMap.mem_ker, ← LinearMap.mem_ker, torusDiracPlus_ker,
    torusDiracMinus_ker hK hLy N hN hFlux, Submodule.mem_bot]
  tauto

/-- Two-dimensional index theorem on the torus, derived for the differential operator:
`dim ker D̸₊ = N`, `dim ker D̸₋ = 0`, so `ind D̸₊ = N = eBLₓL_y/2π`. -/
theorem torus_dirac_index (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) = N ∧
      Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly)) = 0 ∧
      ((Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) : ℝ) -
        Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly))) = K * Lx * Ly / (2 * Real.pi) := by
  have hP : Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) = N := by
    rw [torusDiracPlus_ker]; exact (torusLLL_finrank hK hLy N hN hFlux).2
  have hM : Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly)) = 0 := by
    rw [torusDiracMinus_ker hK hLy N hN hFlux]; exact finrank_bot ℂ _
  refine ⟨hP, hM, ?_⟩
  rw [hP, hM, hFlux]
  field_simp
  push_cast
  ring

end Index

/-! ## Smooth spinors: `D̸` as an endomorphism -/

section Smooth

variable {K Lx Ly : ℝ}

end Smooth



/-! ## `a`, `a†` and `D̸` as endomorphisms of smooth torus wave functions -/

section SmoothOps

variable {K Lx Ly : ℝ}

/-- `a†` as an endomorphism of smooth torus wave functions. -/
def smoothRaise (K Lx Ly : ℝ) : Module.End ℂ (torusSmooth K Lx Ly) :=
  LinearMap.codRestrict (torusSmooth K Lx Ly)
    ((torusRaise K Lx Ly).comp (Submodule.inclusion torusSmooth_le))
    fun ψ => landauRaise_mem_smooth ψ.2

/-- `a†` has no smooth kernel. -/
theorem smoothRaise_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (smoothRaise K Lx Ly) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro ψ hψ
  have h : Submodule.inclusion torusSmooth_le ψ ∈ LinearMap.ker (torusRaise K Lx Ly) := by
    rw [LinearMap.mem_ker]; exact congrArg Subtype.val hψ
  rw [torusRaise_ker hK hLy N hN hFlux, Submodule.mem_bot] at h
  have h2 : (ψ : ℝ → ℝ → ℂ) = 0 := congrArg Subtype.val h
  exact Subtype.ext h2

/-- `D̸ = [[0, i a†], [−i a, 0]]` on smooth spinors. -/
def smoothDirac (K Lx Ly : ℝ) : Module.End ℂ (TorusSpinor K Lx Ly) :=
  LinearMap.prod (I • (smoothRaise K Lx Ly).comp (LinearMap.snd ℂ _ _))
    ((-I) • (smoothLower K Lx Ly).comp (LinearMap.fst ℂ _ _))

/-- The chirality `γ⁵ = σ₃ = diag(1, −1)`. -/
def smoothChirality (K Lx Ly : ℝ) : Module.End ℂ (TorusSpinor K Lx Ly) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- `smoothDirac` is the differential operator `σ₁πₓ + σ₂π_y`. -/
theorem smoothDirac_eq_torusDirac (ψ : TorusSpinor K Lx Ly) :
    ![(smoothDirac K Lx Ly ψ).1.1, (smoothDirac K Lx Ly ψ).2.1] =
      torusDirac K ![ψ.1.1, ψ.2.1] := by
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · rw [torusDirac_zero]; rfl
  · rw [torusDirac_one]; rfl

theorem smoothChirality_sq : smoothChirality K Lx Ly * smoothChirality K Lx Ly = 1 := by
  refine LinearMap.ext fun ψ => Prod.ext ?_ ?_ <;> simp [smoothChirality]

theorem smoothChirality_anticomm :
    smoothChirality K Lx Ly * smoothDirac K Lx Ly =
      -(smoothDirac K Lx Ly * smoothChirality K Lx Ly) := by
  refine LinearMap.ext fun ψ => Prod.ext ?_ ?_ <;> simp [smoothChirality, smoothDirac]

/-- Smooth zero modes of `D̸`: `ψ₊ ∈ ker a`, `ψ₋ = 0`. -/
theorem smoothDirac_mem_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (ψ : TorusSpinor K Lx Ly) :
    ψ ∈ LinearMap.ker (smoothDirac K Lx Ly) ↔
      ψ.1 ∈ LinearMap.ker (smoothLower K Lx Ly) ∧ ψ.2 = 0 := by
  have hR := smoothRaise_ker hK hLy N hN hFlux
  have happ : smoothDirac K Lx Ly ψ =
      (I • smoothRaise K Lx Ly ψ.2, (-I) • smoothLower K Lx Ly ψ.1) := rfl
  rw [LinearMap.mem_ker, LinearMap.mem_ker, happ, Prod.mk_eq_zero, smul_eq_zero, smul_eq_zero]
  simp only [I_ne_zero, neg_eq_zero, false_or]
  rw [← LinearMap.mem_ker (f := smoothRaise K Lx Ly), hR, Submodule.mem_bot]
  tauto

/-- Smooth index on the torus: the zero modes of `D̸` form an `N`-dimensional space, all of
chirality `+`. -/
theorem smoothDirac_ker_finrank (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (LinearMap.ker (smoothDirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (smoothDirac K Lx Ly)) = N ∧
      ∀ ψ ∈ LinearMap.ker (smoothDirac K Lx Ly), smoothChirality K Lx Ly ψ = ψ := by
  obtain ⟨hfin, hdim⟩ := smoothLower_ker_finrank hK hLy N hN hFlux
  let ι : LinearMap.ker (smoothLower K Lx Ly) →ₗ[ℂ] TorusSpinor K Lx Ly :=
    (LinearMap.inl ℂ _ _).comp (LinearMap.ker (smoothLower K Lx Ly)).subtype
  have hinj : Function.Injective ι := fun a b h =>
    Subtype.ext (congrArg Prod.fst h)
  have hrange : LinearMap.range ι = LinearMap.ker (smoothDirac K Lx Ly) := by
    ext ψ
    rw [smoothDirac_mem_ker hK hLy N hN hFlux, LinearMap.mem_range]
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ.2, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ψ.1, h1⟩, Prod.ext rfl h2.symm⟩
  have hfinR : FiniteDimensional ℂ (LinearMap.range ι) := inferInstance
  refine ⟨hrange ▸ hfinR, ?_, ?_⟩
  · rw [← hrange, LinearMap.finrank_range_of_inj hinj, hdim]
  · intro ψ hψ
    rw [smoothDirac_mem_ker hK hLy N hN hFlux] at hψ
    refine Prod.ext rfl ?_
    simp [smoothChirality, hψ.2]

end SmoothOps

end

end Coelestis.ParticlePhysics
