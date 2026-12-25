import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ES-09 · Landau–Zener two-level equations: unitarity, interaction picture and weak coupling

Setting. A two-level system in the diabatic basis with Hamiltonian
`H(t) = [[α t / 2, V], [V, -α t / 2]]`, so that the amplitudes obey
`iħ ċ₁ = (α t / 2) c₁ + V c₂` and `iħ ċ₂ = V c₁ − (α t / 2) c₂`
(`IsLandauZenerSolution`). The sweep rate `α`, the real coupling `V` and `ħ` are explicit
parameters; a solution is any pair of everywhere-differentiable amplitudes obeying the equations.

Proved here.
* `landauZener_norm_conserved`: `|c₁|² + |c₂|²` is constant in time (Hermiticity of `H(t)`).
* `landauZener_unique`: two solutions that agree at one finite time agree everywhere
  (the difference solves the same linear equations and has conserved, hence zero, norm).
* `landauZener_interactionPicture`: with the phase `θ(t) = α t² / (4ħ)`, the interaction-picture
  amplitudes `a₁ = e^{iθ} c₁`, `a₂ = e^{-iθ} c₂` obey
  `ȧ₁ = −(iV/ħ) e^{2iθ} a₂` and `ȧ₂ = −(iV/ħ) e^{−2iθ} a₁`.
* `landauZener_duhamel`: the exact integral equation
  `a₂(T) − a₂(T₀) = −(iV/ħ) ∫_{T₀}^{T} e^{−2iθ(s)} a₁(s) ds`.
  Setting `a₁ ≡ 1` on the right (first-order time-dependent perturbation theory, `c₁(−∞) = 1`)
  gives the first-order transition amplitude `−(iV/ħ) ∫ e^{−iαt²/(2ħ)} dt`.
* `landauZener_fresnel_limit`: this oscillatory (Fresnel) integral, regularized by the adiabatic
  switching factor `e^{−εt²}`, is evaluated exactly for `ε > 0` by the complex Gaussian integral
  and converges as `ε → 0⁺` to `(π / (iα/(2ħ)))^{1/2}`.
* `landauZener_firstOrder_transitionProbability` (headline): the squared modulus of the
  first-order transition amplitude tends, as `ε → 0⁺`, to `2πV²/(ħ|α|)`. This is the
  weak-coupling expansion `1 − exp(−2πV²/(ħ|α|)) = 2πV²/(ħ|α|) + O(V⁴)` of the Landau–Zener
  transition probability, derived here from the equations of motion and the Fresnel integral.

Not covered here. The exact, all-orders survival probability
`|c₁(+∞)|² = exp(−2πV²/(ħ|α|))`, global existence of solutions and the existence of the
scattering solution are proved in `ExcitedStates.LandauZenerExact`, which builds on this file.
A uniform error bound for first-order perturbation theory is not proved. The regularization
`e^{−εt²}` is the adiabatic-switching prescription; the unregularized Fresnel integral is only
conditionally convergent.

Catalogue id: ES-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Complex Filter Topology MeasureTheory
open scoped ComplexConjugate Real

/-- The diabatic Landau–Zener equations `iħ ċ₁ = (αt/2) c₁ + V c₂`,
`iħ ċ₂ = V c₁ − (αt/2) c₂`, written as `ċ = −(i/ħ) H(t) c`. -/
def IsLandauZenerSolution (hbar alpha V : ℝ) (c₁ c₂ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt c₁ (-(I / hbar) * ((alpha : ℂ) * t / 2 * c₁ t + (V : ℂ) * c₂ t)) t ∧
    HasDerivAt c₂ (-(I / hbar) * ((V : ℂ) * c₁ t - (alpha : ℂ) * t / 2 * c₂ t)) t

/-- The Landau–Zener dynamical phase `θ(t) = α t² / (4ħ)`, half the integrated
diabatic splitting `∫₀ᵗ α s / ħ ds`. -/
noncomputable def lzPhase (hbar alpha : ℝ) (t : ℝ) : ℂ :=
  (alpha : ℂ) * (t : ℂ) ^ 2 / (4 * hbar)

/-- First-order transition amplitude `−(iV/ħ) ∫ e^{−εt²} e^{−2iθ(t)} dt` with the adiabatic
switching factor `e^{−εt²}`. -/
noncomputable def lzFirstOrderAmplitude (hbar alpha V ε : ℝ) : ℂ :=
  -(I * V / hbar) *
    ∫ t : ℝ, cexp (-(ε : ℂ) * (t : ℂ) ^ 2) * cexp (-(2 * I * lzPhase hbar alpha t))

/-- Unitarity: the total population `|c₁|² + |c₂|²` is conserved. -/
theorem landauZener_norm_conserved {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (s t : ℝ) :
    ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = ‖c₁ s‖ ^ 2 + ‖c₂ s‖ ^ 2 := by
  set N : ℝ → ℂ := fun u => star (c₁ u) * c₁ u + star (c₂ u) * c₂ u with hN
  have hDeriv : ∀ u, HasDerivAt N 0 u := by
    intro u
    obtain ⟨h₁, h₂⟩ := hSol u
    have hD := ((h₁.star.mul h₁).add (h₂.star.mul h₂))
    refine hD.congr_deriv ?_
    simp only [star_def, map_mul, map_add, map_sub, map_neg, map_div₀, conj_I, conj_ofReal,
      map_ofNat]
    ring
  have hConst : N t = N s :=
    is_const_of_deriv_eq_zero (fun u => (hDeriv u).differentiableAt)
      (fun u => (hDeriv u).deriv) t s
  have hCast : ∀ u, N u = ((‖c₁ u‖ ^ 2 + ‖c₂ u‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    simp only [hN, star_def, conj_mul']
    push_cast
    ring
  rw [hCast, hCast] at hConst
  exact_mod_cast hConst

/-- Uniqueness: two solutions with the same amplitudes at one time coincide. -/
theorem landauZener_unique {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (t₀ : ℝ)
    (hInit₁ : c₁ t₀ = d₁ t₀) (hInit₂ : c₂ t₀ = d₂ t₀) :
    c₁ = d₁ ∧ c₂ = d₂ := by
  have hDiff : IsLandauZenerSolution hbar alpha V (fun t => c₁ t - d₁ t)
      (fun t => c₂ t - d₂ t) := by
    intro t
    obtain ⟨hc₁, hc₂⟩ := hSolC t
    obtain ⟨hd₁, hd₂⟩ := hSolD t
    exact ⟨(hc₁.sub hd₁).congr_deriv (by ring), (hc₂.sub hd₂).congr_deriv (by ring)⟩
  have hZero : ∀ t, ‖c₁ t - d₁ t‖ ^ 2 + ‖c₂ t - d₂ t‖ ^ 2 = 0 := by
    intro t
    rw [landauZener_norm_conserved hDiff t₀ t, hInit₁, hInit₂]
    simp
  have hSplit : ∀ t, ‖c₁ t - d₁ t‖ = 0 ∧ ‖c₂ t - d₂ t‖ = 0 := by
    intro t
    have hSum := hZero t
    have hA := sq_nonneg (‖c₁ t - d₁ t‖)
    have hB := sq_nonneg (‖c₂ t - d₂ t‖)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp (by linarith),
      pow_eq_zero_iff two_ne_zero |>.mp (by linarith)⟩
  exact ⟨funext fun t => sub_eq_zero.mp (norm_eq_zero.mp (hSplit t).1),
    funext fun t => sub_eq_zero.mp (norm_eq_zero.mp (hSplit t).2)⟩

private lemma hasDerivAt_lzPhase (hbar alpha t : ℝ) :
    HasDerivAt (lzPhase hbar alpha) ((alpha : ℂ) * t / (2 * hbar)) t := by
  have hId : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := hasDerivAt_id t |>.ofReal_comp
  have h := ((hId.pow 2).const_mul (alpha : ℂ)).div_const (4 * (hbar : ℂ))
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, mul_one]
  ring

/-- Interaction picture: removing the diabatic phases `e^{∓iθ}` leaves only the
coupling, multiplied by the oscillating factor `e^{±2iθ}`. -/
theorem landauZener_interactionPicture {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (t : ℝ) :
    HasDerivAt (fun s => cexp (I * lzPhase hbar alpha s) * c₁ s)
        (-(I * V / hbar) * (cexp (2 * I * lzPhase hbar alpha t) *
          (cexp (-(I * lzPhase hbar alpha t)) * c₂ t))) t ∧
    HasDerivAt (fun s => cexp (-(I * lzPhase hbar alpha s)) * c₂ s)
        (-(I * V / hbar) * (cexp (-(2 * I * lzPhase hbar alpha t)) *
          (cexp (I * lzPhase hbar alpha t) * c₁ t))) t := by
  obtain ⟨h₁, h₂⟩ := hSol t
  have hθ := hasDerivAt_lzPhase hbar alpha t
  set θ := lzPhase hbar alpha t
  have hE₁ : cexp (2 * I * θ) * cexp (-(I * θ)) = cexp (I * θ) := by
    rw [← Complex.exp_add]; ring_nf
  have hE₂ : cexp (-(2 * I * θ)) * cexp (I * θ) = cexp (-(I * θ)) := by
    rw [← Complex.exp_add]; ring_nf
  constructor
  · refine ((hθ.const_mul I).cexp.mul h₁).congr_deriv ?_
    linear_combination (I * V / hbar * c₂ t) * hE₁
  · refine ((hθ.const_mul I).neg.cexp.mul h₂).congr_deriv ?_
    linear_combination (I * V / hbar * c₁ t) * hE₂

/-- Duhamel form of the interaction-picture equation for the transition amplitude
`a₂ = e^{−iθ} c₂`; replacing `a₁` by `1` on the right is first-order perturbation theory. -/
theorem landauZener_duhamel {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (T₀ T : ℝ) :
    cexp (-(I * lzPhase hbar alpha T)) * c₂ T - cexp (-(I * lzPhase hbar alpha T₀)) * c₂ T₀ =
      -(I * V / hbar) * ∫ s in T₀..T,
        cexp (-(2 * I * lzPhase hbar alpha s)) * (cexp (I * lzPhase hbar alpha s) * c₁ s) := by
  have hc₁ : Continuous c₁ :=
    continuous_iff_continuousAt.2 fun t => (hSol t).1.continuousAt
  have hθ : Continuous (lzPhase hbar alpha) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_lzPhase hbar alpha t).continuousAt
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (landauZener_interactionPicture hSol s).2) ?_).symm
  exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma lz_exponent {hbar : ℝ} (hHbar : hbar ≠ 0) (alpha ε t : ℝ) :
    -(ε : ℂ) * (t : ℂ) ^ 2 + -(2 * I * lzPhase hbar alpha t) =
      -((ε : ℂ) + I * ((alpha / (2 * hbar) : ℝ) : ℂ)) * (t : ℂ) ^ 2 := by
  have hH : (hbar : ℂ) ≠ 0 := by exact_mod_cast hHbar
  simp only [lzPhase]
  push_cast
  field_simp
  ring

private lemma lz_mem_slitPlane {κ : ℝ} (hκ : κ ≠ 0) :
    (π : ℂ) / (I * (κ : ℂ)) ∈ slitPlane := by
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hEq : (π : ℂ) / (I * (κ : ℂ)) = ((-(π / κ) : ℝ) : ℂ) * I := by
    rw [div_eq_iff (mul_ne_zero I_ne_zero hκc)]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [mem_slitPlane_iff, hEq]
  right
  simp [hκ, Real.pi_ne_zero]

/-- The Fresnel integral `∫ e^{−iαt²/(2ħ)} dt`, regularized by adiabatic switching
`e^{−εt²}`, equals a complex Gaussian integral for `ε > 0` and converges as `ε → 0⁺`
to `(π / (iα/(2ħ)))^{1/2}`. -/
theorem landauZener_fresnel_limit {hbar alpha : ℝ} (hHbar : 0 < hbar) (hAlpha : alpha ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ,
        cexp (-(ε : ℂ) * (t : ℂ) ^ 2) * cexp (-(2 * I * lzPhase hbar alpha t)))
      (𝓝[>] 0) (𝓝 (((π : ℂ) / (I * ((alpha / (2 * hbar) : ℝ) : ℂ))) ^ (1 / 2 : ℂ))) := by
  have hκne : alpha / (2 * hbar) ≠ 0 := div_ne_zero hAlpha (by positivity)
  generalize hκ : alpha / (2 * hbar) = κ at hκne
  have hEval : ∀ ε : ℝ, 0 < ε → (∫ t : ℝ,
      cexp (-(ε : ℂ) * (t : ℂ) ^ 2) * cexp (-(2 * I * lzPhase hbar alpha t))) =
      ((π : ℂ) / ((ε : ℂ) + I * (κ : ℂ))) ^ (1 / 2 : ℂ) := by
    intro ε hε
    have hRe : 0 < ((ε : ℂ) + I * (κ : ℂ)).re := by simpa using hε
    rw [← integral_gaussian_complex hRe]
    congr 1
    funext t
    rw [← Complex.exp_add, lz_exponent hHbar.ne', hκ]
  have hDen : (((0 : ℝ) : ℂ) + I * (κ : ℂ)) ≠ 0 := by simpa using hκne
  have hInner : ContinuousAt (fun ε : ℝ => (π : ℂ) / ((ε : ℂ) + I * (κ : ℂ))) 0 :=
    ContinuousAt.div (f := fun _ : ℝ => (π : ℂ)) (g := fun ε : ℝ => (ε : ℂ) + I * (κ : ℂ))
      continuousAt_const (Complex.continuous_ofReal.add continuous_const).continuousAt hDen
  have hSlit : (fun ε : ℝ => (π : ℂ) / ((ε : ℂ) + I * (κ : ℂ))) 0 ∈ slitPlane := by
    simpa using lz_mem_slitPlane hκne
  have hCont : ContinuousAt
      (fun ε : ℝ => ((π : ℂ) / ((ε : ℂ) + I * (κ : ℂ))) ^ (1 / 2 : ℂ)) 0 :=
    ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) (continuousAt_cpow_const hSlit) hInner
  have hLim := hCont.tendsto
  simp only [Complex.ofReal_zero, zero_add] at hLim
  refine (tendsto_nhdsWithin_of_tendsto_nhds hLim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hEval ε hε).symm

/-- Weak-coupling Landau–Zener: the first-order transition probability, with the adiabatic
switching removed (`ε → 0⁺`), equals `2πV²/(ħ|α|)`. -/
theorem landauZener_firstOrder_transitionProbability {hbar alpha : ℝ} (hHbar : 0 < hbar)
    (hAlpha : alpha ≠ 0) (V : ℝ) :
    Tendsto (fun ε : ℝ => ‖lzFirstOrderAmplitude hbar alpha V ε‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * π * V ^ 2 / (hbar * |alpha|))) := by
  have hAmp := (tendsto_const_nhds (x := -(I * V / hbar))).mul
    (landauZener_fresnel_limit hHbar hAlpha)
  have hNorm := (hAmp.norm).pow 2
  have hValue : ‖-(I * V / hbar) *
      ((π : ℂ) / (I * ((alpha / (2 * hbar) : ℝ) : ℂ))) ^ (1 / 2 : ℂ)‖ ^ 2 =
      2 * π * V ^ 2 / (hbar * |alpha|) := by
    rw [norm_mul, mul_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
    rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_neg, norm_div, norm_mul,
      norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hHbar, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * hbar)]
    have hA : 0 < |alpha| := abs_pos.mpr hAlpha
    rw [div_pow, sq_abs]
    field_simp
  rw [← hValue]
  exact hNorm

end Coelestis.ExcitedStates
