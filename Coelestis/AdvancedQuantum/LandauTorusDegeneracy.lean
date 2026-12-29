import Coelestis.AdvancedQuantum.LandauMagneticTranslation
import Coelestis.AdvancedQuantum.LandauTorusLowestClassification
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# QA-19 · Degeneracy of every Landau level on the flux-`N` torus

**Theory.** A spinless particle of charge `e > 0` and mass `m > 0` in the plane, in a uniform
field `B > 0`, Landau gauge `A = (0, B x)` (`α = 0` in `LandauLevels`). The torus is the
rectangle `Lx × Ly` with the magnetic-periodic boundary conditions `T_(Lx,0) ψ = ψ`,
`T_(0,Ly) ψ = ψ` of QA-46's magnetic translations, and the flux through it is an integer number of
flux quanta, `e B Lx Ly = 2π ħ N` (that is, `e B · area = N h`). The state space of level `n` is
`landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`: the `C^∞` solutions of
`H ψ = ħ ω_c (n + 1/2) ψ` on the plane satisfying both boundary conditions.

**Result.** Every Landau level has exactly `N` linearly independent states, so the degeneracy per
unit area is `N / (Lx Ly) = e B / h` (`landau_torus_degeneracy`).

**Proof.** Upper bound: a state of the lowest level is annihilated by the lowering operator `a`
(the `y`-Fourier coefficients of `a ψ` would otherwise grow like `e^{κ j²}` along the flux shift,
contradicting their boundedness); hence each Fourier coefficient is a Gaussian centred at the
guiding centre, the coefficients satisfy QA-51's shift law, and the map to QA-51's lowest Fourier
profiles (dimension `N`) is injective by uniqueness of Fourier coefficients on the circle.
Lower bound: the `N` explicit theta-function states `e^{−βx²} e^{2π r z/Ly} ϑ(i(r Lx − N z)/Ly,
i N Lx/Ly)`, `z = x + i y`, `r < N`, built from Mathlib's `jacobiTheta₂`, are smooth, annihilated by
`a`, magnetic-periodic, and eigenvectors of the translation `y ↦ y + Ly/N` with the distinct
eigenvalues `e^{2πi r/N}`, hence independent. QA-46's ladder isomorphism carries the count to
every level.

**Not covered.** The `L²(torus)` Hilbert space, self-adjointness of the torus Hamiltonian and its
spectral projections (this is a count of smooth eigenfunctions), other gauges and general lattices
or nontrivial multipliers `χ`, and the spin Zeeman term.

Catalogue: QA-19 (builds on QA-46 and QA-51).
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter
open scoped ContDiff Topology Real Interval

namespace Coelestis.AdvancedQuantum

/-! ## Theta-function states on the flux-`N` torus -/

section Theta

variable {N : ℕ} {Lx Ly β : ℝ}

/-- Modular parameter `τ = i N Lx / Ly` of the torus theta functions. -/
private noncomputable def ltTau (N : ℕ) (Lx Ly : ℝ) : ℂ := I * ((N * Lx / Ly : ℝ) : ℂ)

/-- Argument `w_r(z) = i (r Lx − N z) / Ly` of the `r`-th theta function. -/
private noncomputable def ltArg (N : ℕ) (Lx Ly : ℝ) (r : ℕ) (z : ℂ) : ℂ :=
  I * ((r : ℂ) * Lx - N * z) / Ly

/-- Holomorphic factor `e^{2π r z / Ly} ϑ(w_r(z), τ)`. -/
private noncomputable def ltHolo (N : ℕ) (Lx Ly : ℝ) (r : ℕ) (z : ℂ) : ℂ :=
  cexp (2 * π * r * z / Ly) * jacobiTheta₂ (ltArg N Lx Ly r z) (ltTau N Lx Ly)

/-- Lowest-level torus state `e^{−β x²} e^{2π r z / Ly} ϑ(w_r(z), τ)`, `z = x + i y`. -/
private noncomputable def ltState (β : ℝ) (N : ℕ) (Lx Ly : ℝ) (r : ℕ) : ℝ → ℝ → ℂ :=
  fun x y => ((Real.exp (-β * x ^ 2) : ℝ) : ℂ) * ltHolo N Lx Ly r (x + y * I)

private lemma ltTau_im_pos (hN : 0 < N) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    0 < (ltTau N Lx Ly).im := by
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN
  simp only [ltTau, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
  positivity

private lemma ltHolo_differentiable (hτ : 0 < (ltTau N Lx Ly).im) (r : ℕ) :
    Differentiable ℂ (ltHolo N Lx Ly r) := by
  intro z
  have h1 : DifferentiableAt ℂ (fun z : ℂ => cexp (2 * π * r * z / Ly)) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z => ltArg N Lx Ly r z) z := by
    unfold ltArg; fun_prop
  exact h1.mul ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z h2)

private lemma ltState_contDiff (hτ : 0 < (ltTau N Lx Ly).im) (r : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (ltState β N Lx Ly r)) := by
  have hH : ContDiff ℂ ∞ (ltHolo N Lx Ly r) := (ltHolo_differentiable hτ r).contDiff
  have hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) :=
    (ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((Real.exp (-β * p.1 ^ 2) : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.pow 2)))
  exact hG.mul ((hH.restrict_scalars ℝ).comp hL)

private lemma gauss_hasDerivAt (β x : ℝ) :
    HasDerivAt (fun x' : ℝ => ((Real.exp (-β * x' ^ 2) : ℝ) : ℂ))
      (((-2 * β * x : ℝ) : ℂ) * ((Real.exp (-β * x ^ 2) : ℝ) : ℂ)) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul (-β)).exp).ofReal_comp
  convert h using 1
  push_cast
  ring

/-- The theta states are annihilated by the Landau-gauge lowering operator. -/
private lemma ltState_ladderLower {e B : ℝ} (hβ : e * B = 2 * β * (ℏ : ℝ))
    (hτ : 0 < (ltTau N Lx Ly).im) (r : ℕ) :
    ladderLower 0 e B (ltState β N Lx Ly r) = 0 := by
  have hD := ltHolo_differentiable hτ r
  funext x y
  have hHz : HasDerivAt (ltHolo N Lx Ly r) (deriv (ltHolo N Lx Ly r) ((x : ℂ) + (y : ℂ) * I))
      ((x : ℂ) + (y : ℂ) * I) := (hD _).hasDerivAt
  have hx : HasDerivAt (fun x' : ℝ => ltState β N Lx Ly r x' y)
      (((-2 * β * x : ℝ) : ℂ) * ((Real.exp (-β * x ^ 2) : ℝ) : ℂ) *
          ltHolo N Lx Ly r ((x : ℂ) + (y : ℂ) * I) +
        ((Real.exp (-β * x ^ 2) : ℝ) : ℂ) *
          deriv (ltHolo N Lx Ly r) ((x : ℂ) + (y : ℂ) * I)) x := by
    have h1 : HasDerivAt (fun w : ℂ => ltHolo N Lx Ly r (w + (y : ℂ) * I))
        (deriv (ltHolo N Lx Ly r) ((x : ℂ) + (y : ℂ) * I)) (x : ℂ) :=
      hHz.comp_add_const (x : ℂ) ((y : ℂ) * I)
    exact (gauss_hasDerivAt β x).mul h1.comp_ofReal
  have hy : HasDerivAt (fun y' : ℝ => ltState β N Lx Ly r x y')
      (((Real.exp (-β * x ^ 2) : ℝ) : ℂ) *
        (deriv (ltHolo N Lx Ly r) ((x : ℂ) + (y : ℂ) * I) * (1 * I))) y := by
    have hlin : HasDerivAt (fun w : ℂ => (x : ℂ) + id w * I) (1 * I) (y : ℂ) :=
      ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
    have h1 : HasDerivAt (ltHolo N Lx Ly r ∘ fun w : ℂ => (x : ℂ) + id w * I)
        (deriv (ltHolo N Lx Ly r) ((x : ℂ) + (y : ℂ) * I) * (1 * I)) (y : ℂ) :=
      hHz.comp (y : ℂ) hlin
    exact h1.comp_ofReal.const_mul _
  have hβc : (e : ℂ) * B = 2 * β * (ℏ : ℝ) := by exact_mod_cast hβ
  simp only [ladderLower, kineticX_apply_of_hasDerivAt hx, kineticY_apply_of_hasDerivAt hy,
    Pi.zero_apply]
  simp only [ltState]
  generalize ((Real.exp (-β * x ^ 2) : ℝ) : ℂ) = g
  generalize deriv (ltHolo N Lx Ly r) ((x : ℂ) + (y : ℂ) * I) = d
  generalize ltHolo N Lx Ly r ((x : ℂ) + (y : ℂ) * I) = h
  push_cast
  linear_combination
    (-(ladderScale e B : ℂ) * I * (ℏ : ℝ) * g * d) * I_sq +
    (-(ladderScale e B : ℂ) * I * x * g * h) * hβc

/-- The theta states lie in the smooth lowest Landau level. -/
private lemma ltState_mem_level {m e B : ℝ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hβ : e * B = 2 * β * (ℏ : ℝ)) (hτ : 0 < (ltTau N Lx Ly).im) (r : ℕ) :
    ltState β N Lx Ly r ∈ landauLevelSpace 0 m e B 0 := by
  refine (mem_landauLevelSpace_iff_number hMass hCharge hField 0).2
    ⟨ltState_contDiff hτ r, ?_⟩
  rw [ltState_ladderLower hβ hτ r]
  have h := ladderRaise_smul (α := 0) (e := e) (B := B) (0 : ℂ) (ltState β N Lx Ly r)
  rw [zero_smul, zero_smul] at h
  rw [h, Nat.cast_zero, zero_smul]

/-- Translation by `Ly / N` in `y` multiplies the `r`-th state by `ζ^r`, `ζ = e^{2πi/N}`. -/
private lemma ltState_yshift (hN : N ≠ 0) (hLy : Ly ≠ 0) (r : ℕ) (x y : ℝ) :
    ltState β N Lx Ly r x (y + Ly / N) =
      cexp (2 * π * I / N) ^ r * ltState β N Lx Ly r x y := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hLy' : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.2 hLy
  have harg : ltArg N Lx Ly r ((x : ℂ) + ((y + Ly / N : ℝ) : ℂ) * I) =
      ltArg N Lx Ly r ((x : ℂ) + (y : ℂ) * I) + 1 := by
    have hNL : (N : ℂ) * ((Ly : ℂ) / N) / Ly = 1 := by field_simp
    unfold ltArg
    push_cast
    linear_combination (-(N : ℂ) * ((Ly : ℂ) / N) / Ly) * I_sq + hNL
  have hexp : cexp (2 * π * r * ((x : ℂ) + ((y + Ly / N : ℝ) : ℂ) * I) / Ly) =
      cexp (2 * π * I / N) ^ r * cexp (2 * π * r * ((x : ℂ) + (y : ℂ) * I) / Ly) := by
    have hLL : (Ly : ℂ) / Ly = 1 := div_self hLy'
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (2 * π * r * I / N) * hLL
  simp only [ltState, ltHolo]
  rw [harg, jacobiTheta₂_add_left, hexp]
  ring

private lemma ltState_yshift_iter (hN : N ≠ 0) (hLy : Ly ≠ 0) (r : ℕ) (x : ℝ) :
    ∀ (k : ℕ) (y : ℝ), ltState β N Lx Ly r x (y + k * (Ly / N)) =
      (cexp (2 * π * I / N) ^ r) ^ k * ltState β N Lx Ly r x y := by
  intro k
  induction k with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    rw [show y + ((k + 1 : ℕ) : ℝ) * (Ly / N) = (y + k * (Ly / N)) + Ly / N by push_cast; ring,
      ltState_yshift hN hLy r x, ih, pow_succ]
    ring

/-- The states are periodic in `y` with period `Ly`. -/
private lemma ltState_yperiod (hN : N ≠ 0) (hLy : Ly ≠ 0) (r : ℕ) (x y : ℝ) :
    ltState β N Lx Ly r x (y + Ly) = ltState β N Lx Ly r x y := by
  have h := ltState_yshift_iter (β := β) (Lx := Lx) hN hLy r x N y
  have hNL : (N : ℝ) * (Ly / N) = Ly := by
    field_simp
  have hroot : (cexp (2 * π * I / N) ^ r) ^ N = 1 := by
    rw [← pow_mul, mul_comm r N, pow_mul, (Complex.isPrimitiveRoot_exp N hN).pow_eq_one, one_pow]
  rwa [hNL, hroot, one_mul] at h

/-- Translation by `Lx` in `x` produces the Landau-gauge magnetic phase. -/
private lemma ltState_xshift (hLy : Ly ≠ 0)
    (hFlux : β * Lx = π * N / Ly) (r : ℕ) (x y : ℝ) :
    cexp (I * ((2 * π * N / Ly * y : ℝ) : ℂ)) * ltState β N Lx Ly r (x - Lx) y =
      ltState β N Lx Ly r x y := by
  have hLy' : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.2 hLy
  have harg : ltArg N Lx Ly r (((x - Lx : ℝ) : ℂ) + (y : ℂ) * I) =
      ltArg N Lx Ly r ((x : ℂ) + (y : ℂ) * I) + ltTau N Lx Ly := by
    simp only [ltArg, ltTau]
    push_cast
    ring
  have hFc : (β : ℂ) * Lx = π * N / Ly := by exact_mod_cast hFlux
  have hE : cexp (I * ((2 * π * N / Ly * y : ℝ) : ℂ)) *
      (cexp ((-β * (x - Lx) ^ 2 : ℝ) : ℂ) *
        (cexp (2 * π * r * (((x - Lx : ℝ) : ℂ) + (y : ℂ) * I) / Ly) *
          cexp (-π * I * (ltTau N Lx Ly + 2 * ltArg N Lx Ly r ((x : ℂ) + (y : ℂ) * I))))) =
      cexp ((-β * x ^ 2 : ℝ) : ℂ) * cexp (2 * π * r * ((x : ℂ) + (y : ℂ) * I) / Ly) := by
    simp only [← Complex.exp_add]
    congr 1
    simp only [ltArg, ltTau]
    push_cast
    linear_combination (2 * (x : ℂ) - Lx) * hFc +
      (-(π : ℂ) * N * Lx / Ly - 2 * π * (r * Lx - N * x) / Ly + I * 2 * π * N * y / Ly) * I_sq
  simp only [ltState, ltHolo]
  rw [harg, jacobiTheta₂_add_left', Complex.ofReal_exp, Complex.ofReal_exp]
  linear_combination (jacobiTheta₂ (ltArg N Lx Ly r ((x : ℂ) + (y : ℂ) * I)) (ltTau N Lx Ly)) * hE

/-- `ϑ(0, i t) ≠ 0` for `t > 0`: its real part is a sum of positive terms with constant term `1`. -/
private lemma jacobiTheta₂_zero_imag_ne_zero {t : ℝ} (ht : 0 < t) :
    jacobiTheta₂ 0 (I * (t : ℂ)) ≠ 0 := by
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hs := Complex.reCLM.hasSum (hasSum_jacobiTheta₂_term 0 hτ)
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n 0 (I * (t : ℂ)) =
      ((Real.exp (-π * n ^ 2 * t) : ℝ) : ℂ) := by
    intro n
    rw [jacobiTheta₂_term, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * (n : ℂ) ^ 2 * t) * I_sq
  simp only [hterm, Complex.reCLM_apply, Complex.ofReal_re] at hs
  have hle := le_hasSum hs 0 (fun j _ => (Real.exp_pos _).le)
  intro h
  rw [h] at hle
  simp at hle
  linarith

/-- The `r`-th state is nonzero: at `x = r Lx / N`, `y = 0` the theta argument vanishes. -/
private lemma ltState_ne_zero (hN : 0 < N) (hLx : 0 < Lx) (hLy : 0 < Ly) (r : ℕ) :
    ltState β N Lx Ly r ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h (r * Lx / N)) 0
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have harg : ltArg N Lx Ly r (((r * Lx / N : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) = 0 := by
    unfold ltArg
    push_cast
    field_simp
    ring
  have hθ : jacobiTheta₂ 0 (ltTau N Lx Ly) ≠ 0 := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 hN
    exact jacobiTheta₂_zero_imag_ne_zero (by positivity)
  simp only [ltState, ltHolo, Pi.zero_apply] at h0
  rw [harg] at h0
  have hG : ((Real.exp (-β * (r * Lx / N) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.exp_pos _).ne'
  exact mul_ne_zero hG (mul_ne_zero (Complex.exp_ne_zero _) hθ) h0

end Theta


noncomputable def ltdFreq (Ly : ℝ) (k : ℤ) : ℝ := 2 * π * k / Ly

noncomputable def ltdWave (Ly : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  cexp (-(I * ((ltdFreq Ly k * t : ℝ) : ℂ)))

noncomputable def ltdCoeff (Ly : ℝ) (k : ℤ) (f : ℝ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * f x t

variable {Ly : ℝ}

lemma ltdWave_norm (k : ℤ) (t : ℝ) : ‖ltdWave Ly k t‖ = 1 := by
  simp [ltdWave, Complex.norm_exp]

lemma ltdWave_continuous (k : ℤ) : Continuous (ltdWave Ly k) := by
  unfold ltdWave; fun_prop

lemma ltdWave_hasDerivAt (k : ℤ) (t : ℝ) :
    HasDerivAt (ltdWave Ly k) (-(I * (ltdFreq Ly k : ℂ)) * ltdWave Ly k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((ltdFreq Ly k * t : ℝ) : ℂ)) (ltdFreq Ly k : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul (ltdFreq Ly k)).ofReal_comp
  have h2 := ((h1.const_mul I).neg).cexp
  rw [show -(I * (ltdFreq Ly k : ℂ)) * ltdWave Ly k t =
      cexp (-(I * ((ltdFreq Ly k * t : ℝ) : ℂ))) * -(I * (ltdFreq Ly k : ℂ)) by
    unfold ltdWave; ring]
  exact h2

lemma ltdWave_period (hLy : Ly ≠ 0) (k : ℤ) (t : ℝ) :
    ltdWave Ly k (t + Ly) = ltdWave Ly k t := by
  have hLy' : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.2 hLy
  unfold ltdWave ltdFreq
  have hEq : (-(I * ((2 * π * k / Ly * (t + Ly) : ℝ) : ℂ))) =
      -(I * ((2 * π * k / Ly * t : ℝ) : ℂ)) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [hEq, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma ltdWave_zero (k : ℤ) : ltdWave Ly k 0 = 1 := by
  simp [ltdWave]

lemma ltdWave_mul_shift (k N : ℤ) (t : ℝ) :
    ltdWave Ly k t * cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) = ltdWave Ly (k - N) t := by
  unfold ltdWave ltdFreq
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma slice_continuous {ψ : ℝ → ℝ → ℂ} (hψ : Continuous (Function.uncurry ψ)) (x : ℝ) :
    Continuous (fun t => ψ x t) :=
  hψ.comp (continuous_const.prodMk continuous_id)

/-- Derivative of a Fourier coefficient in the transverse variable. -/
private lemma ltdCoeff_hasDerivAt {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (k : ℤ) (x₀ : ℝ) :
    HasDerivAt (ltdCoeff Ly k ψ)
      (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x₀, t) (1, 0)) x₀ := by
  set D : ℝ × ℝ → ℂ := fun p => fderiv ℝ (Function.uncurry ψ) p (1, 0) with hD
  have hDc : Continuous D :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := Ly))
    ).exists_bound_of_continuousOn hDc.continuousOn
  have hcont : ∀ x, Continuous (fun t => ltdWave Ly k t * ψ x t) := fun x =>
    (ltdWave_continuous k).mul (slice_continuous hψ.continuous x)
  have hcont' : ∀ x, Continuous (fun t => ltdWave Ly k t * D (x, t)) := fun x =>
    (ltdWave_continuous k).mul (hDc.comp (continuous_const.prodMk continuous_id))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x t => ltdWave Ly k t * ψ x t) (F' := fun x t => ltdWave Ly k t * D (x, t))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (bound := fun _ => M) (a := 0) (b := Ly)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont x₀).intervalIntegrable _ _)
    ((hcont' x₀).aestronglyMeasurable)
    (ae_of_all _ fun t ht x hx => by
      rw [norm_mul, ltdWave_norm, one_mul]
      exact hM (x, t) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ x _ =>
      (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, t))).const_mul (ltdWave Ly k t))
  exact key.2

/-- Fourier coefficient of a `y`-derivative of a `y`-periodic function. -/
private lemma ltdCoeff_sliceY {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hLy : 0 < Ly) (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (k : ℤ) (x : ℝ) :
    ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1) =
      (I * (ltdFreq Ly k : ℂ)) * ltdCoeff Ly k ψ x := by
  have hDc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry ψ) p (0, 1)) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := Ly)
    (u := ltdWave Ly k) (u' := fun t => -(I * (ltdFreq Ly k : ℂ)) * ltdWave Ly k t)
    (v := fun t => ψ x t) (v' := fun t => fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1))
    (fun t _ => ltdWave_hasDerivAt k t)
    (fun t _ => hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, t)))
    ((continuous_const.mul (ltdWave_continuous k)).intervalIntegrable _ _)
    ((hDc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  rw [hparts]
  have hLyp : ltdWave Ly k Ly = 1 := by
    simpa [ltdWave_zero] using ltdWave_period (Ly := Ly) hLy.ne' k 0
  have hψp : ψ x Ly = ψ x 0 := by simpa using hper x 0
  rw [hLyp, hψp, ltdWave_zero, sub_self, zero_sub, ltdCoeff]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Fourier coefficients of a magnetic-covariant function shift by the flux. -/
lemma ltdCoeff_shift {ψ : ℝ → ℝ → ℂ} {Lx : ℝ} (N : ℤ)
    (hcov : ∀ x t, ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x - Lx) t)
    (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k ψ x = ltdCoeff Ly (k - N) ψ (x - Lx) := by
  unfold ltdCoeff
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [hcov x t, ← mul_assoc, ltdWave_mul_shift]

/-- Fourier coefficients at a fixed transverse position are bounded uniformly in the label. -/
lemma ltdCoeff_bounded {ψ : ℝ → ℝ → ℂ} (hψ : Continuous (Function.uncurry ψ)) (x : ℝ) :
    ∃ M, ∀ k : ℤ, ‖ltdCoeff Ly k ψ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := Ly)).exists_bound_of_continuousOn
    (slice_continuous hψ x).continuousOn
  refine ⟨C * |Ly - 0|, fun k => ?_⟩
  unfold ltdCoeff
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [norm_mul, ltdWave_norm, one_mul]
  exact hC t (uIoc_subset_uIcc ht)

/-- A continuous periodic function with vanishing Fourier coefficients is zero. -/
lemma ltd_eq_zero_of_coeff (hLy : 0 < Ly) {g : ℝ → ℂ} (hg : Continuous g)
    (hper : ∀ t, g (t + Ly) = g t)
    (hc : ∀ k : ℤ, ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t = 0) : g = 0 := by
  have hcoef : ∀ k : ℤ, AddCircle.fourierCoeffOn hLy g k = 0 := by
    intro k
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have hint : ∫ t in (0:ℝ)..Ly, AddCircle.fourier (-k) (t : AddCircle (Ly - 0)) • g t =
        ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [smul_eq_mul]
      congr 1
      rw [AddCircle.fourier_coe_apply, ltdWave, ltdFreq]
      congr 1
      push_cast
      rw [sub_zero]
      have hLy' : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.2 hLy.ne'
      field_simp
    rw [hint, hc k, smul_zero]
  have hL2 : MemLp g 2 (volume.restrict (Ioc 0 Ly)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Ly)).exists_bound_of_continuousOn
      hg.continuousOn
    have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) Ly)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht => hC t (Ioc_subset_Icc_self ht)
  have hsum := AddCircle.hasSum_sq_fourierCoeffOn hLy hL2
  have hfun : (fun i : ℤ => ‖AddCircle.fourierCoeffOn hLy g i‖ ^ 2) = fun _ => 0 := by
    funext i; simp [hcoef i]
  rw [hfun] at hsum
  have hzero : (Ly - 0)⁻¹ • ∫ t in (0:ℝ)..Ly, ‖g t‖ ^ 2 = 0 := (hasSum_zero.unique hsum).symm
  have hInt : ∫ t in (0:ℝ)..Ly, ‖g t‖ ^ 2 = 0 := by
    rcases smul_eq_zero.1 hzero with h | h
    · exact absurd h (inv_ne_zero (by linarith))
    · exact h
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hLy.le
    (ae_of_all _ fun t => by show (0:ℝ) ≤ ‖g t‖ ^ 2; positivity)
    ((hg.norm.pow 2).intervalIntegrable _ _)).1 hInt
  have hEqOn := Measure.eqOn_Ioc_of_ae_eq volume hae (hg.norm.pow 2).continuousOn
    continuous_const.continuousOn
  have hIoc : ∀ t ∈ Ioc 0 Ly, g t = 0 := fun t ht => by
    have := hEqOn ht
    simpa using this
  funext t
  obtain ⟨s, hs, hts⟩ := Function.Periodic.exists_mem_Ico₀ (c := Ly) (f := g) hper hLy t
  rw [hts, Pi.zero_apply]
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · rw [← h0, ← hper 0, zero_add]
    exact hIoc Ly ⟨hLy, le_rfl⟩
  · exact hIoc s ⟨hpos, hs.2.le⟩


/-! ## Fourier coefficients of the ladder operators in the Landau gauge -/

section Ladder

variable {e B : ℝ} {ψ : ℝ → ℝ → ℂ}

private lemma ladderScale_ne_zero (hCharge : 0 < e) (hField : 0 < B) :
    (ladderScale e B : ℂ) ≠ 0 := by
  have : 0 < ladderScale e B := by
    unfold ladderScale
    have := ℏ_pos
    exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  exact ofReal_ne_zero.2 this.ne'

private lemma ltdCoeff_ladderLower (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hLy : 0 < Ly)
    (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k (ladderLower 0 e B ψ) x = (ladderScale e B : ℂ) *
      (-(I * (ℏ : ℝ)) * (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0))
        + ((ℏ : ℝ) : ℂ) * (I * (ltdFreq Ly k : ℂ)) * ltdCoeff Ly k ψ x
        - I * ((e * B * x : ℝ) : ℂ) * ltdCoeff Ly k ψ x) := by
  have hDx : Continuous (fun t => ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) :=
    (ltdWave_continuous k).mul (((hψ.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).comp (continuous_const.prodMk continuous_id))
  have hDy : Continuous (fun t => ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1)) :=
    (ltdWave_continuous k).mul (((hψ.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).comp (continuous_const.prodMk continuous_id))
  have hP : Continuous (fun t => ltdWave Ly k t * ψ x t) :=
    (ltdWave_continuous k).mul (slice_continuous hψ.continuous x)
  have hpt : ∀ t, ltdWave Ly k t * ladderLower 0 e B ψ x t =
      ((ladderScale e B : ℂ) * -(I * (ℏ : ℝ))) *
          (ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) +
        ((ladderScale e B : ℂ) * ((ℏ : ℝ) : ℂ)) *
          (ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1)) +
        (-((ladderScale e B : ℂ) * I * ((e * B * x : ℝ) : ℂ))) * (ltdWave Ly k t * ψ x t) := by
    intro t
    simp only [ladderLower, kineticX_apply 0 e B hψ, kineticY_apply 0 e B hψ]
    push_cast
    linear_combination (-(ladderScale e B : ℂ) * ltdWave Ly k t *
      fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1) * ((ℏ : ℝ) : ℂ)) * I_sq
  unfold ltdCoeff
  rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ltdCoeff_sliceY hψ hLy hper k x]
  · unfold ltdCoeff
    ring
  · exact (hDx.const_mul _).intervalIntegrable _ _
  · exact (hDy.const_mul _).intervalIntegrable _ _
  · exact ((hDx.const_mul _).add (hDy.const_mul _)).intervalIntegrable _ _
  · exact (hP.const_mul _).intervalIntegrable _ _

private lemma ltdCoeff_ladderRaise (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hLy : 0 < Ly)
    (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k (ladderRaise 0 e B ψ) x = (ladderScale e B : ℂ) *
      (-(I * (ℏ : ℝ)) * (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0))
        - ((ℏ : ℝ) : ℂ) * (I * (ltdFreq Ly k : ℂ)) * ltdCoeff Ly k ψ x
        + I * ((e * B * x : ℝ) : ℂ) * ltdCoeff Ly k ψ x) := by
  have hDx : Continuous (fun t => ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) :=
    (ltdWave_continuous k).mul (((hψ.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).comp (continuous_const.prodMk continuous_id))
  have hDy : Continuous (fun t => ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1)) :=
    (ltdWave_continuous k).mul (((hψ.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).comp (continuous_const.prodMk continuous_id))
  have hP : Continuous (fun t => ltdWave Ly k t * ψ x t) :=
    (ltdWave_continuous k).mul (slice_continuous hψ.continuous x)
  have hpt : ∀ t, ltdWave Ly k t * ladderRaise 0 e B ψ x t =
      ((ladderScale e B : ℂ) * -(I * (ℏ : ℝ))) *
          (ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) +
        (-((ladderScale e B : ℂ) * ((ℏ : ℝ) : ℂ))) *
          (ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1)) +
        ((ladderScale e B : ℂ) * I * ((e * B * x : ℝ) : ℂ)) * (ltdWave Ly k t * ψ x t) := by
    intro t
    simp only [ladderRaise, kineticX_apply 0 e B hψ, kineticY_apply 0 e B hψ]
    push_cast
    linear_combination ((ladderScale e B : ℂ) * ltdWave Ly k t *
      fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1) * ((ℏ : ℝ) : ℂ)) * I_sq
  unfold ltdCoeff
  rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ltdCoeff_sliceY hψ hLy hper k x]
  · unfold ltdCoeff
    ring
  · exact (hDx.const_mul _).intervalIntegrable _ _
  · exact (hDy.const_mul _).intervalIntegrable _ _
  · exact ((hDx.const_mul _).add (hDy.const_mul _)).intervalIntegrable _ _
  · exact (hP.const_mul _).intervalIntegrable _ _

/-- If the coefficients of `aψ` vanish, the coefficient of `ψ` solves the Gaussian equation. -/
private lemma lower_coeff_ode (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hLy : 0 < Ly)
    (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (hCharge : 0 < e) (hField : 0 < B) (k : ℤ)
    (hzero : ∀ x, ltdCoeff Ly k (ladderLower 0 e B ψ) x = 0) (x : ℝ) :
    HasDerivAt (ltdCoeff Ly k ψ)
      ((↑(-2 * (e * B / (ℏ : ℝ) / 2) * (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) *
        ltdCoeff Ly k ψ x) x := by
  refine (ltdCoeff_hasDerivAt hψ k x).congr_deriv ?_
  have h0 := hzero x
  rw [ltdCoeff_ladderLower hψ hLy hper k x] at h0
  have h := (mul_eq_zero.1 h0).resolve_left (ladderScale_ne_zero hCharge hField)
  have hħ : ((ℏ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ℏ_pos.ne'
  have hr : (↑(-2 * (e * B / (ℏ : ℝ) / 2) * (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) *
      ((ℏ : ℝ) : ℂ) = -((e * B * x : ℝ) : ℂ) + ((ℏ : ℝ) : ℂ) * (ltdFreq Ly k : ℂ) := by
    have hbe : e * B ≠ 0 := (mul_pos hCharge hField).ne'
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_neg, ← ofReal_add]
    congr 1
    unfold guidingCentre
    field_simp
    ring
  apply mul_left_cancel₀ hħ
  rw [show ((ℏ : ℝ) : ℂ) * ((↑(-2 * (e * B / (ℏ : ℝ) / 2) *
      (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) * ltdCoeff Ly k ψ x) =
      ((↑(-2 * (e * B / (ℏ : ℝ) / 2) * (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) *
        ((ℏ : ℝ) : ℂ)) * ltdCoeff Ly k ψ x by ring, hr]
  linear_combination I * h + (((ℏ : ℝ) : ℂ) *
      (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) -
      ((ℏ : ℝ) : ℂ) * (ltdFreq Ly k : ℂ) * ltdCoeff Ly k ψ x +
      ((e * B * x : ℝ) : ℂ) * ltdCoeff Ly k ψ x) * I_sq

/-- If the coefficients of `a†φ` vanish, the coefficient of `φ` solves the growing equation. -/
private lemma raise_coeff_ode (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hLy : 0 < Ly)
    (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (hCharge : 0 < e) (hField : 0 < B) (k : ℤ)
    (hzero : ∀ x, ltdCoeff Ly k (ladderRaise 0 e B ψ) x = 0) (x : ℝ) :
    HasDerivAt (ltdCoeff Ly k ψ)
      ((↑(-2 * (-(e * B / (ℏ : ℝ) / 2)) * (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) *
        ltdCoeff Ly k ψ x) x := by
  refine (ltdCoeff_hasDerivAt hψ k x).congr_deriv ?_
  have h0 := hzero x
  rw [ltdCoeff_ladderRaise hψ hLy hper k x] at h0
  have h := (mul_eq_zero.1 h0).resolve_left (ladderScale_ne_zero hCharge hField)
  have hħ : ((ℏ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ℏ_pos.ne'
  have hr : (↑(-2 * (-(e * B / (ℏ : ℝ) / 2)) * (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) *
      ((ℏ : ℝ) : ℂ) = ((e * B * x : ℝ) : ℂ) - ((ℏ : ℝ) : ℂ) * (ltdFreq Ly k : ℂ) := by
    have hbe : e * B ≠ 0 := (mul_pos hCharge hField).ne'
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_sub]
    congr 1
    unfold guidingCentre
    field_simp
  apply mul_left_cancel₀ hħ
  rw [show ((ℏ : ℝ) : ℂ) * ((↑(-2 * (-(e * B / (ℏ : ℝ) / 2)) *
      (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) * ltdCoeff Ly k ψ x) =
      ((↑(-2 * (-(e * B / (ℏ : ℝ) / 2)) * (x - guidingCentre e B (ltdFreq Ly k))) : ℂ) *
        ((ℏ : ℝ) : ℂ)) * ltdCoeff Ly k ψ x by ring, hr]
  linear_combination I * h + (((ℏ : ℝ) : ℂ) *
      (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) +
      ((ℏ : ℝ) : ℂ) * (ltdFreq Ly k : ℂ) * ltdCoeff Ly k ψ x -
      ((e * B * x : ℝ) : ℂ) * ltdCoeff Ly k ψ x) * I_sq

end Ladder


/-! ## The lowest covariant level on the rectangular torus -/

section Torus

variable {m e B Lx : ℝ} {N : ℕ}

lemma ltdCoeff_add {ψ φ : ℝ → ℝ → ℂ} (hψ : Continuous (Function.uncurry ψ))
    (hφ : Continuous (Function.uncurry φ)) (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k (ψ + φ) x = ltdCoeff Ly k ψ x + ltdCoeff Ly k φ x := by
  unfold ltdCoeff
  simp only [Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    (((ltdWave_continuous k).mul (slice_continuous hψ x)).intervalIntegrable _ _)
    (((ltdWave_continuous k).mul (slice_continuous hφ x)).intervalIntegrable _ _)

lemma ltdCoeff_smul {ψ : ℝ → ℝ → ℂ} (c : ℂ) (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k (c • ψ) x = c * ltdCoeff Ly k ψ x := by
  unfold ltdCoeff
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

private lemma ltdCoeff_zero (k : ℤ) (x : ℝ) : ltdCoeff Ly k (0 : ℝ → ℝ → ℂ) x = 0 := by
  simp [ltdCoeff]

lemma cov_period {φ : ℝ → ℝ → ℂ} {Ly : ℝ}
    (h : magneticTranslation 0 e B 0 Ly φ = φ) (x t : ℝ) : φ x (t + Ly) = φ x t := by
  have := congrFun (congrFun h x) (t + Ly)
  simp only [magneticTranslation, magneticPhase] at this
  simpa using this.symm

lemma cov_shift {φ : ℝ → ℝ → ℂ} (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    (h : magneticTranslation 0 e B Lx 0 φ = φ) (x t : ℝ) :
    φ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * φ (x - Lx) t := by
  have := congrFun (congrFun h x) t
  have hph : magneticPhase 0 e B Lx 0 x t = ltdFreq Ly N * t := by
    unfold magneticPhase ltdFreq
    have hħ : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'
    field_simp
    push_cast
    linear_combination t * hFlux
  simp only [magneticTranslation, hph, sub_zero] at this
  exact this.symm

private lemma center_shift (hCharge : 0 < e) (hField : 0 < B) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (j : ℤ) :
    guidingCentre e B (ltdFreq Ly (j + (N : ℤ))) = guidingCentre e B (ltdFreq Ly j) + Lx := by
  unfold guidingCentre ltdFreq
  have hbe : e * B ≠ 0 := (mul_pos hCharge hField).ne'
  have hL : Ly ≠ 0 := hLy.ne'
  push_cast
  field_simp
  linear_combination (-1 : ℝ) * hFlux

/-- Lattice of magnetic translations of the rectangular torus. -/
private abbrev torusLattice (Lx Ly : ℝ) : Set (ℝ × ℝ) := {(Lx, 0), (0, Ly)}

private lemma cov_of_mem {ψ : ℝ → ℝ → ℂ}
    (h : ψ ∈ magneticCovariantSpace 0 e B (torusLattice Lx Ly) (fun _ => 1)) :
    magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ := by
  refine ⟨?_, ?_⟩
  · simpa using h (Lx, 0) (by simp)
  · simpa using h (0, Ly) (by simp)

/-- A lowest-level state on the torus is annihilated by `a`: the growing solutions of
`a†φ = 0` are excluded by the bounded Fourier coefficients of the covariant function `aψ`. -/
private lemma ladderLower_eq_zero_of_mem (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0) :
    ladderLower 0 e B ψ = 0 := by
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hψ
  obtain ⟨hsm, hnum⟩ := (mem_landauLevelSpace_iff_number hMass hCharge hField 0).1 hlev
  have hsm2 := landauLadder_contDiff_two hsm
  obtain ⟨hTx, hTy⟩ := cov_of_mem hcov
  have hx : ∀ x y, DifferentiableAt ℝ (fun x' => ψ x' y) x := fun x y =>
    (hasDerivAt_sliceX (hasFDerivAt_uncurry hsm2 (x, y))).differentiableAt
  have hy : ∀ x y, DifferentiableAt ℝ (fun y' => ψ x y') y := fun x y =>
    (hasDerivAt_sliceY (hasFDerivAt_uncurry hsm2 (x, y))).differentiableAt
  set φ := ladderLower 0 e B ψ with hφdef
  have hφsm : ContDiff ℝ ∞ (Function.uncurry φ) := contDiff_ladderLower hsm
  have hφsm2 := landauLadder_contDiff_two hφsm
  have hφTx : magneticTranslation 0 e B Lx 0 φ = φ := by
    rw [hφdef, ← ladderLower_magneticTranslation hx hy, hTx]
  have hφTy : magneticTranslation 0 e B 0 Ly φ = φ := by
    rw [hφdef, ← ladderLower_magneticTranslation hx hy, hTy]
  have hφper := cov_period hφTy
  have hφcov := cov_shift hLy hFlux hφTx
  have hraise : ∀ k x, ltdCoeff Ly k (ladderRaise 0 e B φ) x = 0 := by
    intro k x
    rw [hφdef, hnum, Nat.cast_zero, zero_smul, ltdCoeff_zero]
  -- every coefficient of `φ` is a growing Gaussian
  have hgrow : ∀ k x, ltdCoeff Ly k φ x =
      landauLowestProfile (-(e * B / (ℏ : ℝ) / 2)) (guidingCentre e B (ltdFreq Ly k)) x *
        ltdCoeff Ly k φ (guidingCentre e B (ltdFreq Ly k)) := fun k =>
    (landau_lowest_mode_iff _ _ _).1
      (raise_coeff_ode hφsm2 hLy hφper hCharge hField k (hraise k))
  -- iterated flux shift of the labels
  have hiter : ∀ (j : ℕ) (k : ℤ) (x : ℝ),
      ltdCoeff Ly k φ (x + j * Lx) = ltdCoeff Ly (k - j * N) φ x := by
    intro j
    induction j with
    | zero => intro k x; simp
    | succ j ih =>
      intro k x
      rw [ltdCoeff_shift (N : ℤ) hφcov k,
        show x + ((j + 1 : ℕ) : ℝ) * Lx - Lx = x + (j : ℝ) * Lx by push_cast; ring, ih]
      congr 1
      push_cast; ring
  -- the central values vanish
  have hcentral : ∀ k, ltdCoeff Ly k φ (guidingCentre e B (ltdFreq Ly k)) = 0 := by
    intro k
    set c := guidingCentre e B (ltdFreq Ly k)
    set D := ltdCoeff Ly k φ c
    obtain ⟨M, hM⟩ := ltdCoeff_bounded (Ly := Ly) hφsm.continuous c
    have hβ : 0 < e * B / (ℏ : ℝ) / 2 := by have := ℏ_pos; positivity
    set κ := e * B / (ℏ : ℝ) / 2 * Lx ^ 2 with hκ
    have hκpos : 0 < κ := by positivity
    have hbound : ∀ j : ℕ, Real.exp (κ * (j : ℝ) ^ 2) * ‖D‖ ≤ M := by
      intro j
      have h1 := hM (k - j * N)
      rw [← hiter j k c, hgrow k, norm_mul] at h1
      have hprof : ‖landauLowestProfile (-(e * B / (ℏ : ℝ) / 2)) c (c + j * Lx)‖ =
          Real.exp (κ * (j : ℝ) ^ 2) := by
        unfold landauLowestProfile
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        congr 1
        rw [hκ]
        ring
      rwa [hprof] at h1
    by_contra hD
    have hDpos : 0 < ‖D‖ := norm_pos_iff.2 hD
    obtain ⟨j, hj⟩ := exists_nat_gt (M / (κ * ‖D‖))
    have hj' : M < κ * j * ‖D‖ := by
      rw [div_lt_iff₀ (mul_pos hκpos hDpos)] at hj
      linarith
    have hjsq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · simp [h0]
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        nlinarith
    have hexp : κ * j ≤ Real.exp (κ * (j : ℝ) ^ 2) := by
      have := Real.add_one_le_exp (κ * (j : ℝ) ^ 2)
      nlinarith
    have := hbound j
    nlinarith
  have hcoef0 : ∀ k x, ltdCoeff Ly k φ x = 0 := fun k x => by
    rw [hgrow k x, hcentral k, mul_zero]
  funext x t
  have hslice := ltd_eq_zero_of_coeff hLy (slice_continuous hφsm.continuous x)
    (fun t => hφper x t) (fun k => hcoef0 k x)
  exact congrFun hslice t

end Torus

/-! ## The dimension count -/

section Count

variable {m e B Lx : ℝ} {N : ℕ}

private lemma torus_smooth {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0) :
    ContDiff ℝ ∞ (Function.uncurry ψ) :=
  (mem_landauLevelSpace.1 (Submodule.mem_inf.1 hψ).1).1

private lemma torusCoeff_mem (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0) :
    (fun k x => ltdCoeff Ly k ψ x) ∈ landauTorusLowestModes (e * B / (ℏ : ℝ) / 2) Lx N
      (fun k => guidingCentre e B (ltdFreq Ly k)) := by
  rw [mem_landau_torus_lowest_modes]
  obtain ⟨hTx, hTy⟩ := cov_of_mem (Submodule.mem_inf.1 hψ).2
  have hsm2 := landauLadder_contDiff_two (torus_smooth hψ)
  have hzero := ladderLower_eq_zero_of_mem hMass hCharge hField hLx hLy hFlux hψ
  refine ⟨fun j x => lower_coeff_ode hsm2 hLy (cov_period hTy) hCharge hField j
    (fun x => by rw [hzero, ltdCoeff_zero]) x, fun j x => ?_⟩
  show ltdCoeff Ly (j + N) ψ (x + Lx) = ltdCoeff Ly j ψ x
  rw [ltdCoeff_shift (N : ℤ) (cov_shift hLy hFlux hTx) (j + N) (x + Lx)]
  simp

/-- Fourier coefficients in `y` as a linear map into QA-51's lowest Fourier profiles. -/
private noncomputable def torusCoeffMap (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0 →ₗ[ℂ]
      landauTorusLowestModes (e * B / (ℏ : ℝ) / 2) Lx N
        (fun k => guidingCentre e B (ltdFreq Ly k)) where
  toFun ψ := ⟨fun k x => ltdCoeff Ly k ψ.1 x,
    torusCoeff_mem hMass hCharge hField hLx hLy hFlux ψ.2⟩
  map_add' ψ φ := by
    apply Subtype.ext
    funext k x
    exact ltdCoeff_add (torus_smooth ψ.2).continuous (torus_smooth φ.2).continuous k x
  map_smul' c ψ := by
    apply Subtype.ext
    funext k x
    exact ltdCoeff_smul c k x

private lemma torusCoeffMap_injective (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    Function.Injective (torusCoeffMap hMass hCharge hField hLx hLy hFlux) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ hψ
  have hc : ∀ k x, ltdCoeff Ly k ψ.1 x = 0 := fun k x =>
    congrFun (congrFun (congrArg Subtype.val hψ) k) x
  obtain ⟨_, hTy⟩ := cov_of_mem (Submodule.mem_inf.1 ψ.2).2
  apply Subtype.ext
  funext x t
  exact congrFun (ltd_eq_zero_of_coeff hLy (slice_continuous (torus_smooth ψ.2).continuous x)
    (fun t => cov_period hTy x t) (fun k => hc k x)) t

lemma flux_pos (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) : 0 < N := by
  have h : (0 : ℝ) < 2 * π * (ℏ : ℝ) * N := by rw [← hFlux]; positivity
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at h

private lemma torus_finite_le (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    Module.Finite ℂ (landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0) ∧
      Module.finrank ℂ (landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0)
        ≤ N := by
  have : NeZero N := ⟨(flux_pos hCharge hField hLx hLy hFlux).ne'⟩
  have hCenter : ∀ j : ℤ, (fun k : ℤ => guidingCentre e B (ltdFreq Ly k)) (j + (N : ℤ)) =
      (fun k : ℤ => guidingCentre e B (ltdFreq Ly k)) j + Lx := fun j =>
    center_shift hCharge hField hLy hFlux j
  have : Module.Finite ℂ (landauTorusCoefficients N) :=
    Module.Finite.equiv (landauTorusResidueEquiv N).symm
  have : Module.Finite ℂ (landauTorusLowestModes (e * B / (ℏ : ℝ) / 2) Lx N
      (fun k => guidingCentre e B (ltdFreq Ly k))) :=
    Module.Finite.equiv (landauTorusLowestModeEquiv _ Lx N _ hCenter).symm
  have hinj := torusCoeffMap_injective hMass hCharge hField hLx hLy hFlux
  have : Module.Finite ℂ
      (landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0) :=
    Module.Finite.of_injective _ hinj
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank ℂ (landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0)
      ≤ Module.finrank ℂ (landauTorusLowestModes (e * B / (ℏ : ℝ) / 2) Lx N
          (fun k => guidingCentre e B (ltdFreq Ly k))) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = N := landau_torus_lowest_dimension _ Lx N _ hCenter

private lemma torus_le_finrank (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    [Module.Finite ℂ (landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0)] :
    N ≤ Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0) := by
  have hNpos := flux_pos hCharge hField hLx hLy hFlux
  have hħ : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'
  set β : ℝ := e * B / (2 * (ℏ : ℝ)) with hβdef
  have hβ : e * B = 2 * β * (ℏ : ℝ) := by
    rw [hβdef]; field_simp
  have hFl : β * Lx = π * N / Ly := by
    rw [hβdef, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hLy.ne']
    linear_combination hFlux
  have hτ := ltTau_im_pos hNpos hLx hLy
  have hmem : ∀ r : ℕ, ltState β N Lx Ly r ∈
      landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0 := by
    intro r
    refine Submodule.mem_inf.2 ⟨ltState_mem_level hMass hCharge hField hβ hτ r, ?_⟩
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · have hph : ∀ x y : ℝ, magneticPhase 0 e B Lx 0 x y = 2 * π * N / Ly * y := by
        intro x y
        have hEB : e * B / (ℏ : ℝ) = 2 * β := by rw [hβ]; field_simp
        simp only [magneticPhase, hEB]
        linear_combination (2 * y) * hFl
      funext x y
      simp only [magneticTranslation, one_smul, sub_zero, hph]
      exact ltState_xshift hLy.ne' hFl r x y
    · funext x y
      have hp := ltState_yperiod (β := β) (Lx := Lx) hNpos.ne' hLy.ne' r x (y - Ly)
      rw [sub_add_cancel] at hp
      simp [magneticTranslation, magneticPhase, hp]
  let S : Module.End ℂ (ℝ → ℝ → ℂ) :=
    { toFun := fun f x y => f x (y + Ly / N)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hζ := Complex.isPrimitiveRoot_exp N hNpos.ne'
  have hli : LinearIndependent ℂ (fun r : Fin N => ltState β N Lx Ly r) :=
    Module.End.eigenvectors_linearIndependent' S (fun r : Fin N => cexp (2 * π * I / N) ^ (r : ℕ))
      (fun r s h => Fin.ext (hζ.pow_inj r.2 s.2 h)) _ (fun r =>
        ⟨Module.End.mem_eigenspace_iff.2 (by
          funext x y
          exact ltState_yshift hNpos.ne' hLy.ne' r x y),
        ltState_ne_zero hNpos hLx hLy r⟩)
  have hli' : LinearIndependent ℂ (fun r : Fin N =>
      (⟨ltState β N Lx Ly r, hmem r⟩ :
        landauCovariantLevelSpace 0 m e B (torusLattice Lx Ly) (fun _ => 1) 0)) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  simpa using hli'.fintype_card_le_finrank

end Count

/-- **Lowest Landau level on the flux-`N` torus.** For `m, e, B, Lx, Ly > 0` and integer flux
`e B Lx Ly = 2π ħ N`, the smooth magnetic-periodic lowest-level states in the Landau gauge form a
space of dimension exactly `N`. -/
theorem landau_torus_lowest_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) 0) = N := by
  obtain ⟨hfin, hle⟩ := torus_finite_le hMass hCharge hField hLx hLy hFlux
  exact le_antisymm hle (torus_le_finrank hMass hCharge hField hLx hLy hFlux)

/-- **Every Landau level on the flux-`N` torus has `N` states.** Under the same hypotheses, the
smooth magnetic-periodic states of the `n`-th level form a space of dimension `N` (QA-46's ladder
isomorphism transports the lowest-level count). -/
theorem landau_torus_level_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) = N := by
  obtain ⟨T, -⟩ := landauCovariantLevelSpace_equiv_lowest (α := 0)
    (G := ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ))) (χ := fun _ => 1) hMass hCharge hField n
  rw [← T.finrank_eq]
  exact landau_torus_lowest_finrank hMass hCharge hField hLx hLy hFlux

/-- **Landau degeneracy `e B / h` per unit area.** On the `Lx × Ly` torus with integer flux, the
number of states of every Landau level divided by the area equals `e B / (2π ħ)`. -/
theorem landau_torus_degeneracy {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    (Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) : ℝ) /
        (Lx * Ly) = e * B / (2 * π * (ℏ : ℝ)) := by
  have hħ : 0 < (ℏ : ℝ) := ℏ_pos
  rw [landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) * hFlux

end Coelestis.AdvancedQuantum
