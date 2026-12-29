import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AM-07 · Exact elimination of a finite Weisskopf–Wigner bath

In the rotating frame and single-excitation sector, a finite set of
uncoupled bath modes is coupled to one atomic excitation by a Hermitian
star Hamiltonian. Its diagonal entries are zero for the atomic state
and the actual detunings for bath modes. The off-diagonal pairs are
complex conjugates. The initial state has one atomic excitation and
the bath is empty.

The actual matrix exponential solves the finite Schrödinger initial
value problem. Applying an integrating factor to each bath component
and substituting into the atomic equation gives the exact retarded
Volterra kernel `∑ j, |g j|² exp(−i Δ j u)`. The initial curvature
of the atomic amplitude is minus the total squared coupling.
The bath is finite, and continuum, spectral-linewidth, and Markov limits
are separate.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory
open scoped Matrix.Norms.Operator Topology

namespace Coelestis.AMOPhysics

/-- The one-excitation Hamiltonian in the rotating frame. The index
`none` labels the atom and `some j` labels bath mode `j`. -/
noncomputable def weisskopfWignerFiniteBathHamiltonian {ι : Type*} [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) : Matrix (Option ι) (Option ι) ℂ
  | none, none => 0
  | none, some j => star (g j)
  | some j, none => g j
  | some j, some l => if j = l then (Δ j : ℂ) else 0

/-- An excited atom and no bath excitation. -/
def weisskopfWignerFiniteBathInitial {ι : Type*} : Option ι → ℂ
  | none => 1
  | some _ => 0

/-- The actual finite-dimensional evolution under the star Hamiltonian,
with the specified excited-atom initial vector. -/
noncomputable def weisskopfWignerFiniteBathState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (t : ℝ) : Option ι → ℂ :=
  (NormedSpace.exp (t • ((-I : ℂ) • weisskopfWignerFiniteBathHamiltonian Δ g))).mulVec
    weisskopfWignerFiniteBathInitial

/-- Retarded memory kernel of the finite bath, including every complex
coupling through its squared magnitude. -/
noncomputable def weisskopfWignerFiniteBathKernel {ι : Type*} [Fintype ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ j, (Complex.normSq (g j) : ℂ) * Complex.exp (-(I * (Δ j : ℂ) * (u : ℂ)))

/-- The finite Hamiltonian is Hermitian and the actual evolution satisfies
the Schrödinger equation and its excited-atom initial data. -/
theorem weisskopfWigner_finite_bath_schrodinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) :
    (weisskopfWignerFiniteBathHamiltonian Δ g).IsHermitian ∧
    weisskopfWignerFiniteBathState Δ g 0 = weisskopfWignerFiniteBathInitial ∧
    ∀ t : ℝ, HasDerivAt (weisskopfWignerFiniteBathState Δ g)
      ((-I : ℂ) • ((weisskopfWignerFiniteBathHamiltonian Δ g).mulVec
        (weisskopfWignerFiniteBathState Δ g t))) t := by
  let H := weisskopfWignerFiniteBathHamiltonian Δ g
  let A := (-I : ℂ) • H
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    cases i with
    | none => cases j <;> simp [weisskopfWignerFiniteBathHamiltonian]
    | some i =>
      cases j with
      | none => simp [weisskopfWignerFiniteBathHamiltonian]
      | some j =>
        by_cases hij : i = j
        · subst j
          simp [weisskopfWignerFiniteBathHamiltonian]
        · simp [weisskopfWignerFiniteBathHamiltonian, hij, Ne.symm hij]
  · simp [weisskopfWignerFiniteBathState]
  · intro t
    let eval : Matrix (Option ι) (Option ι) ℂ →ₗ[ℝ] (Option ι → ℂ) :=
      { toFun := fun M => M.mulVec weisskopfWignerFiniteBathInitial
        map_add' := fun M N => Matrix.add_mulVec M N weisskopfWignerFiniteBathInitial
        map_smul' := fun c M => Matrix.smul_mulVec c M weisskopfWignerFiniteBathInitial }
    have hExp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    have hEval := (LinearMap.toContinuousLinearMap eval).hasFDerivAt.comp_hasDerivAt t hExp
    have h : HasDerivAt (weisskopfWignerFiniteBathState Δ g)
        ((A * NormedSpace.exp (t • A)).mulVec weisskopfWignerFiniteBathInitial) t := hEval
    rwa [← Matrix.mulVec_mulVec, show A = (-I : ℂ) • H from rfl, Matrix.smul_mulVec] at h

private lemma finite_bath_atomic_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s => weisskopfWignerFiniteBathState Δ g s none)
      ((-I : ℂ) * ∑ j, star (g j) * weisskopfWignerFiniteBathState Δ g t (some j)) t := by
  have h := (weisskopfWigner_finite_bath_schrodinger Δ g).2.2 t
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℂ) none)
    |>.hasFDerivAt.comp_hasDerivAt t h
  refine hProj.congr_deriv ?_
  change (-I : ℂ) * ((weisskopfWignerFiniteBathHamiltonian Δ g).mulVec
    (weisskopfWignerFiniteBathState Δ g t) none) = _
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, weisskopfWignerFiniteBathHamiltonian]

private lemma finite_bath_mode_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (j : ι) (t : ℝ) :
    HasDerivAt (fun s => weisskopfWignerFiniteBathState Δ g s (some j))
      ((-I : ℂ) * (g j * weisskopfWignerFiniteBathState Δ g t none +
        (Δ j : ℂ) * weisskopfWignerFiniteBathState Δ g t (some j))) t := by
  have h := (weisskopfWigner_finite_bath_schrodinger Δ g).2.2 t
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℂ) (some j))
    |>.hasFDerivAt.comp_hasDerivAt t h
  refine hProj.congr_deriv ?_
  change (-I : ℂ) * ((weisskopfWignerFiniteBathHamiltonian Δ g).mulVec
    (weisskopfWignerFiniteBathState Δ g t) (some j)) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
  simp only [weisskopfWignerFiniteBathHamiltonian]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Ne.symm hlj]
  · simp

private lemma finite_bath_exp_deriv (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t := by
  simpa using (((hasDerivAt_id (t : ℂ)).const_mul a).cexp).comp_ofReal

private lemma finite_bath_mode_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (j : ι) (t : ℝ) :
    weisskopfWignerFiniteBathState Δ g t (some j) =
      ((-I : ℂ) * g j) * ∫ s in (0 : ℝ)..t,
        Complex.exp (-(I * (Δ j : ℂ) * ((t - s : ℝ) : ℂ))) *
          weisskopfWignerFiniteBathState Δ g s none := by
  let a := I * (Δ j : ℂ)
  let c (s : ℝ) := weisskopfWignerFiniteBathState Δ g s none
  let b (s : ℝ) := weisskopfWignerFiniteBathState Δ g s (some j)
  have hExp (s : ℝ) :
      HasDerivAt (fun r : ℝ => Complex.exp (a * (r : ℂ))) (Complex.exp (a * (s : ℂ)) * a) s :=
    finite_bath_exp_deriv a s
  have hDeriv (s : ℝ) :
      HasDerivAt (fun r : ℝ => Complex.exp (a * (r : ℂ)) * b r)
        (((-I : ℂ) * g j) * (Complex.exp (a * (s : ℂ)) * c s)) s := by
    refine ((hExp s).fun_mul (finite_bath_mode_deriv Δ g j s)).congr_deriv ?_
    change Complex.exp (a * (s : ℂ)) * a * b s + Complex.exp (a * (s : ℂ)) *
      ((-I : ℂ) * (g j * c s + (Δ j : ℂ) * b s)) = _
    dsimp only [a]
    ring
  have hCont : Continuous (fun r : ℝ => Complex.exp (a * (r : ℂ)) * c r) :=
    (continuous_iff_continuousAt.2 fun s => (hExp s).continuousAt).mul
      (continuous_iff_continuousAt.2 fun s => (finite_bath_atomic_deriv Δ g s).continuousAt)
  have hIntegration := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
    ((hCont.const_mul ((-I : ℂ) * g j)).intervalIntegrable 0 t)
  have hInit : b 0 = 0 := by
    change weisskopfWignerFiniteBathState Δ g 0 (some j) = 0
    rw [(weisskopfWigner_finite_bath_schrodinger Δ g).2.1]
    rfl
  rw [intervalIntegral.integral_const_mul, hInit, mul_zero, sub_zero] at hIntegration
  have hInverse : Complex.exp (-(a * (t : ℂ))) * Complex.exp (a * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change b t = ((-I : ℂ) * g j) * ∫ s in (0 : ℝ)..t,
    Complex.exp (-(a * ((t - s : ℝ) : ℂ))) * c s
  calc
    b t = Complex.exp (-(a * (t : ℂ))) * (Complex.exp (a * (t : ℂ)) * b t) := by
      rw [← mul_assoc, hInverse, one_mul]
    _ = ((-I : ℂ) * g j) * (Complex.exp (-(a * (t : ℂ))) *
        ∫ s in (0 : ℝ)..t, Complex.exp (a * (s : ℂ)) * c s) := by
      rw [← hIntegration]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply congrArg (fun z : ℂ => ((-I : ℂ) * g j) * z)
      apply intervalIntegral.integral_congr
      intro s _
      change Complex.exp (-(a * (t : ℂ))) * (Complex.exp (a * (s : ℂ)) * c s) =
        Complex.exp (-(a * ((t - s : ℝ) : ℂ))) * c s
      have hExponent : -(a * (t : ℂ)) + a * (s : ℂ) = -(a * ((t - s : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [← mul_assoc, ← Complex.exp_add, hExponent]

/-- Eliminating the actual bath amplitudes gives the finite retarded
Volterra equation, with no supplied memory law. -/
theorem weisskopfWigner_finite_bath_retarded_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (t : ℝ) :
    let c := fun s => weisskopfWignerFiniteBathState Δ g s none
    HasDerivAt c (-(∫ s in (0 : ℝ)..t, weisskopfWignerFiniteBathKernel Δ g (t - s) * c s)) t := by
  let c (s : ℝ) := weisskopfWignerFiniteBathState Δ g s none
  let E (j : ι) (s : ℝ) :=
    Complex.exp (-(I * (Δ j : ℂ) * ((t - s : ℝ) : ℂ))) * c s
  change HasDerivAt c (-(∫ s in (0 : ℝ)..t, weisskopfWignerFiniteBathKernel Δ g (t - s) * c s)) t
  refine (finite_bath_atomic_deriv Δ g t).congr_deriv ?_
  calc
    _ = -(∑ j, (Complex.normSq (g j) : ℂ) * ∫ s in (0 : ℝ)..t, E j s) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [finite_bath_mode_integral Δ g j t]
      change (-I : ℂ) * (star (g j) * ((-I * g j) * ∫ s in (0 : ℝ)..t, E j s)) =
        -((Complex.normSq (g j) : ℂ) * ∫ s in (0 : ℝ)..t, E j s)
      calc
        _ = (I * I) * ((Complex.normSq (g j) : ℂ) * ∫ s in (0 : ℝ)..t, E j s) := by
          rw [Complex.normSq_eq_conj_mul_self]
          change _ = (I * I) * ((star (g j) * g j) * ∫ s in (0 : ℝ)..t, E j s)
          ring
        _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
    _ = _ := by
      congr 1
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum]
      · apply intervalIntegral.integral_congr
        intro s _
        unfold weisskopfWignerFiniteBathKernel
        change (∑ j, (Complex.normSq (g j) : ℂ) * E j s) =
          (∑ j, (Complex.normSq (g j) : ℂ) *
            Complex.exp (-(I * (Δ j : ℂ) * ((t - s : ℝ) : ℂ)))) * c s
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [E]; ring
      · intro j _
        have hc : Continuous c := continuous_iff_continuousAt.2 fun s =>
          (finite_bath_atomic_deriv Δ g s).continuousAt
        have hExp : Continuous (fun s : ℝ =>
            Complex.exp (-(I * (Δ j : ℂ) * ((t - s : ℝ) : ℂ)))) := by fun_prop
        exact ((hExp.mul hc).const_mul (Complex.normSq (g j) : ℂ)).intervalIntegrable 0 t

/-- The atomic amplitude starts at one, its initial derivative vanishes,
and its second derivative is the negative total squared coupling. -/
theorem weisskopfWigner_finite_bath_initial_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) :
    let c := fun s => weisskopfWignerFiniteBathState Δ g s none
    c 0 = 1 ∧ deriv c 0 = 0 ∧
      HasDerivAt (deriv c) (-(∑ j, (Complex.normSq (g j) : ℂ))) 0 := by
  let c (s : ℝ) := weisskopfWignerFiniteBathState Δ g s none
  have hInit := (weisskopfWigner_finite_bath_schrodinger Δ g).2.1
  have hc0 : c 0 = 1 := by
    change weisskopfWignerFiniteBathState Δ g 0 none = 1
    rw [hInit]
    rfl
  have hc' : deriv c = fun s =>
      (-I : ℂ) * ∑ j, star (g j) * weisskopfWignerFiniteBathState Δ g s (some j) :=
    funext fun s => (finite_bath_atomic_deriv Δ g s).deriv
  have hTerms (j : ι) :
      HasDerivAt (fun s => star (g j) * weisskopfWignerFiniteBathState Δ g s (some j))
        ((-I : ℂ) * (Complex.normSq (g j) : ℂ)) 0 := by
    refine ((finite_bath_mode_deriv Δ g j 0).const_mul (star (g j))).congr_deriv ?_
    rw [hInit, Complex.normSq_eq_conj_mul_self]
    change star (g j) * ((-I : ℂ) * (g j * 1 + (Δ j : ℂ) * 0)) =
      (-I : ℂ) * (star (g j) * g j)
    ring
  refine ⟨hc0, ?_, ?_⟩
  · rw [hc']
    simp [hInit, weisskopfWignerFiniteBathInitial]
  · rw [hc']
    have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hTerms j
    refine (hSum.const_mul (-I : ℂ)).congr_deriv ?_
    rw [← Finset.mul_sum, ← mul_assoc]
    have hI : (-I : ℂ) * (-I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    rw [hI, neg_one_mul]

end Coelestis.AMOPhysics
