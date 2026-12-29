import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# KN-16 (extension draft) · An explicit unstable mass-action substrate cycle

**Theory and setting.** Elementary mass-action kinetics of a cycle `S₀ → S₁ → S₂ → S₃ → S₀`. Each
step is `Sᵢ + E ⇌ Cᵢ → E + Sᵢ₊₁`. One enzyme serves steps `0, 1`, a second one serves steps `2, 3`,
each with total amount `6`. Association constants `(4, 1, 4, 1)`, dissociation constants
`(1, 8, 1, 8)`, catalytic constants `(1/4, 1, 1/4, 1)`. No quasi-steady-state reduction is made.

**Result.** The state `S = (5/4, 9, 5/4, 9)`, `C = (4, 1, 4, 1)` with free enzyme `1` and unit flux
is a steady state, and the linearization of the full eight-variable system there has an eigenvector
whose eigenvalue has positive real part. Each enzyme has only two uses.

**Proof sketch.** The linearization is defined by the exact second-order expansion of the quadratic
vector field, which is proved. Under the half-turn exchanging the two enzymes, antisymmetric modes
reduce to dimension four, with characteristic polynomial
`s⁴ + (117/4) s³ + (607/4) s² − (11/2) s + 2`. Its four roots have reciprocals summing to `11/4`,
so one of them has positive real part, and an explicit polynomial eigenvector belongs to it.

**Not covered.** The passage from linear to nonlinear instability, the presence of a limit cycle and
the translation of these constants into the upstream caps `(r, R)`.

Catalogue id: KN-16. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

/-- Association rate constants. -/
def cycleOn (K : Type*) [Field K] : Fin 4 → K := ![4, 1, 4, 1]

/-- Dissociation rate constants. -/
def cycleOff (K : Type*) [Field K] : Fin 4 → K := ![1, 8, 1, 8]

/-- Catalytic rate constants. -/
def cycleCat (K : Type*) [Field K] : Fin 4 → K := ![1 / 4, 1, 1 / 4, 1]

/-- The other step served by the same enzyme. -/
def cyclePartner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Net binding rate of step `i`, with free enzyme `6 − Cᵢ − C_partner`. -/
def cycleBinding {K : Type*} [Field K] (S C : Fin 4 → K) (i : Fin 4) : K :=
  cycleOn K i * S i * (6 - C i - C (cyclePartner i)) - cycleOff K i * C i

/-- Mass-action rate of change of the free substrate `Sᵢ`. -/
def cycleSubstrateRate {K : Type*} [Field K] (S C : Fin 4 → K) (i : Fin 4) : K :=
  -cycleBinding S C i + cycleCat K (i - 1) * C (i - 1)

/-- Mass-action rate of change of the complex `Cᵢ`. -/
def cycleComplexRate {K : Type*} [Field K] (S C : Fin 4 → K) (i : Fin 4) : K :=
  cycleBinding S C i - cycleCat K i * C i

/-- Free substrates at the steady state. -/
def cycleSteadyS (K : Type*) [Field K] : Fin 4 → K := ![5 / 4, 9, 5 / 4, 9]

/-- Complexes at the steady state. -/
def cycleSteadyC (K : Type*) [Field K] : Fin 4 → K := ![4, 1, 4, 1]

/-- First-order part of the binding rate at the steady state in the direction `(u, v)`. -/
def cycleBindingLinear {K : Type*} [Field K] (u v : Fin 4 → K) (i : Fin 4) : K :=
  cycleOn K i * (u i - cycleSteadyS K i * (v i + v (cyclePartner i))) - cycleOff K i * v i

/-- Substrate components of the linearization at the steady state. -/
def cycleSubstrateLinear {K : Type*} [Field K] (u v : Fin 4 → K) (i : Fin 4) : K :=
  -cycleBindingLinear u v i + cycleCat K (i - 1) * v (i - 1)

/-- Complex components of the linearization at the steady state. -/
def cycleComplexLinear {K : Type*} [Field K] (u v : Fin 4 → K) (i : Fin 4) : K :=
  cycleBindingLinear u v i - cycleCat K i * v i

/-- The state is a positive steady state with positive free enzyme. -/
theorem substrateCycle_steady :
    (∀ i, 0 < cycleSteadyS ℝ i ∧ 0 < cycleSteadyC ℝ i ∧
      0 < 6 - cycleSteadyC ℝ i - cycleSteadyC ℝ (cyclePartner i)) ∧
    (∀ i, cycleSubstrateRate (cycleSteadyS ℝ) (cycleSteadyC ℝ) i = 0) ∧
      ∀ i, cycleComplexRate (cycleSteadyS ℝ) (cycleSteadyC ℝ) i = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [cycleSteadyS, cycleSteadyC, cycleSubstrateRate, cycleComplexRate,
      cycleBinding, cyclePartner, cycleCat, cycleOff, cycleOn, Fin.sub_def]

/-- Exact expansion of the vector field about the steady state: `cycleSubstrateLinear` and
`cycleComplexLinear` are its first-order parts. -/
theorem substrateCycle_expansion (u v : Fin 4 → ℝ) (ε : ℝ) (i : Fin 4) :
    cycleSubstrateRate (fun j => cycleSteadyS ℝ j + ε * u j)
        (fun j => cycleSteadyC ℝ j + ε * v j) i =
      ε * cycleSubstrateLinear u v i +
        ε ^ 2 * (cycleOn ℝ i * u i * (v i + v (cyclePartner i))) ∧
    cycleComplexRate (fun j => cycleSteadyS ℝ j + ε * u j)
        (fun j => cycleSteadyC ℝ j + ε * v j) i =
      ε * cycleComplexLinear u v i -
        ε ^ 2 * (cycleOn ℝ i * u i * (v i + v (cyclePartner i))) := by
  fin_cases i <;> constructor <;>
    norm_num [cycleSteadyS, cycleSteadyC, cycleSubstrateRate, cycleComplexRate,
      cycleBinding, cyclePartner, cycleCat, cycleOff, cycleOn, cycleSubstrateLinear,
      cycleComplexLinear, cycleBindingLinear, Fin.sub_def] <;> ring

/-- A real monic quartic with negative linear and positive constant coefficient has a root with
positive real part. -/
theorem quartic_exists_root_re_pos (b c d e : ℝ) (hLinear : d < 0) (hConstant : 0 < e) :
    ∃ z : ℂ, 0 < z.re ∧ z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ 4 + Polynomial.C (b : ℂ) * Polynomial.X ^ 3 +
    Polynomial.C (c : ℂ) * Polynomial.X ^ 2 + Polynomial.C (d : ℂ) * Polynomial.X +
    Polynomial.C (e : ℂ)
  have hEval : p.eval 0 = (e : ℂ) := by simp [p]
  have hDerivative : p.derivative.eval 0 = (d : ℂ) := by
    simp [p, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast hConstant.ne'
  have hSplit : p.Splits := IsAlgClosed.splits _
  have hSum := hSplit.eval_derivative_div_eval_of_ne_zero (x := (0 : ℂ)) (hEval.symm ▸ he)
  rw [hEval, hDerivative] at hSum
  by_contra! h
  have hRoots : ∀ z ∈ p.roots, z.re ≤ 0 := by
    intro z hz
    have hz' := Polynomial.isRoot_of_mem_roots hz
    simp only [Polynomial.IsRoot.def, p, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz'
    exact le_of_not_gt (fun hpos => h z hpos hz')
  have hSumReal := congrArg Complex.re hSum
  change ((d : ℂ) / (e : ℂ)).re = Complex.reCLM.toAddMonoidHom
    (p.roots.map fun z => 1 / (0 - z)).sum at hSumReal
  rw [map_multiset_sum, Multiset.map_map] at hSumReal
  have hNonneg : 0 ≤ (p.roots.map fun z => (1 / ((0 : ℂ) - z)).re).sum := by
    apply Multiset.sum_nonneg
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.zero_re,
      one_mul, zero_mul, add_zero, zero_sub, Complex.neg_re, zero_div]
    exact div_nonneg (neg_nonneg.mpr (hRoots z hz)) (Complex.normSq_nonneg _)
  change ((d : ℂ) / (e : ℂ)).re = _ at hSumReal
  rw [← Complex.ofReal_div, Complex.ofReal_re] at hSumReal
  exact (div_neg_of_neg_of_pos hLinear hConstant).not_ge (hSumReal.symm ▸ hNonneg)

/-- The linearized eight-variable mass-action system has a growing eigenmode. -/
theorem substrateCycle_unstable_mode :
    ∃ (s : ℂ) (u v : Fin 4 → ℂ), 0 < s.re ∧ v ≠ 0 ∧
      (∀ i, cycleSubstrateLinear u v i = s * u i) ∧
      ∀ i, cycleComplexLinear u v i = s * v i := by
  obtain ⟨s, hs, hp⟩ := quartic_exists_root_re_pos (117 / 4) (607 / 4) (-11 / 2) 2
    (by norm_num) (by norm_num)
  let v₀ : ℂ := 5 * s + 4
  let v₁ : ℂ := -(s ^ 2 + (41 / 4) * s + 1)
  let u₀ : ℂ := ((s + 25 / 4) * v₀ + 5 * v₁) / 4
  let u₁ : ℂ := (s + 18) * v₁ + 9 * v₀
  let u : Fin 4 → ℂ := ![u₀, u₁, -u₀, -u₁]
  let v : Fin 4 → ℂ := ![v₀, v₁, -v₀, -v₁]
  have hPolynomial : s ^ 4 + (117 / 4) * s ^ 3 + (607 / 4) * s ^ 2 - (11 / 2) * s + 2 = 0 := by
    push_cast at hp
    linear_combination hp
  refine ⟨s, u, v, hs, ?_, ?_, ?_⟩
  · intro h
    have h₀ := congrArg (fun w : Fin 4 → ℂ => (w 0).re) h
    simp [v, v₀, Complex.add_re, Complex.mul_re] at h₀
    linarith
  · intro i
    fin_cases i <;> norm_num [cycleSubstrateLinear, cycleBindingLinear,
      cycleOn, cycleOff, cycleCat, cyclePartner, cycleSteadyS, Fin.sub_def,
      u, v, u₀, u₁, v₀, v₁] <;> first
      | (ring; done)
      | linear_combination hPolynomial
      | linear_combination -hPolynomial
  · intro i
    fin_cases i <;> norm_num [cycleComplexLinear, cycleBindingLinear,
      cycleOn, cycleOff, cycleCat, cyclePartner, cycleSteadyS,
      u, v, u₀, u₁, v₀, v₁] <;> ring

end Coelestis.Kinetics
