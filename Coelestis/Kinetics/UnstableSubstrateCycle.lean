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

Catalogue id: KN-16. Draft author: Claude Opus 5.6. Unbuilt.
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
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [cycleSteadyS, cycleSteadyC, cyclePartner]
  · intro i
    fin_cases i <;> norm_num [cycleSubstrateRate, cycleBinding, cycleOn, cycleOff, cycleCat,
      cyclePartner, cycleSteadyS, cycleSteadyC]
  · intro i
    fin_cases i <;> norm_num [cycleComplexRate, cycleBinding, cycleOn, cycleOff, cycleCat,
      cyclePartner, cycleSteadyS, cycleSteadyC]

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
  have hFree : cycleSteadyC ℝ i + cycleSteadyC ℝ (cyclePartner i) = 5 := by
    fin_cases i <;> norm_num [cycleSteadyC, cyclePartner]
  have hBind : cycleOn ℝ i * cycleSteadyS ℝ i - cycleOff ℝ i * cycleSteadyC ℝ i = 1 := by
    fin_cases i <;> norm_num [cycleOn, cycleOff, cycleSteadyS, cycleSteadyC]
  have hCat : ∀ j, cycleCat ℝ j * cycleSteadyC ℝ j = 1 := by
    intro j
    fin_cases j <;> norm_num [cycleCat, cycleSteadyC]
  have hPrev := hCat (i - 1)
  have hHere := hCat i
  unfold cycleSubstrateRate cycleComplexRate cycleSubstrateLinear cycleComplexLinear
    cycleBinding cycleBindingLinear
  beta_reduce
  constructor
  · linear_combination (cycleOn ℝ i * (cycleSteadyS ℝ i + ε * u i)) * hFree - hBind + hPrev
  · linear_combination (-(cycleOn ℝ i * (cycleSteadyS ℝ i + ε * u i))) * hFree + hBind - hHere

private lemma exists_quartic_root (b c d e : ℂ) :
    ∃ z : ℂ, z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3 +
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X + Polynomial.C e
  have hDeg : p.degree = 4 := by
    simp only [p]
    compute_degree!
  obtain ⟨z, hz⟩ := Complex.exists_root (f := p) (by rw [hDeg]; norm_num)
  refine ⟨z, ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

private lemma exists_cubic_root (b c d : ℂ) : ∃ z : ℂ, z ^ 3 + b * z ^ 2 + c * z + d = 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
    Polynomial.C c * Polynomial.X + Polynomial.C d
  have hDeg : p.degree = 3 := by
    simp only [p]
    compute_degree!
  obtain ⟨z, hz⟩ := Complex.exists_root (f := p) (by rw [hDeg]; norm_num)
  refine ⟨z, ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

private lemma exists_quadratic_root (b c : ℂ) : ∃ z : ℂ, z ^ 2 + b * z + c = 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hDeg : p.degree = 2 := by
    simp only [p]
    compute_degree!
  obtain ⟨z, hz⟩ := Complex.exists_root (f := p) (by rw [hDeg]; norm_num)
  refine ⟨z, ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

private lemma quartic_factorization (b c d e : ℂ) :
    ∃ z₁ z₂ z₃ z₄ : ℂ, b = -(z₁ + z₂ + z₃ + z₄) ∧
      c = z₁ * z₂ + z₁ * z₃ + z₁ * z₄ + z₂ * z₃ + z₂ * z₄ + z₃ * z₄ ∧
      d = -(z₁ * z₂ * z₃ + z₁ * z₂ * z₄ + z₁ * z₃ * z₄ + z₂ * z₃ * z₄) ∧
      e = z₁ * z₂ * z₃ * z₄ := by
  obtain ⟨z₁, h1⟩ := exists_quartic_root b c d e
  obtain ⟨z₂, h2⟩ := exists_cubic_root (b + z₁) (c + z₁ * (b + z₁)) (d + z₁ * (c + z₁ * (b + z₁)))
  obtain ⟨z₃, h3⟩ := exists_quadratic_root (b + z₁ + z₂) (c + z₁ * (b + z₁) + z₂ * (b + z₁ + z₂))
  have hc : c = -(z₁ * (b + z₁) + z₂ * (b + z₁ + z₂) + z₃ * (b + z₁ + z₂ + z₃)) := by
    linear_combination h3
  have hd : d = -(z₁ * (c + z₁ * (b + z₁)) + z₂ * (c + z₁ * (b + z₁) + z₂ * (b + z₁ + z₂))) := by
    linear_combination h2
  have he : e = -(z₁ * (d + z₁ * (c + z₁ * (b + z₁)))) := by
    linear_combination h1
  refine ⟨z₁, z₂, z₃, -(b + z₁ + z₂ + z₃), by ring, ?_, ?_, ?_⟩
  · rw [hc]; ring
  · rw [hd, hc]; ring
  · rw [he, hd, hc]; ring

/-- A real monic quartic with negative linear and positive constant coefficient has a root with
positive real part. -/
theorem quartic_exists_root_re_pos (b c d e : ℝ) (hLinear : d < 0) (hConstant : 0 < e) :
    ∃ z : ℂ, 0 < z.re ∧ z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0 := by
  obtain ⟨z₁, z₂, z₃, z₄, hb, hc, hd, he⟩ := quartic_factorization (b : ℂ) c d e
  have hRoot : ∀ z : ℂ, (z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄) →
      z ^ 4 + (b : ℂ) * z ^ 3 + c * z ^ 2 + d * z + e = 0 := by
    intro z hz
    rw [hb, hc, hd, he]
    rcases hz with rfl | rfl | rfl | rfl <;> ring
  by_contra hNone
  have hNonpos : ∀ z : ℂ, (z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄) → z.re ≤ 0 := by
    intro z hz
    by_contra hPos
    exact hNone ⟨z, not_le.mp hPos, hRoot z hz⟩
  have he0 : z₁ * z₂ * z₃ * z₄ ≠ 0 := by
    rw [← he]
    exact_mod_cast hConstant.ne'
  have n4 : z₄ ≠ 0 := right_ne_zero_of_mul he0
  have h123 : z₁ * z₂ * z₃ ≠ 0 := left_ne_zero_of_mul he0
  have n3 : z₃ ≠ 0 := right_ne_zero_of_mul h123
  have h12 : z₁ * z₂ ≠ 0 := left_ne_zero_of_mul h123
  have n2 : z₂ ≠ 0 := right_ne_zero_of_mul h12
  have n1 : z₁ ≠ 0 := left_ne_zero_of_mul h12
  have hSum : z₁⁻¹ + z₂⁻¹ + z₃⁻¹ + z₄⁻¹ = ((-d / e : ℝ) : ℂ) := by
    push_cast
    rw [hd, he]
    field_simp
    ring
  have hInv : ∀ z : ℂ, z.re ≤ 0 → (z⁻¹).re ≤ 0 := by
    intro z hz
    rw [Complex.inv_re]
    exact div_nonpos_of_nonpos_of_nonneg hz (Complex.normSq_nonneg z)
  have hRe := congrArg Complex.re hSum
  simp only [Complex.add_re, Complex.ofReal_re] at hRe
  have hPosQ : 0 < -d / e := div_pos (neg_pos.mpr hLinear) hConstant
  have i1 := hInv z₁ (hNonpos z₁ (Or.inl rfl))
  have i2 := hInv z₂ (hNonpos z₂ (Or.inr (Or.inl rfl)))
  have i3 := hInv z₃ (hNonpos z₃ (Or.inr (Or.inr (Or.inl rfl))))
  have i4 := hInv z₄ (hNonpos z₄ (Or.inr (Or.inr (Or.inr rfl))))
  linarith

/-- The linearized eight-variable mass-action system has a growing eigenmode. -/
theorem substrateCycle_unstable_mode :
    ∃ (s : ℂ) (u v : Fin 4 → ℂ), 0 < s.re ∧ v ≠ 0 ∧
      (∀ i, cycleSubstrateLinear u v i = s * u i) ∧
      ∀ i, cycleComplexLinear u v i = s * v i := by
  obtain ⟨s, hs, hRoot⟩ := quartic_exists_root_re_pos (117 / 4) (607 / 4) (-(11 / 2)) 2
    (by norm_num) (by norm_num)
  push_cast at hRoot
  let p : ℂ := -(5 * s + 4)
  let q : ℂ := s ^ 2 + 41 / 4 * s + 1
  let x : ℂ := ((s + 25 / 4) * p + 5 * q) / 4
  let y : ℂ := 9 * p + (s + 18) * q
  refine ⟨s, ![x, y, -x, -y], ![p, q, -p, -q], hs, ?_, ?_, ?_⟩
  · intro hZero
    have h0 : p = 0 := by simpa using congrFun hZero 0
    have hRe := congrArg Complex.re h0
    simp [p] at hRe
    linarith
  · intro i
    fin_cases i <;>
      simp [cycleSubstrateLinear, cycleBindingLinear, cycleOn, cycleOff, cycleCat, cyclePartner,
        cycleSteadyS, x, y, p, q] <;>
      first
        | ring
        | linear_combination hRoot
        | linear_combination -hRoot
  · intro i
    fin_cases i <;>
      simp [cycleComplexLinear, cycleBindingLinear, cycleOn, cycleOff, cycleCat, cyclePartner,
        cycleSteadyS, x, y, p, q] <;>
      ring

end Coelestis.Kinetics
