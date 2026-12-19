import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# PL-07 · Alfvén waves in linearized ideal MHD

A perfectly conducting, incompressible fluid of uniform mass density `ρ₀ > 0` sits in a
uniform magnetic field `B₀` (SI units, vacuum permeability `μ₀ > 0`). Small perturbations of
velocity `δv`, magnetic field `δb` and total pressure `δp_tot = δp + B₀·δb/μ₀` are taken as
plane waves `∝ exp(i(k·x − ωt))` with a real wavevector `k ∈ ℝ³` and a real frequency `ω`;
their complex amplitudes are vectors `δv, δb : Fin 3 → ℂ` and a number `δp : ℂ`.

**The model.** Substituting `∂ₜ ↦ −iω` and `∇ ↦ ik` in the linearized ideal incompressible
MHD equations (momentum, induction, `∇·v = 0`, `∇·B = 0`) gives the algebraic system
`AlfvenMode`:
* `−iωρ₀ δv = i(k·B₀) δb / μ₀ − i k δp`,
* `−iω δb = i(k·B₀) δv`,
* `k·δv = 0` and `k·δb = 0`.

These amplitude equations are the stated starting point. Deriving them from the nonlinear
ideal-MHD partial differential equations (PL-06, still to do) is not covered.

**Results.** With `v_A = B₀ / √(μ₀ρ₀)` the Alfvén velocity:
* `alfven_dispersion`: a solution with `δv ≠ 0` or `δb ≠ 0` exists exactly when
  `ω² = (k·v_A)²`, i.e. `ω = ±k·v_A`. No assumption `k ≠ 0` is needed: for `k = 0` both sides
  say `ω = 0`.
* `alfven_pressure_vanishes`: for `k ≠ 0` every solution has `δp = 0` (dot the momentum
  equation with `k` and use the two transversality conditions).
* `alfven_polarization`: on the branch `ω = s (k·v_A)`, `s = ±1`, with `k·B₀ ≠ 0`, the
  perturbations are locked together as `δb = −s √(μ₀ρ₀) δv` (and `δp = 0`).

Proof sketch: dotting the momentum equation with `k` kills `k δp`; eliminating `δb` (or `δv`)
between the two remaining equations gives `(ω²μ₀ρ₀ − (k·B₀)²) δv = 0` and the same for `δb`.
Conversely a nonzero complex vector orthogonal to `k` always exists in three dimensions, and
`δb = −(k·B₀/ω) δv` (or `δb = 0` when `ω = 0`) completes a solution.

Not covered: compressibility (fast and slow magnetosonic waves), resistivity and viscosity,
Hall and kinetic effects, nonuniform backgrounds, and the case `k·B₀ = 0`, where `ω = 0` and
`δb` is not tied to `δv`.

Catalogue id: PL-07.
-/

namespace Coelestis.Plasma

open Complex

/-- The Alfvén velocity `v_A = B₀ / √(μ₀ ρ₀)` of a uniform field `B₀` in a fluid of mass
density `ρ₀` (SI units, vacuum permeability `μ₀`). -/
noncomputable def alfvenVelocity (μ₀ ρ₀ : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (μ₀ * ρ₀))⁻¹ • B₀

/-- The plane-wave amplitude equations of linearized ideal incompressible MHD about a uniform
field `B₀` and density `ρ₀`, for perturbations `∝ exp(i(k·x − ωt))` with real `k` and `ω`:
complex velocity amplitude `δv`, magnetic amplitude `δb` and total-pressure amplitude `δp`.
Component by component,
* momentum: `−iωρ₀ δvᵢ = i(k·B₀) δbᵢ / μ₀ − i kᵢ δp`,
* induction: `−iω δbᵢ = i(k·B₀) δvᵢ`,
* incompressibility `k·δv = 0` and `div b = 0`, i.e. `k·δb = 0`. -/
def AlfvenMode (μ₀ ρ₀ ω : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (δv δb : Fin 3 → ℂ) (δp : ℂ) : Prop :=
  (∀ i, -(I * ω * ρ₀) * δv i =
      I * ((inner ℝ k B₀ / μ₀ : ℝ) : ℂ) * δb i - I * (k i : ℂ) * δp) ∧
  (∀ i, -(I * ω) * δb i = I * (inner ℝ k B₀ : ℂ) * δv i) ∧
  ∑ i, (k i : ℂ) * δv i = 0 ∧
  ∑ i, (k i : ℂ) * δb i = 0

private lemma alfven_inner_eq_sum (k B : EuclideanSpace ℝ (Fin 3)) : inner ℝ k B = ∑ i, k i * B i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma alfven_pressure_mul_inner_self {μ₀ ρ₀ ω : ℝ} {B₀ k : EuclideanSpace ℝ (Fin 3)}
    {δv δb : Fin 3 → ℂ} {δp : ℂ} (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) :
    ((inner ℝ k k : ℝ) : ℂ) * δp = 0 := by
  obtain ⟨hMom, -, hv, hb⟩ := hMode
  have h : I * (((inner ℝ k k : ℝ) : ℂ) * δp) = 0 := by
    rw [alfven_inner_eq_sum]
    simp only [Fin.sum_univ_three] at hv hb ⊢
    push_cast
    linear_combination (k 0 : ℂ) * hMom 0 + (k 1 : ℂ) * hMom 1 + (k 2 : ℂ) * hMom 2 +
      I * ω * ρ₀ * hv + I * ((inner ℝ k B₀ / μ₀ : ℝ) : ℂ) * hb
  simpa [I_ne_zero] using h

private lemma alfven_k_mul_pressure {μ₀ ρ₀ ω : ℝ} {B₀ k : EuclideanSpace ℝ (Fin 3)}
    {δv δb : Fin 3 → ℂ} {δp : ℂ} (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) (i : Fin 3) :
    (k i : ℂ) * δp = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have h := alfven_pressure_mul_inner_self hMode
    have hkk : ((inner ℝ k k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inner_self_ne_zero.mpr hk)
    simp [(mul_eq_zero.mp h).resolve_left hkk]

/-- With `k ≠ 0`, every plane-wave solution has vanishing total-pressure perturbation. -/
theorem alfven_pressure_vanishes (μ₀ ρ₀ ω : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (δv δb : Fin 3 → ℂ) (δp : ℂ) (hk : k ≠ 0)
    (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) : δp = 0 := by
  have h := alfven_pressure_mul_inner_self hMode
  have hkk : ((inner ℝ k k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inner_self_ne_zero.mpr hk)
  exact (mul_eq_zero.mp h).resolve_left hkk

/-- The two reduced component equations, after the pressure term drops out. -/
private lemma alfven_reduced {μ₀ ρ₀ ω : ℝ} {B₀ k : EuclideanSpace ℝ (Fin 3)}
    {δv δb : Fin 3 → ℂ} {δp : ℂ} (hμ₀ : μ₀ ≠ 0) (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp)
    (i : Fin 3) :
    -((ω : ℂ) * ρ₀ * μ₀) * δv i = (inner ℝ k B₀ : ℂ) * δb i ∧
      (ω : ℂ) * δb i = -(inner ℝ k B₀ : ℂ) * δv i := by
  have hp := alfven_k_mul_pressure hMode i
  obtain ⟨hMom, hInd, -, -⟩ := hMode
  have hμC : (μ₀ : ℂ) ≠ 0 := by exact_mod_cast hμ₀
  have hc : ((inner ℝ k B₀ / μ₀ : ℝ) : ℂ) * μ₀ = (inner ℝ k B₀ : ℂ) := by
    push_cast; field_simp
  constructor
  · linear_combination (-I * μ₀) * hMom i +
      (-((ω : ℂ) * ρ₀ * μ₀ * δv i) - μ₀ * ((inner ℝ k B₀ / μ₀ : ℝ) : ℂ) * δb i +
        μ₀ * (k i : ℂ) * δp) * I_sq + δb i * hc - μ₀ * hp
  · linear_combination I * hInd i + ((ω : ℂ) * δb i + (inner ℝ k B₀ : ℂ) * δv i) * I_sq

private lemma inner_alfvenVelocity_sq {μ₀ ρ₀ : ℝ} (hμ₀ : 0 < μ₀) (hρ₀ : 0 < ρ₀)
    (B₀ k : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ k (alfvenVelocity μ₀ ρ₀ B₀) ^ 2 = inner ℝ k B₀ ^ 2 / (μ₀ * ρ₀) := by
  have hpos : 0 < μ₀ * ρ₀ := mul_pos hμ₀ hρ₀
  have hs : Real.sqrt (μ₀ * ρ₀) ^ 2 = μ₀ * ρ₀ := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (μ₀ * ρ₀) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [alfvenVelocity, real_inner_smul_right, mul_pow, inv_pow, hs]
  field_simp

/-- A transverse direction: a nonzero complex vector orthogonal to a real wavevector. -/
private lemma exists_transverse_amplitude (k : EuclideanSpace ℝ (Fin 3)) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ ∑ i, (k i : ℂ) * u i = 0 := by
  by_cases h : k 0 = 0 ∧ k 1 = 0
  · refine ⟨![1, 0, 0], fun h1 => by simpa using congrFun h1 0, ?_⟩
    simp [Fin.sum_univ_three, h.1]
  · refine ⟨![(k 1 : ℂ), -(k 0 : ℂ), 0], fun h1 => h ?_, ?_⟩
    · have h0 := congrFun h1 0
      have h1' := congrFun h1 1
      simp at h0 h1'
      exact ⟨h1', h0⟩
    · simp [Fin.sum_univ_three]; ring

/-- **Alfvén waves.** A plane wave with nonzero velocity or magnetic amplitude solves the
linearized ideal incompressible MHD amplitude equations exactly when `ω² = (k · v_A)²`. -/
theorem alfven_dispersion (μ₀ ρ₀ ω : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (hμ₀ : 0 < μ₀) (hρ₀ : 0 < ρ₀) :
    (∃ (δv δb : Fin 3 → ℂ) (δp : ℂ), (δv ≠ 0 ∨ δb ≠ 0) ∧ AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) ↔
      ω ^ 2 = inner ℝ k (alfvenVelocity μ₀ ρ₀ B₀) ^ 2 := by
  rw [inner_alfvenVelocity_sq hμ₀ hρ₀]
  have hpos : 0 < μ₀ * ρ₀ := mul_pos hμ₀ hρ₀
  set a := inner ℝ k B₀ with ha
  constructor
  · rintro ⟨δv, δb, δp, hNon, hMode⟩
    have key : ((ω ^ 2 * ρ₀ * μ₀ - a ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      rcases hNon with hv | hb
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        obtain ⟨r1, r2⟩ := alfven_reduced hμ₀.ne' hMode i
        have : ((ω : ℂ) ^ 2 * ρ₀ * μ₀ - (a : ℂ) ^ 2) * δv i = 0 := by
          linear_combination (-(ω : ℂ)) * r1 - (a : ℂ) * r2
        exact (mul_eq_zero.mp this).resolve_right hi
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
        obtain ⟨r1, r2⟩ := alfven_reduced hμ₀.ne' hMode i
        have : ((ω : ℂ) ^ 2 * ρ₀ * μ₀ - (a : ℂ) ^ 2) * δb i = 0 := by
          linear_combination ((ω : ℂ) * ρ₀ * μ₀) * r2 + (a : ℂ) * r1
        exact (mul_eq_zero.mp this).resolve_right hi
    have key' : ω ^ 2 * ρ₀ * μ₀ - a ^ 2 = 0 := by exact_mod_cast key
    field_simp
    linear_combination key'
  · intro hdisp
    have hd : ω ^ 2 * (μ₀ * ρ₀) = a ^ 2 := by
      rw [hdisp]; field_simp
    obtain ⟨u, hu0, huk⟩ := exists_transverse_amplitude k
    by_cases hω : ω = 0
    · have ha0 : a = 0 := by
        have : a ^ 2 = 0 := by rw [← hd, hω]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨u, 0, 0, Or.inl hu0, ?_, ?_, huk, by simp⟩
      · intro i; simp [hω, ← ha, ha0]
      · intro i; simp [hω, ← ha, ha0]
    · have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
      have hμC : (μ₀ : ℂ) ≠ 0 := by exact_mod_cast hμ₀.ne'
      have hdC : (ω : ℂ) ^ 2 * (μ₀ * ρ₀) = (a : ℂ) ^ 2 := by exact_mod_cast hd
      refine ⟨u, fun i => -((a : ℂ) / ω) * u i, 0, Or.inl hu0, ?_, ?_, huk, ?_⟩
      · intro i
        push_cast
        field_simp
        linear_combination (-u i) * hdC
      · intro i
        field_simp
        rw [ha]; ring
      · simp_rw [mul_left_comm (k _ : ℂ), ← Finset.mul_sum, huk, mul_zero]

/-- **Alfvén-wave polarization.** On the branch `ω = s (k · v_A)` with `s = ±1` and
`k · B₀ ≠ 0`, the total-pressure perturbation vanishes and `δb = −s √(μ₀ρ₀) δv`. -/
theorem alfven_polarization (μ₀ ρ₀ ω s : ℝ) (B₀ k : EuclideanSpace ℝ (Fin 3))
    (δv δb : Fin 3 → ℂ) (δp : ℂ) (hμ₀ : 0 < μ₀) (hρ₀ : 0 < ρ₀)
    (hs : s = 1 ∨ s = -1) (hkB : inner ℝ k B₀ ≠ 0)
    (hω : ω = s * inner ℝ k (alfvenVelocity μ₀ ρ₀ B₀))
    (hMode : AlfvenMode μ₀ ρ₀ ω B₀ k δv δb δp) :
    δp = 0 ∧ ∀ i, δb i = -((s * Real.sqrt (μ₀ * ρ₀) : ℝ) : ℂ) * δv i := by
  have hk : k ≠ 0 := by rintro rfl; simp at hkB
  refine ⟨alfven_pressure_vanishes μ₀ ρ₀ ω B₀ k δv δb δp hk hMode, fun i => ?_⟩
  have hpos : 0 < μ₀ * ρ₀ := mul_pos hμ₀ hρ₀
  have hsq0 : Real.sqrt (μ₀ * ρ₀) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [alfvenVelocity, real_inner_smul_right] at hω
  have hω0 : ω ≠ 0 := by
    rw [hω]; exact mul_ne_zero hs0 (mul_ne_zero (inv_ne_zero hsq0) hkB)
  have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hrel : ω * (s * Real.sqrt (μ₀ * ρ₀)) = inner ℝ k B₀ := by
    rw [hω]; field_simp; linear_combination hs2
  have hrelC : (ω : ℂ) * ((s * Real.sqrt (μ₀ * ρ₀) : ℝ) : ℂ) = (inner ℝ k B₀ : ℂ) := by
    exact_mod_cast hrel
  obtain ⟨-, r2⟩ := alfven_reduced hμ₀.ne' hMode i
  apply mul_left_cancel₀ hωC
  linear_combination r2 + δv i * hrelC
end Coelestis.Plasma
