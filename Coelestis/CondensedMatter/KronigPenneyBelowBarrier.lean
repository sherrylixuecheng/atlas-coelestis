import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import LeanCondensedMatter.Models.KronigPenney

/-!
# Kronig–Penney band condition below the barrier top and the delta-barrier limit (CD-03)

Setting. One cell of the square-potential Kronig–Penney chain: a well of width `a` at potential
zero followed by a barrier of width `b` and height `V0`; the period is `a + b`. Transfer matrices
act on the column `(ψ, ψ')` from left to right, so the one-cell matrix is the barrier matrix
times the well matrix, and the discriminant is half its trace (the convention of the imported
parent CD-03). For energies `0 < E < V0` the well wave number is `α = √(2mE)/ħ` and the barrier
decay constant is `β = √(2m(V0 − E))/ħ`; the barrier transfer matrix is the evanescent one
`[[cosh βb, sinh βb / β], [β sinh βb, cosh βb]]`.

Results.
* `kpBelowBarrier_half_trace`: for `α ≠ 0`, `β ≠ 0`, half the one-cell trace equals
  `cos(αa) cosh(βb) + (β² − α²)/(2αβ) · sin(αa) sinh(βb)`.
* `kpBelowBarrier_band_condition`: with the physical wave numbers (`m > 0`, `ħ > 0`,
  `0 < E < V0`), the Bloch condition `cos(k(a+b)) = tr M / 2` is the sinh/cosh band condition.
* `kpAboveBarrier_continuation`: the parent's above-barrier closed form
  `cos(q_b b) cos(q_w w) − ((q_b/q_w + q_w/q_b)/2) sin(q_b b) sin(q_w w)`, read over `ℂ`, evaluated
  at `q_w = α`, `q_b = iβ`, is exactly the below-barrier expression (analytic continuation).
* `kpBelowBarrier_delta_limit`: along any filter on which `b → 0`, `β b > 0` eventually and
  `β² b → 2P/a`, the discriminant tends to `cos(αa) + P · (sin(αa)/(αa))`.
* `kpBelowBarrier_delta_limit_fixed_strength`: the delta-barrier limit itself. Normalization:
  `P = m V0 a b / ħ²` is held fixed as `b → 0⁺`. Then `2mV0/ħ² = 2P/(ab)` and `2mE/ħ² = α²`, so
  `β² = 2P/(ab) − α²` exactly; the theorem takes this `β` and assumes `P > 0`, `a > 0`.

Proof sketch. The trace is a 2×2 product followed by `α α⁻¹ = β β⁻¹ = 1`. The continuation uses
`cos(xi) = cosh x`, `sin(xi) = i sinh x` and `i² = −1`. For the limit, `βb = √((β²b)·b) → 0`,
`sinh y / y → 1` is the derivative of `sinh` at zero, and the discriminant is rewritten as
`cos(αa) cosh(βb) + ((β²b − α²b)/(2α)) sin(αa) (sinh(βb)/(βb))`.

Not covered: derivation of the transfer matrices or of Bloch wavefunctions from the Schrödinger
equation, the energy `E = V0` itself, existence or location of band gaps, and uniformity of the
delta limit in the energy.

Catalogue id: extension of CD-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Filter Topology

/-- Well wave number `√(2mE)/ħ`. -/
noncomputable def kpWellWaveNumber (m hbar E : ℝ) : ℝ :=
  Real.sqrt (2 * m * E) / hbar

/-- Barrier decay constant `√(2m(V0 − E))/ħ` below the barrier top. -/
noncomputable def kpBarrierDecayConstant (m hbar V0 E : ℝ) : ℝ :=
  Real.sqrt (2 * m * (V0 - E)) / hbar

/-- Transfer matrix on `(ψ, ψ')` across the well of width `a` with wave number `α`. -/
noncomputable def kpWellTransfer (α a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (α * a), Real.sin (α * a) / α; -(α * Real.sin (α * a)), Real.cos (α * a)]

/-- Evanescent transfer matrix on `(ψ, ψ')` across a barrier of width `b`, decay constant `β`. -/
noncomputable def kpEvanescentTransfer (β b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh (β * b), Real.sinh (β * b) / β; β * Real.sinh (β * b), Real.cosh (β * b)]

/-- One-cell transfer matrix below the barrier top: well first, barrier second. -/
noncomputable def kpBelowBarrierCellTransfer (α β a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kpEvanescentTransfer β b * kpWellTransfer α a

/-- The below-barrier Kronig–Penney discriminant. -/
noncomputable def kpBelowBarrierDiscriminant (α β a b : ℝ) : ℝ :=
  Real.cos (α * a) * Real.cosh (β * b) +
    (β ^ 2 - α ^ 2) / (2 * α * β) * Real.sin (α * a) * Real.sinh (β * b)

/-- The parent's above-barrier closed form, read over `ℂ`: well wave number `qw`, well width `w`,
barrier wave number `qb`, barrier width `b`. -/
noncomputable def kpAboveBarrierDiscriminantC (qw w qb b : ℂ) : ℂ :=
  Complex.cos (qb * b) * Complex.cos (qw * w) -
    ((qb / qw + qw / qb) / 2) * Complex.sin (qb * b) * Complex.sin (qw * w)

/-- Half the one-cell trace below the barrier top is the sinh/cosh discriminant. -/
theorem kpBelowBarrier_half_trace (α β a b : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (kpBelowBarrierCellTransfer α β a b).trace / 2 = kpBelowBarrierDiscriminant α β a b := by
  unfold kpBelowBarrierCellTransfer kpEvanescentTransfer kpWellTransfer kpBelowBarrierDiscriminant
  rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination
    (-(1 / 2) * Real.sin (α * a) * Real.sinh (β * b) * β * α⁻¹) * (mul_inv_cancel₀ hβ) +
    ((1 / 2) * Real.sin (α * a) * Real.sinh (β * b) * α * β⁻¹) * (mul_inv_cancel₀ hα)

/-- Below the barrier top, the Bloch condition `cos(k(a+b)) = tr M / 2` is the sinh/cosh band
condition with the physical wave numbers. -/
theorem kpBelowBarrier_band_condition {m hbar E V0 : ℝ} (hMass : 0 < m) (hHbar : 0 < hbar)
    (hEnergyPos : 0 < E) (hBelowTop : E < V0) (a b k : ℝ) :
    (Real.cos (k * (a + b)) =
        (kpBelowBarrierCellTransfer (kpWellWaveNumber m hbar E)
          (kpBarrierDecayConstant m hbar V0 E) a b).trace / 2) ↔
      Real.cos (k * (a + b)) =
        kpBelowBarrierDiscriminant (kpWellWaveNumber m hbar E)
          (kpBarrierDecayConstant m hbar V0 E) a b := by
  have hα : kpWellWaveNumber m hbar E ≠ 0 :=
    (div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hMass) hEnergyPos)) hHbar).ne'
  have hβ : kpBarrierDecayConstant m hbar V0 E ≠ 0 :=
    (div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hMass) (sub_pos.mpr hBelowTop)))
      hHbar).ne'
  rw [kpBelowBarrier_half_trace _ _ _ _ hα hβ]

/-- Analytic continuation: the above-barrier closed form at barrier wave number `iβ` is the
below-barrier discriminant. -/
theorem kpAboveBarrier_continuation (α β a b : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    kpAboveBarrierDiscriminantC (α : ℂ) (a : ℂ) ((β : ℂ) * Complex.I) (b : ℂ) =
      ((kpBelowBarrierDiscriminant α β a b : ℝ) : ℂ) := by
  unfold kpAboveBarrierDiscriminantC kpBelowBarrierDiscriminant
  have hArg : (β : ℂ) * Complex.I * (b : ℂ) = ((β : ℂ) * (b : ℂ)) * Complex.I := by ring
  rw [hArg, Complex.cos_mul_I, Complex.sin_mul_I]
  push_cast
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hII : Complex.I * Complex.I⁻¹ = 1 := mul_inv_cancel₀ Complex.I_ne_zero
  have hαα : (α : ℂ) * (α : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hα'
  have hββ : (β : ℂ) * (β : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hβ'
  linear_combination
    (-(1 / 2) * Complex.sin ((α : ℂ) * (a : ℂ)) * Complex.sinh ((β : ℂ) * (b : ℂ)) *
        (β : ℂ) * (α : ℂ)⁻¹) * hI +
    (-(1 / 2) * Complex.sin ((α : ℂ) * (a : ℂ)) * Complex.sinh ((β : ℂ) * (b : ℂ)) *
        (α : ℂ) * (β : ℂ)⁻¹) * hII +
    (-(1 / 2) * Complex.sin ((α : ℂ) * (a : ℂ)) * Complex.sinh ((β : ℂ) * (b : ℂ)) *
        (β : ℂ) * (α : ℂ)⁻¹) * hββ +
    ((1 / 2) * Complex.sin ((α : ℂ) * (a : ℂ)) * Complex.sinh ((β : ℂ) * (b : ℂ)) *
        (α : ℂ) * (β : ℂ)⁻¹) * hαα

/-- `sinh y / y → 1` as `y → 0`, `y ≠ 0`. -/
private lemma sinh_div_self_tendsto :
    Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_sinh 0
  rw [hasDerivAt_iff_tendsto_slope, Real.cosh_zero] at h
  refine h.congr (fun y => ?_)
  rw [slope_def_field, Real.sinh_zero, sub_zero, sub_zero]

/-- Delta-barrier limit along a general filter: barrier width to zero with `β² b → 2P/a`. -/
theorem kpBelowBarrier_delta_limit {ι : Type*} {l : Filter ι} (α a P : ℝ) (β b : ι → ℝ)
    (hPos : ∀ᶠ t in l, 0 < β t ∧ 0 < b t)
    (hWidth : Tendsto b l (𝓝 0))
    (hStrength : Tendsto (fun t => β t ^ 2 * b t) l (𝓝 (2 * P / a))) :
    Tendsto (fun t => kpBelowBarrierDiscriminant α (β t) a (b t)) l
      (𝓝 (Real.cos (α * a) + P * (Real.sin (α * a) / (α * a)))) := by
  have hx : Tendsto (fun t => β t * b t) l (𝓝 0) := by
    have hy : Tendsto (fun t => β t ^ 2 * b t * b t) l (𝓝 (2 * P / a * 0)) :=
      hStrength.mul hWidth
    rw [mul_zero] at hy
    have hs := hy.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr' ?_
    filter_upwards [hPos] with t ht
    rw [show β t ^ 2 * b t * b t = (β t * b t) ^ 2 by ring]
    exact Real.sqrt_sq (mul_pos ht.1 ht.2).le
  have hsinhc : Tendsto (fun t => Real.sinh (β t * b t) / (β t * b t)) l (𝓝 1) := by
    have hw : Tendsto (fun t => β t * b t) l (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hx, ?_⟩
      filter_upwards [hPos] with t ht
      exact Set.mem_compl_singleton_iff.mpr (mul_pos ht.1 ht.2).ne'
    exact sinh_div_self_tendsto.comp hw
  have hcosh : Tendsto (fun t => Real.cosh (β t * b t)) l (𝓝 1) := by
    have h := (Real.continuous_cosh.tendsto 0).comp hx
    rw [Real.cosh_zero] at h
    exact h
  have hcoef : Tendsto (fun t => β t ^ 2 * b t - α ^ 2 * b t) l (𝓝 (2 * P / a - α ^ 2 * 0)) :=
    hStrength.sub (hWidth.const_mul (α ^ 2))
  have hcos : Tendsto (fun _ : ι => Real.cos (α * a)) l (𝓝 (Real.cos (α * a))) :=
    tendsto_const_nhds
  have hsin : Tendsto (fun _ : ι => Real.sin (α * a)) l (𝓝 (Real.sin (α * a))) :=
    tendsto_const_nhds
  have hlim := (hcos.mul hcosh).add (((hcoef.div_const (2 * α)).mul hsin).mul hsinhc)
  have hval : Real.cos (α * a) * 1 + (2 * P / a - α ^ 2 * 0) / (2 * α) * Real.sin (α * a) * 1 =
      Real.cos (α * a) + P * (Real.sin (α * a) / (α * a)) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hPos] with t ht
  have hb0 : b t ≠ 0 := ht.2.ne'
  simp only [kpBelowBarrierDiscriminant]
  linear_combination
    ((β t ^ 2 - α ^ 2) / (2 * α * β t) * Real.sin (α * a) * Real.sinh (β t * b t)) *
      (mul_inv_cancel₀ hb0)

/-- The delta-barrier limit at fixed strength `P = m V0 a b / ħ²`: with `β² = 2P/(ab) − α²`,
the discriminant tends to `cos(αa) + P sin(αa)/(αa)` as `b → 0⁺`. -/
theorem kpBelowBarrier_delta_limit_fixed_strength {α a P : ℝ} (hWell : 0 < a)
    (hStrengthPos : 0 < P) :
    Tendsto (fun b : ℝ => kpBelowBarrierDiscriminant α
        (Real.sqrt (2 * P / (a * b) - α ^ 2)) a b) (𝓝[>] 0)
      (𝓝 (Real.cos (α * a) + P * (Real.sin (α * a) / (α * a)))) := by
  have hδ : 0 < 2 * P / (a * (α ^ 2 + 1)) := by positivity
  have hEv : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ α ^ 2 < 2 * P / (a * b) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with b hb
    have hab : 0 < a * b := mul_pos hWell hb.1
    have h1 : b * (a * (α ^ 2 + 1)) < 2 * P := (lt_div_iff₀ (by positivity)).mp hb.2
    have h2 : α ^ 2 * (a * b) < 2 * P := by nlinarith
    exact ⟨hb.1, (lt_div_iff₀ hab).mpr h2⟩
  have hWidth : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hPos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < Real.sqrt (2 * P / (a * b) - α ^ 2) ∧ 0 < b := by
    filter_upwards [hEv] with b hb
    exact ⟨Real.sqrt_pos.mpr (sub_pos.mpr hb.2), hb.1⟩
  have hStrength : Tendsto (fun b : ℝ => Real.sqrt (2 * P / (a * b) - α ^ 2) ^ 2 * b) (𝓝[>] 0)
      (𝓝 (2 * P / a)) := by
    have hlin : Tendsto (fun b : ℝ => 2 * P / a - α ^ 2 * b) (𝓝[>] 0)
        (𝓝 (2 * P / a - α ^ 2 * 0)) :=
      tendsto_const_nhds.sub (hWidth.const_mul (α ^ 2))
    rw [mul_zero, sub_zero] at hlin
    refine hlin.congr' ?_
    filter_upwards [hEv] with b hb
    have hb0 : b ≠ 0 := hb.1.ne'
    rw [Real.sq_sqrt (sub_pos.mpr hb.2).le]
    linear_combination (-(2 * P / a)) * (mul_inv_cancel₀ hb0)
  exact kpBelowBarrier_delta_limit α a P (fun b => Real.sqrt (2 * P / (a * b) - α ^ 2))
    (fun b => b) hPos hWidth hStrength

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-03 restore: transfer matrices from the Schrödinger equation and gap opening

Above the barrier top (the imported parent's regime, `V0 < E`), a solution of
`ψ'' = -q² ψ` on an interval of width `w` carries `(ψ, ψ')` across it by the
imported `regionTransfer q w` (ODE uniqueness through the conserved quantity
`u'² + q² u²` of the difference from the explicit sin/cos solution). Chaining
the well and the barrier, every `C¹` solution of the piecewise-constant
time-independent Schrödinger equation `-(ħ²/2m) ψ'' + V ψ = E ψ` across one
cell is carried by the imported `oneCellTransfer`.

Gap opening: let `θ_w = q_w w` and `θ_b = q_b b` be the well and barrier phases.
For `V0 > 0` the closed-form discriminant at `θ_w + θ_b = nπ` equals
`(-1)ⁿ (1 + (κ - 1) sin² θ_w)` with `κ = (q_b/q_w + q_w/q_b)/2 > 1`. So the energy
is forbidden unless `sin θ_w = 0` (both regions hold whole half-wavelengths;
there the gap closes). For every `n` above the threshold phase such an energy
above the barrier exists.
-/

open Matrix

open QuantumTheory.Models.KronigPenney in
/-- **Transfer matrix from the ODE.** If `ψ` is differentiable with derivative
`ψ'` on `[x₀, x₀ + w]`, `ψ'` is continuous there and `ψ'' = -q² ψ` inside, then
`(ψ, ψ')` at `x₀ + w` is `regionTransfer q w` applied to `(ψ, ψ')` at `x₀`. -/
theorem kp_regionTransfer_of_ode {q w x₀ : ℝ} (hq : q ≠ 0) (hw : 0 < w)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ x ∈ Set.Icc x₀ (x₀ + w), HasDerivAt ψ (ψ' x) x)
    (hψ'c : ContinuousOn ψ' (Set.Icc x₀ (x₀ + w)))
    (hode : ∀ x ∈ Set.Ioo x₀ (x₀ + w), HasDerivAt ψ' (-q ^ 2 * ψ x) x) :
    ![ψ (x₀ + w), ψ' (x₀ + w)] = regionTransfer q w *ᵥ ![ψ x₀, ψ' x₀] := by
  set A := ψ x₀
  set B := ψ' x₀
  let φ : ℝ → ℝ := fun x => A * Real.cos (q * (x - x₀)) + B * Real.sin (q * (x - x₀)) / q
  let φ' : ℝ → ℝ := fun x => -(A * q * Real.sin (q * (x - x₀))) + B * Real.cos (q * (x - x₀))
  have hφ : ∀ x, HasDerivAt φ (φ' x) x := by
    intro x
    have hlin : HasDerivAt (fun x => q * (x - x₀)) q x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul q
    have h := ((hlin.cos.const_mul A).add ((hlin.sin.const_mul B).div_const q))
    convert h using 1
    simp only [φ']
    field_simp
  have hφ' : ∀ x, HasDerivAt φ' (-q ^ 2 * φ x) x := by
    intro x
    have hlin : HasDerivAt (fun x => q * (x - x₀)) q x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul q
    have h := ((hlin.sin.const_mul (A * q)).neg.add (hlin.cos.const_mul B))
    convert h using 1
    simp only [φ]
    field_simp
    ring
  let F : ℝ → ℝ := fun x => (ψ' x - φ' x) ^ 2 + q ^ 2 * (ψ x - φ x) ^ 2
  have hFc : ContinuousOn F (Set.Icc x₀ (x₀ + w)) := by
    have hψc : ContinuousOn ψ (Set.Icc x₀ (x₀ + w)) :=
      fun x hx => (hψ x hx).continuousAt.continuousWithinAt
    have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
    have hφ'c : Continuous φ' := continuous_iff_continuousAt.mpr fun x => (hφ' x).continuousAt
    exact ((hψ'c.sub hφ'c.continuousOn).pow 2).add
      (continuousOn_const.mul ((hψc.sub hφc.continuousOn).pow 2))
  have hFd : ∀ x ∈ Set.Ioo x₀ (x₀ + w), HasDerivAt F 0 x := by
    intro x hx
    have h1 := ((hode x hx).sub (hφ' x)).pow 2
    have h2 := (((hψ x (Set.Ioo_subset_Icc_self hx)).sub (hφ x)).pow 2).const_mul (q ^ 2)
    convert h1.add h2 using 1
    simp only [Nat.cast_ofNat, Pi.sub_apply]
    ring
  have hF0 : F x₀ = 0 := by simp [F, φ, φ', A, B]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) (by linarith : x₀ < x₀ + w)
    hFc hFd
  have hFw : F (x₀ + w) = 0 := by
    rw [hF0] at hslope
    have hw' : (x₀ + w - x₀) ≠ 0 := by linarith
    field_simp at hslope
    linarith
  have hq2 : 0 < q ^ 2 := by positivity
  have hu : ψ (x₀ + w) - φ (x₀ + w) = 0 := by
    have : (ψ (x₀ + w) - φ (x₀ + w)) ^ 2 = 0 := by
      have := sq_nonneg (ψ' (x₀ + w) - φ' (x₀ + w))
      have h3 := sq_nonneg (ψ (x₀ + w) - φ (x₀ + w))
      simp only [F] at hFw
      nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hv : ψ' (x₀ + w) - φ' (x₀ + w) = 0 := by
    have : (ψ' (x₀ + w) - φ' (x₀ + w)) ^ 2 = 0 := by
      simp only [F] at hFw
      rw [hu] at hFw
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  ext i
  fin_cases i
  · simp [regionTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [φ] at hu
    rw [show x₀ + w - x₀ = w by ring] at hu
    linear_combination hu
  · simp [regionTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [φ'] at hv
    rw [show x₀ + w - x₀ = w by ring] at hv
    linear_combination hv

open QuantumTheory.Models.KronigPenney in
/-- The squared local wave number is `2m(E - V)/ħ²` above the potential. -/
theorem kp_waveNumber_sq (params : Parameters) (hregular : params.IsRegular) {V E : ℝ}
    (hVE : V < E) :
    waveNumber params V E ^ 2 = 2 * params.particleMass * (E - V) / params.hbar ^ 2 := by
  rw [waveNumber, div_pow, Real.sq_sqrt]
  exact (mul_pos (mul_pos two_pos hregular.particleMass_pos) (sub_pos.mpr hVE)).le

open QuantumTheory.Models.KronigPenney in
/-- **One-cell transfer matrix from the Schrödinger equation.** On the cell
`[0, a]` (well `[0, w]` at potential `0`, barrier `[w, a]` at `V0`, energy `E`
in the imported domain above the barrier), let `ψ` be `C¹` with derivative
`ψ'` and satisfy `-(ħ²/2m) ψ'' + V ψ = E ψ` inside each region. Then
`(ψ(a), ψ'(a))` is the imported `oneCellTransfer` applied to `(ψ(0), ψ'(0))`. -/
theorem kp_oneCellTransfer_of_schrodinger (params : Parameters) (hregular : params.IsRegular)
    {E : ℝ} (hE : inEnergyDomain params E) {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ x ∈ Set.Icc 0 params.period, HasDerivAt ψ (ψ' x) x)
    (hψ'c : ContinuousOn ψ' (Set.Icc 0 params.period))
    (hwell : ∀ x ∈ Set.Ioo 0 params.wellWidth, ∃ ψ'' : ℝ, HasDerivAt ψ' ψ'' x ∧
      -(params.hbar ^ 2 / (2 * params.particleMass)) * ψ'' + 0 * ψ x = E * ψ x)
    (hbarrier : ∀ x ∈ Set.Ioo params.wellWidth params.period, ∃ ψ'' : ℝ, HasDerivAt ψ' ψ'' x ∧
      -(params.hbar ^ 2 / (2 * params.particleMass)) * ψ'' + params.barrierHeight * ψ x =
        E * ψ x) :
    ![ψ params.period, ψ' params.period] = oneCellTransfer params E *ᵥ ![ψ 0, ψ' 0] := by
  have hm := hregular.particleMass_pos
  have hh := hregular.hbar_pos
  have hw := hregular.wellWidth_pos
  have hb := hregular.barrierWidth_pos
  have hsum := hregular.widths_sum
  have hVE : params.barrierHeight < E := lt_of_lt_of_le hregular.barrier_below_energyMin hE.1
  have h0E : 0 < E := lt_of_le_of_lt hregular.barrierHeight_nonneg hVE
  have hcoef : ∀ (V ψ'' y : ℝ), V < E →
      -(params.hbar ^ 2 / (2 * params.particleMass)) * ψ'' + V * y = E * y →
      ψ'' = -(waveNumber params V E) ^ 2 * y := by
    intro V ψ'' y hV h
    rw [kp_waveNumber_sq params hregular hV]
    field_simp at h ⊢
    linarith
  have hsub1 : Set.Icc 0 (0 + params.wellWidth) ⊆ Set.Icc 0 params.period := by
    intro x hx; constructor <;> [exact hx.1; linarith [hx.2]]
  have hsub2 : Set.Icc params.wellWidth (params.wellWidth + params.barrierWidth) ⊆
      Set.Icc 0 params.period := by
    intro x hx; constructor <;> [linarith [hx.1]; linarith [hx.2]]
  have step1 := kp_regionTransfer_of_ode (q := wellWaveNumber params E) (x₀ := 0)
    (wellWaveNumber_ne_zero params hregular hE) hw (fun x hx => hψ x (hsub1 hx))
    (hψ'c.mono hsub1) (by
      intro x hx
      rw [zero_add] at hx
      obtain ⟨ψ'', hd, hs⟩ := hwell x hx
      rwa [hcoef 0 ψ'' (ψ x) h0E hs] at hd)
  have step2 := kp_regionTransfer_of_ode (q := barrierWaveNumber params E)
    (x₀ := params.wellWidth) (barrierWaveNumber_ne_zero params hregular hE) hb
    (fun x hx => hψ x (hsub2 hx)) (hψ'c.mono hsub2) (by
      intro x hx
      rw [hsum] at hx
      obtain ⟨ψ'', hd, hs⟩ := hbarrier x hx
      rwa [hcoef params.barrierHeight ψ'' (ψ x) hVE hs] at hd)
  rw [zero_add] at step1
  rw [hsum] at step2
  rw [step2, step1, oneCellTransfer, barrierTransfer, wellTransfer, Matrix.mulVec_mulVec]

open QuantumTheory.Models.KronigPenney in
/-- **Gap opening at phase `nπ`.** For a positive barrier, at an energy of the
imported domain whose total phase `q_w w + q_b b` is `nπ`, the discriminant is
`(-1)ⁿ (1 + (κ - 1) sin²(q_w w))` with `κ - 1 = (q_w - q_b)²/(2 q_w q_b) > 0`. So
the energy lies in a forbidden gap unless `sin(q_w w) = 0`. -/
theorem kp_gap_at_phase (params : Parameters) (hregular : params.IsRegular)
    (hV0 : 0 < params.barrierHeight) {E : ℝ} (hE : inEnergyDomain params E) (n : ℕ)
    (hphase : wellWaveNumber params E * params.wellWidth +
      barrierWaveNumber params E * params.barrierWidth = n * Real.pi) :
    discriminant params E = (-1) ^ n * (1 + (wellWaveNumber params E -
        barrierWaveNumber params E) ^ 2 / (2 * wellWaveNumber params E *
        barrierWaveNumber params E) * Real.sin (wellWaveNumber params E * params.wellWidth) ^ 2) ∧
      (Real.sin (wellWaveNumber params E * params.wellWidth) ≠ 0 →
        ForbiddenGapEnergy params E) := by
  have hVE : params.barrierHeight < E := lt_of_lt_of_le hregular.barrier_below_energyMin hE.1
  set qw := wellWaveNumber params E with hqw
  set qb := barrierWaveNumber params E with hqb
  have hqw0 : 0 < qw := by
    have hne := wellWaveNumber_ne_zero params hregular hE
    have : 0 ≤ qw := div_nonneg (Real.sqrt_nonneg _) hregular.hbar_pos.le
    exact lt_of_le_of_ne this (Ne.symm hne)
  have hqb0 : 0 < qb := by
    have hne := barrierWaveNumber_ne_zero params hregular hE
    have : 0 ≤ qb := div_nonneg (Real.sqrt_nonneg _) hregular.hbar_pos.le
    exact lt_of_le_of_ne this (Ne.symm hne)
  have hlt : qb < qw := by
    have h1 := kp_waveNumber_sq params hregular (V := 0) (E := E) (by linarith)
    have h2 := kp_waveNumber_sq params hregular (V := params.barrierHeight) hVE
    have hsq : qb ^ 2 < qw ^ 2 := by
      change barrierWaveNumber params E ^ 2 < wellWaveNumber params E ^ 2
      rw [barrierWaveNumber, wellWaveNumber, barrierPotential, wellPotential, h1, h2]
      apply div_lt_div_of_pos_right _ (pow_pos hregular.hbar_pos 2)
      nlinarith [hregular.particleMass_pos]
    nlinarith
  set θ := qw * params.wellWidth with hθ
  have hb : qb * params.barrierWidth = n * Real.pi - θ := by linarith
  have hD : discriminant params E = (-1) ^ n * (1 + (qw - qb) ^ 2 / (2 * qw * qb) *
      Real.sin θ ^ 2) := by
    rw [discriminant_eq_closedForm params hregular hE, ← hqw, ← hqb, hb, Real.cos_sub,
      Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    field_simp
    rw [← hθ]
    linear_combination (2 * qw * qb * (-1) ^ n) * Real.sin_sq_add_cos_sq θ
  refine ⟨hD, fun hs => ⟨hE, ?_⟩⟩
  rw [hD, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hpos : 0 < (qw - qb) ^ 2 / (2 * qw * qb) * Real.sin θ ^ 2 := by
    apply mul_pos
    · exact div_pos (by nlinarith) (mul_pos (mul_pos two_pos hqw0) hqb0)
    · exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  rw [abs_of_pos (by linarith)]
  linarith

open QuantumTheory.Models.KronigPenney in
/-- **Every phase multiple is reached.** For a positive barrier, every `nπ`
above the threshold phase `√(2m V0)/ħ · w` is the total phase `q_w w + q_b b`
of some energy above the barrier top. -/
theorem kp_exists_energy_phase (params : Parameters) (hregular : params.IsRegular) (n : ℕ)
    (hn : wellWaveNumber params params.barrierHeight * params.wellWidth < n * Real.pi) :
    ∃ E, params.barrierHeight < E ∧ wellWaveNumber params E * params.wellWidth +
      barrierWaveNumber params E * params.barrierWidth = n * Real.pi := by
  have hm := hregular.particleMass_pos
  have hh := hregular.hbar_pos
  have hw := hregular.wellWidth_pos
  have hb := hregular.barrierWidth_pos
  have hV := hregular.barrierHeight_nonneg
  let f : ℝ → ℝ := fun E => wellWaveNumber params E * params.wellWidth +
    barrierWaveNumber params E * params.barrierWidth
  have hf : Continuous f := by
    simp only [f, wellWaveNumber, barrierWaveNumber, waveNumber]
    fun_prop
  have hf0 : f params.barrierHeight < n * Real.pi := by
    simp [f, barrierWaveNumber, waveNumber, barrierPotential] at hn ⊢
    exact hn
  set K := (n * Real.pi * params.hbar / params.wellWidth) ^ 2 / (2 * params.particleMass)
  have hK : 0 ≤ K := by positivity
  set E₁ := params.barrierHeight + K + 1
  have hf1 : n * Real.pi ≤ f E₁ := by
    have hwq : n * Real.pi ≤ wellWaveNumber params E₁ * params.wellWidth := by
      rw [wellWaveNumber, waveNumber, wellPotential, sub_zero]
      have h2K : 2 * params.particleMass * K =
          (n * Real.pi * params.hbar / params.wellWidth) ^ 2 := by
        simp only [K]; field_simp
      have hs : n * Real.pi * params.hbar / params.wellWidth ≤
          Real.sqrt (2 * params.particleMass * E₁) := by
        apply Real.le_sqrt_of_sq_le
        rw [← h2K]
        simp only [E₁]
        nlinarith
      calc (n : ℝ) * Real.pi
          = (n * Real.pi * params.hbar / params.wellWidth) / params.hbar * params.wellWidth := by
            field_simp
        _ ≤ Real.sqrt (2 * params.particleMass * E₁) / params.hbar * params.wellWidth := by
            gcongr
    have hbq : 0 ≤ barrierWaveNumber params E₁ * params.barrierWidth :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hh.le) hb.le
    simp only [f]
    linarith
  have hle : params.barrierHeight ≤ E₁ := by simp only [E₁]; linarith
  obtain ⟨E, hEI, hfE⟩ := intermediate_value_Icc hle hf.continuousOn ⟨hf0.le, hf1⟩
  refine ⟨E, lt_of_le_of_ne hEI.1 ?_, hfE⟩
  rintro rfl
  exact absurd hfE hf0.ne

end Coelestis.CondensedMatter
