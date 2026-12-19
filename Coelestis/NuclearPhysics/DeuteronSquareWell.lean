import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# NP-28 · Deuteron in a square well: bound-state condition

**Theory.** The deuteron as a proton-neutron pair with reduced mass `μ` in an attractive
three-dimensional finite square well `V(r) = −V₀` for `r ≤ R` and `V(r) = 0` for `r > R`.
For an s-wave (`l = 0`) bound state of energy `E` with `−V₀ < E < 0`, write `ψ(r) = u(r)/r`; the
radial equation is `u'' = (2μ/ħ²)(V(r) − E) u` with `u(0) = 0`. With
`K = √(2μ(V₀ + E))/ħ` and `κ = √(−2μE)/ħ` the solutions are `u = A sin(K r)` inside and
`u = B e^{−κ r}` outside, and matching `u` and `u'` at `r = R` gives `K cot(K R) = −κ`.
In the dimensionless variables `ξ = K R`, `η = κ R` the condition reads `ξ cos ξ + η sin ξ = 0`
on the circle `ξ² + η² = 2μV₀R²/ħ²`. This is the odd-parity condition of the one-dimensional
finite square well.

* A bound state exists iff `V₀ R² > π² ħ² / (8 μ)`.
* There is at most one bound state when `V₀ R² ≤ 9 π² ħ² / (8 μ)`, hence exactly one for
  `π² ħ² / (8 μ) < V₀ R² ≤ 9 π² ħ² / (8 μ)`.

**Setting and assumptions.** Real parameters `hbar > 0`, `μ > 0`, `V₀ > 0` and `R > 0`. The
bound-state predicate `IsSWaveBoundState hbar μ V₀ R E` is `−V₀ < E < 0` together with the matching
condition `K cot(K R) = −κ` (`Real.cot = cos / sin`). The ansatz
`swaveU A B K κ R r` (`A sin(K r)` for `r ≤ R`, `B e^{−κ r}` for `r > R`) and its piecewise
derivative `swaveDU` are explicit definitions. The theorems show that the matching condition is
exactly the condition that this ansatz, with `A ≠ 0`, is continuously differentiable across
`r = R`; that the ansatz satisfies `u(0) = 0`, the radial equation on both sides of `r = R`, and
`u(r) → 0` as `r → ∞`.

**Not covered here.** That every solution of the radial equation is of the ansatz form (uniqueness
for the linear ODE on each side), the exclusion of `E ≤ −V₀` and `E ≥ 0` from the spectrum
(they are excluded by definition), square integrability of `u` and normalization, the
self-adjoint Hamiltonian on `L²(ℝ³)`, higher partial waves, the tensor force and the D-state
admixture of the real deuteron, and numerical values of `V₀` or `R`.

**Proof sketch.** `squareWell_cot_eq_iff` turns `K cot x = −κ` into `K cos x + κ sin x = 0`
(the case `sin x = 0` is impossible on both sides). Matching: `A ≠ 0` cancels; conversely
`A = 1`, `B = sin(KR) e^{κR}`. The derivative at `r = R` glues the one-sided derivatives on
`(−∞, R]` and `[R, ∞)`. Off `r = R` the radial equation is the chain rule plus `K²`, `κ²`.
For the thresholds, pass to `ξ = K R`, `η = κ R` with `ξ² + η² = 2μV₀R²/ħ²`.
A root has `ξ > π/2` (on `(0, π/2]` both terms are nonnegative and one is positive), which gives
necessity. Existence for radius `ρ > π/2`: the function `ξ cos ξ + √(ρ² − ξ²) sin ξ` is positive
at `π/2` and negative at `min(ρ, π)`; apply the intermediate value theorem. Uniqueness for
`ρ ≤ 3π/2`: a root lies in `(π/2, π)` (on `[π, 3π/2)` both terms are nonpositive and one is
negative), where `η = ξ tan(ξ − π/2)` strictly increases in `ξ` while `η = √(ρ² − ξ²)` strictly
decreases. The energy is recovered as `E = −ħ²κ²/(2μ)`.

Catalogue id: NP-28.
-/

namespace Coelestis.NuclearPhysics

open Real Filter Topology

/-- Interior wave number `K = √(2μ(V₀ + E))/ħ` of the square well of depth `V₀`. -/
noncomputable def wellWaveNumber (hbar μ V₀ E : ℝ) : ℝ :=
  Real.sqrt (2 * μ * (V₀ + E)) / hbar

/-- Exterior decay constant `κ = √(−2μE)/ħ` of a state of energy `E`. -/
noncomputable def decayConstant (hbar μ E : ℝ) : ℝ :=
  Real.sqrt (-(2 * μ * E)) / hbar

/-- The square-well potential: `−V₀` for `r ≤ R`, `0` for `r > R`. -/
noncomputable def squareWellPotential (V₀ R r : ℝ) : ℝ :=
  if r ≤ R then -V₀ else 0

/-- The s-wave ansatz `u(r)`: `A sin(K r)` for `r ≤ R`, `B e^{−κ r}` for `r > R`. -/
noncomputable def swaveU (A B K κ R r : ℝ) : ℝ :=
  if r ≤ R then A * Real.sin (K * r) else B * Real.exp (-κ * r)

/-- The piecewise derivative of the ansatz: `A K cos(K r)` for `r ≤ R`, `−κ B e^{−κ r}` for
`r > R`. -/
noncomputable def swaveDU (A B K κ R r : ℝ) : ℝ :=
  if r ≤ R then A * K * Real.cos (K * r) else -κ * B * Real.exp (-κ * r)

/-- **s-wave bound state of the square well.** `E` lies in `(−V₀, 0)` and satisfies the matching
condition `K cot(K R) = −κ`. -/
def IsSWaveBoundState (hbar μ V₀ R E : ℝ) : Prop :=
  -V₀ < E ∧ E < 0 ∧
    wellWaveNumber hbar μ V₀ E * Real.cot (wellWaveNumber hbar μ V₀ E * R) =
      -decayConstant hbar μ E

/-! ### Elementary facts -/

/-- For `K, κ > 0`: `K cot x = −κ` iff `K cos x + κ sin x = 0`. -/
theorem squareWell_cot_eq_iff {K κ x : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    K * Real.cot x = -κ ↔ K * Real.cos x + κ * Real.sin x = 0 := by
  constructor
  · intro h
    have hs : Real.sin x ≠ 0 := by
      intro hs
      rw [Real.cot_eq_cos_div_sin, hs, div_zero, mul_zero] at h
      linarith
    have hmul : K * (Real.cos x / Real.sin x) * Real.sin x = -κ * Real.sin x := by
      rw [← Real.cot_eq_cos_div_sin, h]
    rw [mul_assoc, div_mul_cancel₀ _ hs] at hmul
    linarith
  · intro h
    have hs : Real.sin x ≠ 0 := by
      intro hs
      rw [hs, mul_zero, add_zero] at h
      have hc : Real.cos x = 0 := (mul_eq_zero.mp h).resolve_left hK.ne'
      have h1 := Real.sin_sq_add_cos_sq x
      rw [hs, hc] at h1
      norm_num at h1
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_eq_iff hs]
    linarith

theorem wellWaveNumber_pos {hbar μ V₀ E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hE : -V₀ < E) :
    0 < wellWaveNumber hbar μ V₀ E := by
  have h : 0 < 2 * μ * (V₀ + E) := mul_pos (mul_pos two_pos hμ) (by linarith)
  exact div_pos (Real.sqrt_pos.mpr h) hħ

theorem decayConstant_pos {hbar μ E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hE : E < 0) :
    0 < decayConstant hbar μ E := by
  have h : 0 < -(2 * μ * E) := by
    have := mul_pos hμ (neg_pos.mpr hE)
    linarith
  exact div_pos (Real.sqrt_pos.mpr h) hħ

theorem wellWaveNumber_sq {hbar μ V₀ E : ℝ} (hμ : 0 ≤ μ) (hE : -V₀ ≤ E) :
    wellWaveNumber hbar μ V₀ E ^ 2 = 2 * μ * (V₀ + E) / hbar ^ 2 := by
  have h : 0 ≤ 2 * μ * (V₀ + E) := mul_nonneg (mul_nonneg zero_le_two hμ) (by linarith)
  rw [wellWaveNumber, div_pow, Real.sq_sqrt h]

theorem decayConstant_sq {hbar μ E : ℝ} (hμ : 0 ≤ μ) (hE : E ≤ 0) :
    decayConstant hbar μ E ^ 2 = -(2 * μ * E) / hbar ^ 2 := by
  have h : 0 ≤ -(2 * μ * E) := by
    have := mul_nonneg hμ (neg_nonneg.mpr hE)
    linarith
  rw [decayConstant, div_pow, Real.sq_sqrt h]

/-! ### Matching and the radial equation -/

/-- **Matching at the well edge.** For `K, κ > 0`, there is an ansatz with `A ≠ 0` whose value and
derivative agree at `r = R` iff `K cot(K R) = −κ`. -/
theorem swave_matching_iff {K κ R : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    (∃ A B : ℝ, A ≠ 0 ∧ A * Real.sin (K * R) = B * Real.exp (-κ * R) ∧
        A * K * Real.cos (K * R) = -κ * B * Real.exp (-κ * R)) ↔
      K * Real.cot (K * R) = -κ := by
  rw [squareWell_cot_eq_iff hK hκ]
  constructor
  · rintro ⟨A, B, hA, hValue, hSlope⟩
    have h : A * (K * Real.cos (K * R) + κ * Real.sin (K * R)) = 0 := by
      linear_combination hSlope + κ * hValue
    exact (mul_eq_zero.mp h).resolve_left hA
  · intro h
    have hexp : Real.exp (κ * R) * Real.exp (-κ * R) = 1 := by
      have h0 : κ * R + -κ * R = 0 := by ring
      rw [← Real.exp_add, h0, Real.exp_zero]
    refine ⟨1, Real.sin (K * R) * Real.exp (κ * R), one_ne_zero, ?_, ?_⟩
    · linear_combination (-Real.sin (K * R)) * hexp
    · linear_combination h + κ * Real.sin (K * R) * hexp

/-- **Bound states are matched ansätze.** For `hbar, μ > 0`, `IsSWaveBoundState` holds iff
`−V₀ < E < 0` and some ansatz with `A ≠ 0` and the wave numbers `K(E)`, `κ(E)` has matching value
and derivative at `r = R`. -/
theorem isSWaveBoundState_iff_ansatz {hbar μ V₀ R E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) :
    IsSWaveBoundState hbar μ V₀ R E ↔
      -V₀ < E ∧ E < 0 ∧
        ∃ A B : ℝ, A ≠ 0 ∧
          A * Real.sin (wellWaveNumber hbar μ V₀ E * R) =
            B * Real.exp (-decayConstant hbar μ E * R) ∧
          A * wellWaveNumber hbar μ V₀ E * Real.cos (wellWaveNumber hbar μ V₀ E * R) =
            -decayConstant hbar μ E * B * Real.exp (-decayConstant hbar μ E * R) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (swave_matching_iff (wellWaveNumber_pos hħ hμ h1)
      (decayConstant_pos hħ hμ h2)).2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (swave_matching_iff (wellWaveNumber_pos hħ hμ h1)
      (decayConstant_pos hħ hμ h2)).1 h3⟩

/-- **Regularity at the origin.** The ansatz vanishes at `r = 0` when `R ≥ 0`. -/
theorem swaveU_zero {A B K κ R : ℝ} (hR : 0 ≤ R) : swaveU A B K κ R 0 = 0 := by
  rw [swaveU, if_pos hR, mul_zero, Real.sin_zero, mul_zero]

theorem swave_inner_hasDerivAt (A K r : ℝ) :
    HasDerivAt (fun x => A * Real.sin (K * x)) (A * (Real.cos (K * r) * (K * 1))) r :=
  (((hasDerivAt_id' r : HasDerivAt (fun x : ℝ => x) 1 r).const_mul K).sin).const_mul A

theorem swave_outer_hasDerivAt (B κ r : ℝ) :
    HasDerivAt (fun x => B * Real.exp (-κ * x)) (B * (Real.exp (-κ * r) * (-κ * 1))) r :=
  (((hasDerivAt_id' r : HasDerivAt (fun x : ℝ => x) 1 r).const_mul (-κ)).exp).const_mul B

/-- The matched ansatz has derivative `A K cos(K R)` at the well edge. -/
theorem swaveU_hasDerivAt_edge {A B K κ R : ℝ}
    (hValue : A * Real.sin (K * R) = B * Real.exp (-κ * R))
    (hSlope : A * K * Real.cos (K * R) = -κ * B * Real.exp (-κ * R)) :
    HasDerivAt (swaveU A B K κ R) (swaveDU A B K κ R R) R := by
  have hDU : swaveDU A B K κ R R = A * K * Real.cos (K * R) := by
    rw [swaveDU, if_pos le_rfl]
  have hin : HasDerivAt (fun x => A * Real.sin (K * x)) (A * K * Real.cos (K * R)) R :=
    (swave_inner_hasDerivAt A K R).congr_deriv (by ring)
  have hout : HasDerivAt (fun x => B * Real.exp (-κ * x)) (A * K * Real.cos (K * R)) R :=
    (swave_outer_hasDerivAt B κ R).congr_deriv (by rw [hSlope]; ring)
  have hL : HasDerivWithinAt (swaveU A B K κ R) (A * K * Real.cos (K * R)) (Set.Iic R) R :=
    hin.hasDerivWithinAt.congr_of_mem
      (fun x hx => by rw [swaveU, if_pos (Set.mem_Iic.mp hx)]) Set.self_mem_Iic
  have hRt : HasDerivWithinAt (swaveU A B K κ R) (A * K * Real.cos (K * R)) (Set.Ici R) R := by
    refine hout.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) Set.self_mem_Ici
    rcases (Set.mem_Ici.mp hx).eq_or_lt with h | h
    · rw [← h, swaveU, if_pos le_rfl, hValue]
    · rw [swaveU, if_neg (not_le.mpr h)]
  have hU := hL.union hRt
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
  rw [hDU]
  exact hU

/-- **The matched ansatz is differentiable everywhere** with derivative `swaveDU`, including at the
well edge `r = R`. -/
theorem swaveU_hasDerivAt {A B K κ R : ℝ}
    (hValue : A * Real.sin (K * R) = B * Real.exp (-κ * R))
    (hSlope : A * K * Real.cos (K * R) = -κ * B * Real.exp (-κ * R)) (r : ℝ) :
    HasDerivAt (swaveU A B K κ R) (swaveDU A B K κ R r) r := by
  rcases lt_trichotomy r R with hr | hr | hr
  · have heq : swaveU A B K κ R =ᶠ[𝓝 r] fun x => A * Real.sin (K * x) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hr)
        (fun x hx => by rw [swaveU, if_pos (Set.mem_Iio.mp hx).le])
    refine ((swave_inner_hasDerivAt A K r).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [swaveDU, if_pos hr.le]
    ring
  · rw [hr]
    exact swaveU_hasDerivAt_edge hValue hSlope
  · have heq : swaveU A B K κ R =ᶠ[𝓝 r] fun x => B * Real.exp (-κ * x) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr)
        (fun x hx => by rw [swaveU, if_neg (not_le.mpr (Set.mem_Ioi.mp hx))])
    refine ((swave_outer_hasDerivAt B κ r).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [swaveDU, if_neg (not_le.mpr hr)]
    ring

/-- **Radial Schrödinger equation off the well edge.** If `K² = 2μ(V₀ + E)/ħ²` and
`κ² = −2μE/ħ²`, then for `r ≠ R` the derivative of `swaveDU` at `r` is
`(2μ/ħ²)(V(r) − E) u(r)`. -/
theorem swaveDU_hasDerivAt {A B K κ R hbar μ V₀ E r : ℝ} (hr : r ≠ R)
    (hKsq : K ^ 2 = 2 * μ * (V₀ + E) / hbar ^ 2) (hκsq : κ ^ 2 = -(2 * μ * E) / hbar ^ 2) :
    HasDerivAt (swaveDU A B K κ R)
      (2 * μ / hbar ^ 2 * (squareWellPotential V₀ R r - E) * swaveU A B K κ R r) r := by
  rcases hr.lt_or_gt with hr | hr
  · have heq : swaveDU A B K κ R =ᶠ[𝓝 r] fun x => A * K * Real.cos (K * x) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hr)
        (fun x hx => by rw [swaveDU, if_pos (Set.mem_Iio.mp hx).le])
    have hd : HasDerivAt (fun x => A * K * Real.cos (K * x))
        (A * K * (-Real.sin (K * r) * (K * 1))) r :=
      (((hasDerivAt_id' r : HasDerivAt (fun x : ℝ => x) 1 r).const_mul K).cos).const_mul (A * K)
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [squareWellPotential, if_pos hr.le, swaveU, if_pos hr.le]
    linear_combination (-(A * Real.sin (K * r))) * hKsq
  · have heq : swaveDU A B K κ R =ᶠ[𝓝 r] fun x => -κ * B * Real.exp (-κ * x) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr)
        (fun x hx => by rw [swaveDU, if_neg (not_le.mpr (Set.mem_Ioi.mp hx))])
    have hd : HasDerivAt (fun x => -κ * B * Real.exp (-κ * x))
        (-κ * B * (Real.exp (-κ * r) * (-κ * 1))) r :=
      (((hasDerivAt_id' r : HasDerivAt (fun x : ℝ => x) 1 r).const_mul (-κ)).exp).const_mul
        (-κ * B)
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [squareWellPotential, if_neg (not_le.mpr hr), swaveU, if_neg (not_le.mpr hr)]
    linear_combination (B * Real.exp (-κ * r)) * hκsq

/-- **Decay at infinity.** For `κ > 0` the ansatz tends to `0` as `r → ∞`. -/
theorem swaveU_tendsto_zero {A B K κ R : ℝ} (hκ : 0 < κ) :
    Tendsto (swaveU A B K κ R) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ => -κ * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ)
  have hlim : Tendsto (fun x : ℝ => B * Real.exp (-κ * x)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp hlin).const_mul B
    rw [mul_zero] at h
    exact h
  refine hlim.congr' ((Filter.eventually_gt_atTop R).mono fun x hx => ?_)
  show B * Real.exp (-κ * x) = swaveU A B K κ R x
  rw [swaveU, if_neg (not_le.mpr hx)]

/-! ### The dimensionless transcendental equation `ξ cos ξ + η sin ξ = 0` -/

/-- A root with `ξ, η > 0` has `ξ > π/2`. -/
theorem squareWell_root_gt {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) : π / 2 < ξ := by
  by_contra hle
  push_neg at hle
  have hpi := Real.pi_pos
  have hcos : 0 ≤ Real.cos ξ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
  have hsin : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ (by linarith)
  have : 0 < ξ * Real.cos ξ + η * Real.sin ξ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hξ.le hcos) (mul_pos hη hsin)
  linarith

/-- A root with `ξ, η > 0` and `ξ < 3π/2` has `ξ < π`. -/
theorem squareWell_root_lt_pi {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hlt : ξ < 3 * π / 2)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) : ξ < π := by
  by_contra hle
  push_neg at hle
  have hpi := Real.pi_pos
  have hcos : Real.cos ξ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hsin : Real.sin ξ ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := ξ - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have : ξ * Real.cos ξ + η * Real.sin ξ < 0 :=
    add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hξ hcos)
      (mul_nonpos_of_nonneg_of_nonpos hη.le hsin)
  linarith

/-- On `(π/2, π)` a root satisfies `η = ξ tan(ξ − π/2)`. -/
theorem squareWell_root_eq_tan {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hlt : ξ < 3 * π / 2)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) :
    π / 2 < ξ ∧ ξ < π ∧ η = ξ * Real.tan (ξ - π / 2) := by
  have h1 := squareWell_root_gt hξ hη hroot
  have h2 := squareWell_root_lt_pi hξ hη hlt hroot
  refine ⟨h1, h2, ?_⟩
  have hc : Real.cos ξ = -Real.sin (ξ - π / 2) := by
    rw [← Real.cos_add_pi_div_two, sub_add_cancel]
  have hs : Real.sin ξ = Real.cos (ξ - π / 2) := by
    rw [← Real.sin_add_pi_div_two, sub_add_cancel]
  have hcpos : 0 < Real.cos (ξ - π / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [hc, hs] at hroot
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc', eq_div_iff hcpos.ne']
  linear_combination hroot

theorem squareWell_root_not_lt {ξ₁ η₁ ξ₂ η₂ : ℝ} (hξ₁ : 0 < ξ₁) (hη₁ : 0 < η₁) (hξ₂ : 0 < ξ₂)
    (hη₂ : 0 < η₂) (hsum : ξ₁ ^ 2 + η₁ ^ 2 = ξ₂ ^ 2 + η₂ ^ 2) (hlt₁ : ξ₁ < 3 * π / 2)
    (hlt₂ : ξ₂ < 3 * π / 2) (h₁ : ξ₁ * Real.cos ξ₁ + η₁ * Real.sin ξ₁ = 0)
    (h₂ : ξ₂ * Real.cos ξ₂ + η₂ * Real.sin ξ₂ = 0) (hξ : ξ₁ < ξ₂) : False := by
  obtain ⟨a₁, b₁, e₁⟩ := squareWell_root_eq_tan hξ₁ hη₁ hlt₁ h₁
  obtain ⟨a₂, b₂, e₂⟩ := squareWell_root_eq_tan hξ₂ hη₂ hlt₂ h₂
  have htan : Real.tan (ξ₁ - π / 2) < Real.tan (ξ₂ - π / 2) :=
    Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have htan₁ : 0 < Real.tan (ξ₁ - π / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hη : η₁ < η₂ := by
    rw [e₁, e₂]
    exact mul_lt_mul'' hξ htan hξ₁.le htan₁.le
  nlinarith [mul_lt_mul'' hξ hξ hξ₁.le hξ₁.le, mul_lt_mul'' hη hη hη₁.le hη₁.le]

/-- **Uniqueness of the root** on a circle of radius at most `3π/2`. -/
theorem squareWell_root_unique {ξ₁ η₁ ξ₂ η₂ : ℝ} (hξ₁ : 0 < ξ₁) (hη₁ : 0 < η₁) (hξ₂ : 0 < ξ₂)
    (hη₂ : 0 < η₂) (hsum : ξ₁ ^ 2 + η₁ ^ 2 = ξ₂ ^ 2 + η₂ ^ 2)
    (hsmall : ξ₁ ^ 2 + η₁ ^ 2 ≤ (3 * π / 2) ^ 2)
    (h₁ : ξ₁ * Real.cos ξ₁ + η₁ * Real.sin ξ₁ = 0)
    (h₂ : ξ₂ * Real.cos ξ₂ + η₂ * Real.sin ξ₂ = 0) : ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  have hpi := Real.pi_pos
  have hlt₁ : ξ₁ < 3 * π / 2 := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul h h (by positivity) hξ₁.le, mul_pos hη₁ hη₁]
  have hlt₂ : ξ₂ < 3 * π / 2 := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul h h (by positivity) hξ₂.le, mul_pos hη₂ hη₂]
  rcases lt_trichotomy ξ₁ ξ₂ with h | h | h
  · exact (squareWell_root_not_lt hξ₁ hη₁ hξ₂ hη₂ hsum hlt₁ hlt₂ h₁ h₂ h).elim
  · refine ⟨h, ?_⟩
    have hsq : η₁ ^ 2 = η₂ ^ 2 := by
      rw [h] at hsum
      linarith
    exact (sq_eq_sq₀ hη₁.le hη₂.le).1 hsq
  · exact (squareWell_root_not_lt hξ₂ hη₂ hξ₁ hη₁ hsum.symm hlt₂ hlt₁ h₂ h₁ h).elim

/-- **Existence of a root** on a circle of radius greater than `π/2`. -/
theorem squareWell_root_exists {s : ℝ} (hs : (π / 2) ^ 2 < s) :
    ∃ ξ η : ℝ, 0 < ξ ∧ 0 < η ∧ ξ ^ 2 + η ^ 2 = s ∧ ξ * Real.cos ξ + η * Real.sin ξ = 0 := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ s := le_trans (sq_nonneg _) hs.le
  have hcont : Continuous fun ξ : ℝ => ξ * Real.cos ξ + Real.sqrt (s - ξ ^ 2) * Real.sin ξ :=
    (continuous_id.mul Real.continuous_cos).add
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul
        Real.continuous_sin)
  have hleft : 0 < π / 2 * Real.cos (π / 2) + Real.sqrt (s - (π / 2) ^ 2) * Real.sin (π / 2) := by
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add]
    exact Real.sqrt_pos.mpr (by linarith)
  obtain ⟨b, hb1, hb2, hfb⟩ : ∃ b : ℝ, π / 2 < b ∧ b ^ 2 ≤ s ∧
      b * Real.cos b + Real.sqrt (s - b ^ 2) * Real.sin b < 0 := by
    have hρ : π / 2 < Real.sqrt s := (Real.lt_sqrt (by positivity)).mpr hs
    rcases le_or_gt (Real.sqrt s) π with h | h
    · refine ⟨Real.sqrt s, hρ, (Real.sq_sqrt hs0).le, ?_⟩
      rw [Real.sq_sqrt hs0, sub_self, Real.sqrt_zero, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg (by linarith)
        (Real.cos_neg_of_pi_div_two_lt_of_lt hρ (by linarith))
    · refine ⟨π, by linarith, ((Real.lt_sqrt hpi.le).mp h).le, ?_⟩
      rw [Real.cos_pi, Real.sin_pi, mul_zero, add_zero]
      linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo
      ((fun ξ : ℝ => ξ * Real.cos ξ + Real.sqrt (s - ξ ^ 2) * Real.sin ξ) b)
      ((fun ξ : ℝ => ξ * Real.cos ξ + Real.sqrt (s - ξ ^ 2) * Real.sin ξ) (π / 2)) :=
    Set.mem_Ioo.mpr ⟨hfb, hleft⟩
  obtain ⟨ξ, hξI, hξ⟩ := intermediate_value_Ioo' hb1.le hcont.continuousOn hmem
  have hξ1 : π / 2 < ξ := hξI.1
  have hξ2 : ξ < b := hξI.2
  have hξpos : 0 < ξ := by linarith
  have hξs : ξ ^ 2 < s := by nlinarith [mul_lt_mul'' hξ2 hξ2 hξpos.le hξpos.le]
  refine ⟨ξ, Real.sqrt (s - ξ ^ 2), hξpos, Real.sqrt_pos.mpr (by linarith), ?_, hξ⟩
  rw [Real.sq_sqrt (by linarith)]
  ring

/-! ### From energies to roots and back -/

theorem squareWell_threshold_iff {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) :
    (π / 2) ^ 2 < 2 * μ * V₀ * R ^ 2 / hbar ^ 2 ↔ π ^ 2 * hbar ^ 2 / (8 * μ) < V₀ * R ^ 2 := by
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem squareWell_shallow_iff {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) :
    2 * μ * V₀ * R ^ 2 / hbar ^ 2 ≤ (3 * π / 2) ^ 2 ↔
      V₀ * R ^ 2 ≤ 9 * π ^ 2 * hbar ^ 2 / (8 * μ) := by
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- A bound state gives a root `ξ = K R`, `η = κ R` on the circle `ξ² + η² = 2μV₀R²/ħ²`. -/
theorem squareWell_bound_root {hbar μ V₀ R E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hR : 0 < R)
    (h : IsSWaveBoundState hbar μ V₀ R E) :
    0 < wellWaveNumber hbar μ V₀ E * R ∧ 0 < decayConstant hbar μ E * R ∧
      (wellWaveNumber hbar μ V₀ E * R) ^ 2 + (decayConstant hbar μ E * R) ^ 2 =
        2 * μ * V₀ * R ^ 2 / hbar ^ 2 ∧
      (wellWaveNumber hbar μ V₀ E * R) * Real.cos (wellWaveNumber hbar μ V₀ E * R) +
        (decayConstant hbar μ E * R) * Real.sin (wellWaveNumber hbar μ V₀ E * R) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hK := wellWaveNumber_pos hħ hμ h1
  have hκ := decayConstant_pos hħ hμ h2
  refine ⟨mul_pos hK hR, mul_pos hκ hR, ?_, ?_⟩
  · rw [mul_pow, mul_pow, wellWaveNumber_sq hμ.le h1.le, decayConstant_sq hμ.le h2.le]
    ring
  · have hc := (squareWell_cot_eq_iff hK hκ).1 h3
    linear_combination R * hc

/-- A root on the circle `ξ² + η² = 2μV₀R²/ħ²` gives the bound state `E = −(ħη/R)²/(2μ)`. -/
theorem squareWell_root_bound {hbar μ V₀ R ξ η : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hR : 0 < R)
    (hξ : 0 < ξ) (hη : 0 < η) (hsum : ξ ^ 2 + η ^ 2 = 2 * μ * V₀ * R ^ 2 / hbar ^ 2)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) :
    IsSWaveBoundState hbar μ V₀ R (-((hbar * η / R) ^ 2 / (2 * μ))) := by
  have key : (hbar * ξ / R) ^ 2 + (hbar * η / R) ^ 2 = 2 * μ * V₀ := by
    calc (hbar * ξ / R) ^ 2 + (hbar * η / R) ^ 2 = (hbar / R) ^ 2 * (ξ ^ 2 + η ^ 2) := by ring
      _ = 2 * μ * V₀ * (hbar ^ 2 / hbar ^ 2) * (R ^ 2 / R ^ 2) := by rw [hsum]; ring
      _ = 2 * μ * V₀ := by
        rw [div_self (pow_ne_zero 2 hħ.ne'), div_self (pow_ne_zero 2 hR.ne'), mul_one, mul_one]
  have h2μ : (2 * μ) ≠ 0 := by positivity
  have hcancel : 2 * μ * ((hbar * η / R) ^ 2 / (2 * μ)) = (hbar * η / R) ^ 2 :=
    mul_div_cancel₀ _ h2μ
  have hKarg : 2 * μ * (V₀ + -((hbar * η / R) ^ 2 / (2 * μ))) = (hbar * ξ / R) ^ 2 := by
    rw [mul_add, mul_neg, hcancel]
    linarith
  have hκarg : -(2 * μ * -((hbar * η / R) ^ 2 / (2 * μ))) = (hbar * η / R) ^ 2 := by
    rw [mul_neg, neg_neg, hcancel]
  have hK : wellWaveNumber hbar μ V₀ (-((hbar * η / R) ^ 2 / (2 * μ))) = ξ / R := by
    rw [wellWaveNumber, hKarg, Real.sqrt_sq (by positivity)]
    calc hbar * ξ / R / hbar = ξ / R * (hbar / hbar) := by ring
      _ = ξ / R := by rw [div_self hħ.ne', mul_one]
  have hκ : decayConstant hbar μ (-((hbar * η / R) ^ 2 / (2 * μ))) = η / R := by
    rw [decayConstant, hκarg, Real.sqrt_sq (by positivity)]
    calc hbar * η / R / hbar = η / R * (hbar / hbar) := by ring
      _ = η / R := by rw [div_self hħ.ne', mul_one]
  have hKR : ξ / R * R = ξ := div_mul_cancel₀ ξ hR.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hξ2 : 0 < (hbar * ξ / R) ^ 2 := by positivity
    have hlt : (hbar * η / R) ^ 2 / (2 * μ) < V₀ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · have : 0 < (hbar * η / R) ^ 2 / (2 * μ) := by positivity
    linarith
  · rw [hK, hκ, hKR, squareWell_cot_eq_iff (div_pos hξ hR) (div_pos hη hR)]
    have hdiv : ξ / R * Real.cos ξ + η / R * Real.sin ξ =
        (ξ * Real.cos ξ + η * Real.sin ξ) / R := by ring
    rw [hdiv, hroot, zero_div]

/-- The energy of a state is determined by its decay constant: `κ² ħ² = −2μE`. -/
theorem decayConstant_sq_mul {hbar μ E : ℝ} (hħ : 0 < hbar) (hμ : 0 ≤ μ) (hE : E ≤ 0) :
    decayConstant hbar μ E ^ 2 * hbar ^ 2 = -(2 * μ * E) := by
  rw [decayConstant_sq hμ hE, div_mul_cancel₀ _ (pow_ne_zero 2 hħ.ne')]

/-! ### Main theorems -/

/-- **Existence threshold.** An s-wave bound state exists iff `V₀ R² > π² ħ² / (8 μ)`. -/
theorem deuteron_bound_exists_iff {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hV : 0 < V₀)
    (hR : 0 < R) :
    (∃ E, IsSWaveBoundState hbar μ V₀ R E) ↔ π ^ 2 * hbar ^ 2 / (8 * μ) < V₀ * R ^ 2 := by
  rw [← squareWell_threshold_iff hħ hμ]
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨hξ, hη, hsum, hroot⟩ := squareWell_bound_root hħ hμ hR hE
    have hgt := squareWell_root_gt hξ hη hroot
    have hpi := Real.pi_pos
    rw [← hsum]
    nlinarith [mul_lt_mul'' hgt hgt (by positivity) (by positivity), mul_pos hη hη]
  · intro hs
    obtain ⟨ξ, η, hξ, hη, hsum, hroot⟩ := squareWell_root_exists hs
    exact ⟨_, squareWell_root_bound hħ hμ hR hξ hη hsum hroot⟩

/-- **At most one bound state below the second threshold.** If `V₀ R² ≤ 9 π² ħ² / (8 μ)`, any two
s-wave bound-state energies coincide. -/
theorem deuteron_bound_atMostOne {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hV : 0 < V₀)
    (hR : 0 < R) (hShallow : V₀ * R ^ 2 ≤ 9 * π ^ 2 * hbar ^ 2 / (8 * μ)) {E₁ E₂ : ℝ}
    (h₁ : IsSWaveBoundState hbar μ V₀ R E₁) (h₂ : IsSWaveBoundState hbar μ V₀ R E₂) :
    E₁ = E₂ := by
  obtain ⟨hξ₁, hη₁, hsum₁, hroot₁⟩ := squareWell_bound_root hħ hμ hR h₁
  obtain ⟨hξ₂, hη₂, hsum₂, hroot₂⟩ := squareWell_bound_root hħ hμ hR h₂
  have hsmall := (squareWell_shallow_iff hħ hμ).2 hShallow
  have hsmall₁ : (wellWaveNumber hbar μ V₀ E₁ * R) ^ 2 + (decayConstant hbar μ E₁ * R) ^ 2 ≤
      (3 * π / 2) ^ 2 := by
    rw [hsum₁]
    exact hsmall
  obtain ⟨-, hη⟩ := squareWell_root_unique hξ₁ hη₁ hξ₂ hη₂ (hsum₁.trans hsum₂.symm) hsmall₁
    hroot₁ hroot₂
  have hκ : decayConstant hbar μ E₁ = decayConstant hbar μ E₂ := mul_right_cancel₀ hR.ne' hη
  have e₁ := decayConstant_sq_mul hħ hμ.le h₁.2.1.le
  have e₂ := decayConstant_sq_mul hħ hμ.le h₂.2.1.le
  rw [hκ] at e₁
  have h2 : 2 * μ * E₁ = 2 * μ * E₂ := by linarith
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * μ ≠ 0) h2

/-- **Exactly one bound state** for `π² ħ² / (8 μ) < V₀ R² ≤ 9 π² ħ² / (8 μ)`. -/
theorem deuteron_bound_existsUnique {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ)
    (hV : 0 < V₀) (hR : 0 < R) (hDeep : π ^ 2 * hbar ^ 2 / (8 * μ) < V₀ * R ^ 2)
    (hShallow : V₀ * R ^ 2 ≤ 9 * π ^ 2 * hbar ^ 2 / (8 * μ)) :
    ∃! E, IsSWaveBoundState hbar μ V₀ R E := by
  obtain ⟨E, hE⟩ := (deuteron_bound_exists_iff hħ hμ hV hR).2 hDeep
  exact ⟨E, hE, fun E' hE' => deuteron_bound_atMostOne hħ hμ hV hR hShallow hE' hE⟩

end Coelestis.NuclearPhysics
