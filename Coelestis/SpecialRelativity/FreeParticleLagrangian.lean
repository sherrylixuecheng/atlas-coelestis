import Coelestis.SpecialRelativity.EnergyMomentum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Free relativistic particle Lagrangian `L = -mc²√(1 - |v⃗|²/c²)` (proof)

**Theory.** A free particle of rest mass `m` in special relativity has the Lagrangian
`L(v⃗) = -m c² √(1 - |v⃗|²/c²)` as a function of its velocity `v⃗ ∈ ℝ³`, `|v⃗| < c`. Its gradient
(canonical momentum) `∂L/∂v⃗` is the relativistic momentum `p⃗ = γ m v⃗`; its energy function
`v⃗ · ∂L/∂v⃗ - L` is the relativistic energy `E = γ m c²`; for small speeds
`L = -mc² + ½ m |v⃗|² + O(|v⃗|⁴)`, so the Newtonian kinetic Lagrangian is recovered up to the
constant `-mc²`; and the Euler–Lagrange equation of free motion, `d/dt (∂L/∂v⃗) = 0`, forces a
constant momentum and hence a constant velocity.

**Setting and assumptions.** Velocities are vectors in `EuclideanSpace ℝ (Fin 3)`, the type of
SR-06's `lorentzFactor`, `energy` and `momentum` (reused here, not redefined). The speed of light
satisfies `hc : 0 < c`; the velocity is subluminal, `hv : ‖v‖ < c` (for the remainder bound
`‖v‖ ≤ c`); a nonnegative rest mass `hMass : 0 ≤ m` is assumed only for the signed remainder bound,
and `hMass : m ≠ 0` only for the velocity conclusion of the free-motion statement. The Lagrangian is
a plain function of velocity; the vendored lean-mechanics `Lagrangian` structure is not used, since
it demands differentiability at every velocity, which fails at `|v⃗| = c`.

**Results.**
1. `hasFDerivAt_freeLagrangian`, `hasGradientAt_freeLagrangian`: `DL(v⃗) = ⟨γ m v⃗, ·⟩`, i.e.
   `∇L(v⃗) = momentum m c v⃗`.
2. `freeLagrangian_energyFunction`: `DL(v⃗) v⃗ - L(v⃗) = energy m c v⃗ = γ m c²`.
3. `freeLagrangian_nonrelativistic_bounds`: for `0 ≤ m` and `‖v‖ ≤ c`,
   `0 ≤ L(v⃗) - (-mc² + ½ m |v⃗|²) ≤ m |v⃗|⁴ / (2c²)`; and
   `freeLagrangian_sub_nonrelativistic_isLittleO`: the remainder is `o(|v⃗|²)` as `v⃗ → 0`.
4. `momentum_injective_of_subluminal` and `freeLagrangian_eulerLagrange_free`: if a velocity curve
   `t ↦ u(t)` stays subluminal and `d/dt ∇L(u(t)) = 0` for all `t`, then the momentum `γ m u` is
   constant and, for `m ≠ 0`, so is `u`.

**Proof sketch.** With `s = 1 - |v⃗|²/c² > 0`, the chain rule for `√` and `D|v⃗|² = 2⟨v⃗, ·⟩` give
`DL = -mc² · (1/(2√s)) · (-(2/c²)⟨v⃗, ·⟩) = (m/√s)⟨v⃗, ·⟩ = γ m ⟨v⃗, ·⟩`. Then
`γ m |v⃗|² + mc²√s = (m/√s)(|v⃗|² + c² s) = γ m c²`. For the limit, put `x = |v⃗|²/c² ∈ [0, 1]`; the
remainder is `mc² (1 - x/2 - √(1 - x))`, and `0 ≤ 1 - x/2 - √(1 - x) ≤ x²/2` because
`(1 - x/2 - √(1-x))(1 - x/2 + √(1-x)) = x²/4` with `1 - x/2 + √(1-x) ≥ 1/2`. For free motion, the
gradient is the momentum, a derivative that vanishes everywhere makes it constant, and
`γ m v⃗` is injective on the open ball: equal momenta give `γ_v |v⃗| = γ_w |w⃗|`, squaring and using
`γ² (1 - |v⃗|²/c²) = 1` gives `|v⃗|² (1 - |w⃗|²/c²) = |w⃗|² (1 - |v⃗|²/c²)`, so `|v⃗| = |w⃗|`, equal
Lorentz factors, and `v⃗ = w⃗`.

**Not covered.** A Lagrangian in positions and time with an action principle (the Euler–Lagrange
equation is a hypothesis on the velocity curve, not derived from stationarity of an action);
the proper-time form `-mc² ∫ dτ` and reparametrisation invariance; interacting particles
(electromagnetic potentials); the Hamiltonian `√(p²c² + m²c⁴)` and the Legendre transform as a map;
the massless case; `|v⃗| ≥ c`; higher-order terms of the expansion beyond the `O(|v⃗|⁴)` bound.
Sources to be checked: standard textbook treatments of the free relativistic particle Lagrangian.

Catalogue id: SR-25 (extension of SR-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Asymptotics Filter Topology

/-- The free relativistic particle Lagrangian `L(v⃗) = -m c² √(1 - |v⃗|²/c²)` of a particle of rest
mass `m` moving with velocity `v⃗`. -/
noncomputable def freeLagrangian (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(m * c ^ 2) * √(1 - ‖v‖ ^ 2 / c ^ 2)

/-- SR-06's Lorentz factor as `(√(1 - |v⃗|²/c²))⁻¹`. -/
private lemma lorentzFactor_eq_inv_sqrt (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorentzFactor c v = (√(1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ := by
  rw [lorentzFactor, LorentzGroup.γ, div_pow, one_div]

private lemma one_sub_normSq_div_pos {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
  have hlt : ‖v‖ ^ 2 < c ^ 2 := by nlinarith [norm_nonneg v]
  rw [sub_pos, div_lt_one (by positivity)]
  exact hlt

/-- **Canonical momentum.** For `0 < c` and `|v⃗| < c`, the Fréchet derivative of the free
relativistic Lagrangian at `v⃗` is `w⃗ ↦ ⟨γ m v⃗, w⃗⟩`: `∂L/∂v⃗ = p⃗ = γ m v⃗`. -/
theorem hasFDerivAt_freeLagrangian {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) :
    HasFDerivAt (freeLagrangian m c) (innerSL ℝ (momentum m c v)) v := by
  have hs := one_sub_normSq_div_pos hc hv
  have hc2 : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hc.ne')
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2 / c ^ 2)
      ((c ^ 2)⁻¹ • (2 • innerSL ℝ v)) v := by
    simpa only [div_eq_mul_inv] using
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt.mul_const (c ^ 2)⁻¹
  have hL := ((hsq.const_sub 1).sqrt hs.ne').const_mul (-(m * c ^ 2))
  show HasFDerivAt (fun y => -(m * c ^ 2) * √(1 - ‖y‖ ^ 2 / c ^ 2)) _ v
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, momentum, real_inner_smul_left,
    lorentzFactor_eq_inv_sqrt]
  linear_combination (m * inner ℝ v w * (√(1 - ‖v‖ ^ 2 / c ^ 2))⁻¹) * hc2

/-- **Canonical momentum as a gradient.** `∇L(v⃗) = γ m v⃗` for `|v⃗| < c`. -/
theorem hasGradientAt_freeLagrangian {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) :
    HasGradientAt (freeLagrangian m c) (momentum m c v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_freeLagrangian hc hv).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- **Energy function.** For `0 < c` and `|v⃗| < c`, `v⃗ · ∂L/∂v⃗ - L = γ m c²`, SR-06's `energy`. -/
theorem freeLagrangian_energyFunction {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) :
    fderiv ℝ (freeLagrangian m c) v v - freeLagrangian m c v = energy m c v := by
  have hs := one_sub_normSq_div_pos hc hv
  have hc2 : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hc.ne')
  have hr0 : √(1 - ‖v‖ ^ 2 / c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hrr : √(1 - ‖v‖ ^ 2 / c ^ 2) * (√(1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hr0
  have hr2 : √(1 - ‖v‖ ^ 2 / c ^ 2) ^ 2 = 1 - ‖v‖ ^ 2 / c ^ 2 := Real.sq_sqrt hs.le
  rw [(hasFDerivAt_freeLagrangian hc hv).fderiv, innerSL_apply_apply, momentum,
    real_inner_smul_left, real_inner_self_eq_norm_sq, freeLagrangian, energy,
    lorentzFactor_eq_inv_sqrt]
  linear_combination (m * c ^ 2 * (√(1 - ‖v‖ ^ 2 / c ^ 2))⁻¹) * hr2
    - (m * c ^ 2 * √(1 - ‖v‖ ^ 2 / c ^ 2)) * hrr
    - (m * (√(1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ * ‖v‖ ^ 2) * hc2

/-- `0 ≤ 1 - x/2 - √(1 - x) ≤ x²/2` for `0 ≤ x ≤ 1`. -/
private lemma sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - x / 2 - √(1 - x) ∧ 1 - x / 2 - √(1 - x) ≤ x ^ 2 / 2 := by
  have hr0 : 0 ≤ √(1 - x) := Real.sqrt_nonneg _
  have hr2 : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hpos : 0 < 1 - x / 2 + √(1 - x) := by linarith
  have hd0 : 0 ≤ 1 - x / 2 - √(1 - x) := by nlinarith [sq_nonneg x]
  refine ⟨hd0, ?_⟩
  nlinarith [mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x / 2 + √(1 - x))]

/-- The remainder `L - (-mc² + ½ m |v⃗|²)` as `mc² (1 - x/2 - √(1 - x))`, `x = |v⃗|²/c²`. -/
private lemma remainder_eq (m : ℝ) {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2)
      = m * c ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2 / 2 - √(1 - ‖v‖ ^ 2 / c ^ 2)) := by
  have hc2 : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hc)
  rw [freeLagrangian]
  linear_combination (m * ‖v‖ ^ 2 / 2) * hc2

private lemma quartic_eq (m : ℝ) {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    m * c ^ 2 * ((‖v‖ ^ 2 / c ^ 2) ^ 2 / 2) = m * ‖v‖ ^ 4 / (2 * c ^ 2) := by
  have hc2 : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hc)
  linear_combination (m * ‖v‖ ^ 4 * (c ^ 2)⁻¹ / 2) * hc2

private lemma ratio_bounds {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ ≤ c) :
    0 ≤ ‖v‖ ^ 2 / c ^ 2 ∧ ‖v‖ ^ 2 / c ^ 2 ≤ 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  nlinarith [norm_nonneg v]

/-- **Nonrelativistic limit, explicit remainder.** For `0 ≤ m`, `0 < c` and `|v⃗| ≤ c`,
`0 ≤ L(v⃗) - (-mc² + ½ m |v⃗|²) ≤ m |v⃗|⁴ / (2c²)`. -/
theorem freeLagrangian_nonrelativistic_bounds {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hMass : 0 ≤ m) (hc : 0 < c) (hv : ‖v‖ ≤ c) :
    0 ≤ freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2) ∧
      freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2) ≤ m * ‖v‖ ^ 4 / (2 * c ^ 2) := by
  obtain ⟨hx0, hx1⟩ := ratio_bounds hc hv
  obtain ⟨hd0, hd1⟩ := sqrt_one_sub_bounds hx0 hx1
  have hmc : 0 ≤ m * c ^ 2 := mul_nonneg hMass (sq_nonneg c)
  rw [remainder_eq m hc.ne' v, ← quartic_eq m hc.ne' v]
  exact ⟨mul_nonneg hmc hd0, mul_le_mul_of_nonneg_left hd1 hmc⟩

/-- **Nonrelativistic limit.** For `0 < c`,
`L(v⃗) = -mc² + ½ m |v⃗|² + o(|v⃗|²)` as `v⃗ → 0`. -/
theorem freeLagrangian_sub_nonrelativistic_isLittleO (m : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun v : EuclideanSpace ℝ (Fin 3) =>
        freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2)) =o[𝓝 0]
      fun v => ‖v‖ ^ 2 := by
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_norm_pow (by norm_num : (2 : ℕ) < 4))
  refine IsBigO.of_bound (|m| / (2 * c ^ 2)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hc] with v hv
  show ‖freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2)‖
    ≤ |m| / (2 * c ^ 2) * ‖‖v‖ ^ 4‖
  have hv' : ‖v‖ ≤ c := (mem_ball_zero_iff.mp hv).le
  obtain ⟨hx0, hx1⟩ := ratio_bounds hc hv'
  obtain ⟨hd0, hd1⟩ := sqrt_one_sub_bounds hx0 hx1
  rw [remainder_eq m hc.ne' v, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v‖ ^ 4), abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg c), abs_of_nonneg hd0]
  calc |m| * c ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2 / 2 - √(1 - ‖v‖ ^ 2 / c ^ 2))
      ≤ |m| * c ^ 2 * ((‖v‖ ^ 2 / c ^ 2) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
    _ = |m| * ‖v‖ ^ 4 / (2 * c ^ 2) := quartic_eq |m| hc.ne' v
    _ = |m| / (2 * c ^ 2) * ‖v‖ ^ 4 := by ring

/-- **Momentum determines velocity.** For `0 < c` and `m ≠ 0`, the map `v⃗ ↦ γ m v⃗` is injective
on subluminal velocities. -/
theorem momentum_injective_of_subluminal {m c : ℝ} {v w : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hMass : m ≠ 0) (hv : ‖v‖ < c) (hw : ‖w‖ < c)
    (hEq : momentum m c v = momentum m c w) : v = w := by
  have hγv := lorentzFactor_pos hc hv
  have hγw := lorentzFactor_pos hc hw
  have e1 := lorentzFactor_sq_mul hc hv
  have e2 := lorentzFactor_sq_mul hc hw
  have hnorm := congrArg norm hEq
  simp only [momentum, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hγv,
    abs_of_pos hγw] at hnorm
  have hm' : |m| ≠ 0 := abs_ne_zero.mpr hMass
  have h1 : lorentzFactor c v * ‖v‖ = lorentzFactor c w * ‖w‖ :=
    mul_left_cancel₀ hm' (by linear_combination hnorm)
  have e3 : (lorentzFactor c v * ‖v‖) ^ 2 = (lorentzFactor c w * ‖w‖) ^ 2 := by rw [h1]
  have h2 : ‖v‖ ^ 2 * (1 - ‖w‖ ^ 2 / c ^ 2) = ‖w‖ ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2) := by
    linear_combination ((1 - ‖v‖ ^ 2 / c ^ 2) * (1 - ‖w‖ ^ 2 / c ^ 2)) * e3
      - (‖v‖ ^ 2 * (1 - ‖w‖ ^ 2 / c ^ 2)) * e1 + (‖w‖ ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2)) * e2
  have h3 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by linear_combination h2
  have hn : ‖v‖ = ‖w‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  have hγ : lorentzFactor c v = lorentzFactor c w := by rw [lorentzFactor, lorentzFactor, hn]
  rw [momentum, momentum, hγ] at hEq
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (mul_ne_zero hγw.ne' hMass) hEq

/-- **Free motion.** Let `t ↦ u(t)` be a velocity curve with `|u(t)| < c` for all `t`, satisfying
the free Euler–Lagrange equation `d/dt (∂L/∂v⃗)(u(t)) = 0` for all `t`. Then the momentum
`γ m u(t)` is constant and, for `m ≠ 0`, so is the velocity `u(t)`. -/
theorem freeLagrangian_eulerLagrange_free {m c : ℝ} (hc : 0 < c) (hMass : m ≠ 0)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) (hSub : ∀ t, ‖u t‖ < c)
    (hEL : ∀ t, HasDerivAt (fun s => gradient (freeLagrangian m c) (u s)) 0 t) (t₀ t₁ : ℝ) :
    momentum m c (u t₀) = momentum m c (u t₁) ∧ u t₀ = u t₁ := by
  have hfun : (fun s => gradient (freeLagrangian m c) (u s)) = fun s => momentum m c (u s) :=
    funext fun s => (hasGradientAt_freeLagrangian hc (hSub s)).gradient
  rw [hfun] at hEL
  have hconst : momentum m c (u t₀) = momentum m c (u t₁) :=
    is_const_of_deriv_eq_zero (fun t => (hEL t).differentiableAt) (fun t => (hEL t).deriv) t₀ t₁
  exact ⟨hconst, momentum_injective_of_subluminal hc hMass (hSub t₀) (hSub t₁) hconst⟩

end Coelestis.SpecialRelativity
