import Coelestis.Microstructure.AllenCahn

/-!
# Tests for MK-13 · Allen–Cahn equation

1. **The hypotheses can hold together** (the statements are not vacuous):
   * `ε = 1` satisfies `0 < ε`, so the standing-wave theorems apply.
   * The spatially uniform field `φ(t, x) = g(t) = 1/√(1 + e^{−2t})`, which relaxes from `0`
     (at `t → −∞`) to the phase `φ = 1`, is a genuine non-stationary solution of the Allen–Cahn
     equation (`g′ = g − g³`), periodic for every `L`; all hypotheses of
     `hasDerivAt_allenCahnEnergy` hold for it, with `φx = φxx = φxt = 0`. So the energy identity
     applies to a field whose energy really changes.
   * The constant field `φ ≡ 1` is `C²` and satisfies the hypotheses of the `C²` version.
2. **Known answers**: the wave vanishes at the centre, `φ(0) = 0`; the energy of the uniform phase
   `φ ≡ 1` is `0`; the energy of the unstable uniform state `φ ≡ 0` over a period `L` is `L/4`;
   for the relaxing uniform field, `dE/dt = −L g′(t)²`.
-/

namespace Coelestis.Microstructure.AllenCahnTest

open Real Function Coelestis.Microstructure

/-- Witness for (i): `ε = 1` is admissible; the wave solves the ODE. -/
example (x : ℝ) :
    1 ^ 2 * deriv (deriv (allenCahnWave 1)) x = allenCahnWave 1 x ^ 3 - allenCahnWave 1 x :=
  allenCahnWave_ode one_pos x

/-- Known answer: the wave is centred at `x = 0`. -/
example (ε : ℝ) : allenCahnWave ε 0 = 0 := by simp [allenCahnWave]

/-- Known answer: the energy of the uniform phase `φ ≡ 1` vanishes. -/
example (ε L t : ℝ) : allenCahnEnergy ε L (fun _ _ => 1) t = 0 := by
  simp [allenCahnEnergy]

/-- Known answer: the energy of the unstable uniform state `φ ≡ 0` is `L/4`. -/
example (ε L t : ℝ) : allenCahnEnergy ε L (fun _ _ => 0) t = L / 4 := by
  simp [allenCahnEnergy]; ring

/-- The relaxing uniform solution `g(t) = 1/√(1 + e^{−2t})`. -/
private noncomputable def g (t : ℝ) : ℝ := 1 / √(1 + exp (-2 * t))

/-- Its time derivative `g′ = g − g³`. -/
private noncomputable def g' (t : ℝ) : ℝ := g t - g t ^ 3

private lemma one_add_exp_pos (t : ℝ) : 0 < 1 + exp (-2 * t) := by positivity

private lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (g' t) t := by
  have hpos := one_add_exp_pos t
  have hs : HasDerivAt (fun s => 1 + exp (-2 * s)) (exp (-2 * t) * (-2)) t := by
    simpa using (((hasDerivAt_id t).const_mul (-2)).exp).const_add 1
  have hsq := hs.sqrt hpos.ne'
  have h := hsq.inv (sqrt_pos.2 hpos).ne'
  have heq : (fun y => √(1 + exp (-2 * y)))⁻¹ = g := funext fun s => by simp [g]
  rw [heq] at h
  refine h.congr_deriv ?_
  have hsqrt := sq_sqrt hpos.le
  have hne := (sqrt_pos.2 hpos).ne'
  simp only [g', g]
  field_simp
  rw [show -(2 * t) = -2 * t by ring, hsqrt]
  ring

private lemma continuous_g : Continuous g :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_g t).continuousAt

/-- Witness for (ii): the relaxing uniform field satisfies every hypothesis of the energy identity,
and the identity gives `dE/dt = −L g′(t)²`. -/
example (ε L t₀ : ℝ) :
    HasDerivAt (allenCahnEnergy ε L (fun t _ => g t)) (-(L * g' t₀ ^ 2)) t₀ := by
  have h := hasDerivAt_allenCahnEnergy (ε := ε) (L := L) (φ := fun t _ => g t)
    (φt := fun t _ => g' t) (φx := fun _ _ => 0) (φxx := fun _ _ => 0) (φxt := fun _ _ => 0)
    (fun _ _ => rfl) (fun _ _ => hasDerivAt_const _ _) (fun _ _ => hasDerivAt_const _ _)
    (fun t _ => hasDerivAt_g t) (fun _ _ => hasDerivAt_const _ _)
    (fun _ _ => hasDerivAt_const _ _)
    (continuous_g.comp continuous_fst)
    continuous_const continuous_const
    ((continuous_g.sub (continuous_g.pow 3)).comp continuous_fst) continuous_const
    (fun t _ => by simp [g']) t₀
  simpa using h

/-- Witness for the `C²` version: the uniform phase `φ ≡ 1`. -/
example (ε L t₀ : ℝ) :
    HasDerivAt (allenCahnEnergy ε L (fun _ _ => 1))
      (-∫ _ in (0 : ℝ)..L, deriv (fun _ : ℝ => (1 : ℝ)) t₀ ^ 2) t₀ :=
  hasDerivAt_allenCahnEnergy_of_contDiff (φ := fun _ _ => 1) contDiff_const (fun _ _ => rfl)
    (fun _ _ => by simp) t₀

/-- Known answer with a nonzero gradient: the periodic field `φ(x) = sin x` on one period
`L = 2π` has `∂ₓφ = cos x` and `(φ² − 1)² = cos⁴ x`, so
`E = (ε²/2) ∫ cos² + (1/4) ∫ cos⁴ = ε²π/2 + 3π/16`. A factor error in the gradient term
(for example `ε²` in place of `ε²/2`) would change the first summand. -/
example (ε : ℝ) : allenCahnEnergy ε (2 * π) (fun _ x => Real.sin x) 0 =
    ε ^ 2 * π / 2 + 3 * π / 16 := by
  have hcos2 : ∫ x in (0 : ℝ)..2 * π, cos x ^ 2 = π := by
    rw [integral_cos_sq]
    simp
  have hcos4 : ∫ x in (0 : ℝ)..2 * π, cos x ^ 4 = 3 * π / 4 := by
    have h := integral_cos_pow (a := 0) (b := 2 * π) (n := 2)
    norm_num at h
    rw [h]
    ring
  have hint : (fun x => ε ^ 2 * deriv ((fun _ x => Real.sin x) (0 : ℝ)) x ^ 2 / 2 +
      (((fun _ x => Real.sin x) (0 : ℝ) x) ^ 2 - 1) ^ 2 / 4) =
      fun x => ε ^ 2 / 2 * cos x ^ 2 + 1 / 4 * cos x ^ 4 := by
    funext x
    simp only [Real.deriv_sin]
    rw [Real.sin_sq]
    ring
  unfold allenCahnEnergy
  rw [hint, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => ε ^ 2 / 2 * cos x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => 1 / 4 * cos x ^ 4).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos2, hcos4]
  ring

end Coelestis.Microstructure.AllenCahnTest
