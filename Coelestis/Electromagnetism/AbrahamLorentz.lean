import Coelestis.Electromagnetism.Larmor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EL-27 · Abraham–Lorentz radiation reaction force

**Theory.** A point charge `q` moving slowly (`|ẋ| ≪ c`) along `x(t)` radiates the Larmor power
`P(t) = q² |ẍ|² / (6π ε₀ c³)` (EL-13). Energy conservation suggests a recoil force on the charge whose
work balances this loss. The Abraham–Lorentz force `F = K x⃛`, `K = q² / (6π ε₀ c³)` (`K = m τ`),
does this on average: from the identity `⟪x⃛, ẋ⟫ = d/dt ⟪ẍ, ẋ⟫ − |ẍ|²`,

  `F · ẋ = d/dt (K ⟪ẍ, ẋ⟫) − P_Larmor(ẍ)`,
  `∫_{t₀}^{t₁} F · ẋ dt = −∫_{t₀}^{t₁} P_Larmor dt + K ⟪ẍ, ẋ⟫ |_{t₀}^{t₁}`.

The boundary (Schott) term vanishes when the velocity has a positive period `T`, so the work of `F`
over a period is exactly minus the radiated energy, and the time-averaged power of `F` is minus the
time-averaged Larmor power. For bounded motion with `|⟪ẍ, ẋ⟫| ≤ M` the two averages over `[t₀, t₀+T]`
differ by at most `2KM/T`. The free equation `m ẍ = K x⃛` (no external force) forces
`ẍ(t) = e^{t/τ} ẍ(0)`, `τ = K/m`, and these runaway solutions exist for every `ẍ(0)`.

**Setting and assumptions.** SI units; trajectories `x : ℝ → EuclideanSpace ℝ (Fin 3)` of class `C³`
(`ContDiff ℝ 3 x`), with `ẋ = deriv x`, `ẍ = deriv (deriv x)`, `x⃛ = deriv (deriv (deriv x))`;
`ε₀, c > 0`, `q` real, and `P_Larmor` is the EL-13 `larmorPower q ε₀ c r` of the actual
acceleration through a sphere of any radius `r > 0` (EL-13 takes the nonrelativistic radiation field
as input, so `|ẋ| ≪ c` and `t` is the retarded time are inherited from there). Periodicity is the
hypothesis `Function.Periodic (deriv x) T` (periodic velocity; this includes periodic orbits and
also a periodic motion superposed on uniform drift). Boundedness is the hypothesis
`|⟪ẍ, ẋ⟫| ≤ M` for all times, with `T > 0`. The runaway statements take mass `m ≠ 0` and `K ≠ 0`.

The qualitative low-speed condition `|ẋ| ≪ c` is a physical validity condition of the EL-13 model;
it is not represented by a numeric predicate in Lean. The power and work identities are algebraic
consequences of that Larmor model. The runaway theorem treats the resulting free ODE formally: for
`τ > 0` its velocity grows exponentially and eventually leaves the low-speed regime, so its late-time
behavior is not a prediction within the nonrelativistic approximation.

**What this is and is not.** This is the energy-balance characterization of the Abraham–Lorentz
force: `F = K x⃛` is shown to be a force whose work over a period, or on average over long times,
equals minus the Larmor radiated energy. It is not a derivation of the force from the self-field of
an extended charge (Abraham, Lorentz), nor a proof that `K x⃛` is the only such force. Runaway
solutions are exhibited, but neither they nor preacceleration (the Landau–Lifshitz reduction or the
integro-differential form with advanced boundary condition) are resolved. Not covered: the
Abraham–Lorentz–Dirac relativistic form, the electromagnetic mass renormalization, the
`4/3` problem, the quantum (QED) treatment, and radiation damping of a bound oscillator
(line width).

**Proof sketch.** Product rule for the inner product (`HasDerivAt.inner`) gives the identity;
EL-13 `larmor_power` turns the Larmor power into `K |ẍ|²`; the fundamental theorem of calculus
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`) gives the integrated balance; periodicity of
`ẋ` passes to `ẍ` by `deriv_comp_add_const`. For the runaway, `e^{−t/τ} ẍ(t)` has zero derivative
(`is_const_of_deriv_eq_zero`).

Catalogue id EL-27 (propositions EL-27.1 – EL-27.8).
-/

namespace Coelestis.Electromagnetism

open Real MeasureTheory
open scoped InnerProductSpace

/-- The radiation-reaction coefficient `K = q² / (6π ε₀ c³)` (`K = m τ` with `τ` the
characteristic time). -/
noncomputable def radiationReactionCoeff (q ε₀ c : ℝ) : ℝ :=
  q ^ 2 / (6 * π * ε₀ * c ^ 3)

/-- The Abraham–Lorentz radiation-reaction force `F(t) = (q² / (6π ε₀ c³)) d³x/dt³` on a charge
moving along `x : ℝ → ℝ³`. -/
noncomputable def radiationReactionForce (q ε₀ c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  radiationReactionCoeff q ε₀ c • deriv (deriv (deriv x)) t

/-- The Schott term `K ⟪ẍ, ẋ⟫`, whose time derivative separates the work of the radiation-reaction
force from minus the Larmor power. (The Schott energy of the literature is `−K ⟪ẍ, ẋ⟫`.) -/
noncomputable def schottTerm (q ε₀ c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  radiationReactionCoeff q ε₀ c * ⟪deriv (deriv x) t, deriv x t⟫_ℝ

/-- Regularity of a `C³` trajectory: `x`, `ẋ`, `ẍ` are differentiable and `x⃛` is continuous. -/
private lemma regularity {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x) :
    Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧ Differentiable ℝ (deriv (deriv x)) ∧
      Continuous (deriv (deriv (deriv x))) := by
  have h3 : ContDiff ℝ (2 + 1) x := hx
  rw [contDiff_succ_iff_deriv] at h3
  obtain ⟨hd0, -, h2⟩ := h3
  have h2' : ContDiff ℝ (1 + 1) (deriv x) := h2
  rw [contDiff_succ_iff_deriv] at h2'
  obtain ⟨hd1, -, h1⟩ := h2'
  have h1' : ContDiff ℝ (0 + 1) (deriv (deriv x)) := h1
  rw [contDiff_succ_iff_deriv] at h1'
  obtain ⟨hd2, -, h0⟩ := h1'
  exact ⟨hd0, hd1, hd2, h0.continuous⟩

/-- EL-27.1 · For a `C³` trajectory, `d/dt ⟪ẍ, ẋ⟫ = ⟪x⃛, ẋ⟫ + |ẍ|²`, i.e.
`⟪x⃛, ẋ⟫ = d/dt ⟪ẍ, ẋ⟫ − |ẍ|²`. -/
theorem hasDerivAt_inner_accel_velocity {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x)
    (t : ℝ) :
    HasDerivAt (fun s => ⟪deriv (deriv x) s, deriv x s⟫_ℝ)
      (⟪deriv (deriv (deriv x)) t, deriv x t⟫_ℝ + ‖deriv (deriv x) t‖ ^ 2) t := by
  obtain ⟨-, hd1, hd2, -⟩ := regularity hx
  have h := (hd2 t).hasDerivAt.inner ℝ (hd1 t).hasDerivAt
  convert h using 1
  rw [real_inner_self_eq_norm_sq, add_comm]

/-- The Larmor power of `EL-13` in closed form, for every acceleration. -/
private lemma larmorPower_eq_coeff {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin 3)) :
    larmorPower q ε₀ c r a = radiationReactionCoeff q ε₀ c * ‖a‖ ^ 2 := by
  rw [larmor_power hε₀ hc hr, radiationReactionCoeff]; ring

private lemma hasDerivAt_schottTerm {q ε₀ c : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ContDiff ℝ 3 x) (t : ℝ) :
    HasDerivAt (schottTerm q ε₀ c x)
      (radiationReactionCoeff q ε₀ c *
        (⟪deriv (deriv (deriv x)) t, deriv x t⟫_ℝ + ‖deriv (deriv x) t‖ ^ 2)) t :=
  (hasDerivAt_inner_accel_velocity hx t).const_mul _

/-- EL-27.2 · Power of the Abraham–Lorentz force: `F · ẋ = d/dt (K ⟪ẍ, ẋ⟫) − P_Larmor(ẍ)`, with
`P_Larmor` the EL-13 radiated power through a sphere of any radius `r > 0`. -/
theorem radiationReaction_power {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x) (t : ℝ) :
    ⟪radiationReactionForce q ε₀ c x t, deriv x t⟫_ℝ =
      deriv (schottTerm q ε₀ c x) t - larmorPower q ε₀ c r (deriv (deriv x) t) := by
  rw [(hasDerivAt_schottTerm hx t).deriv, larmorPower_eq_coeff hε₀ hc hr, radiationReactionForce,
    real_inner_smul_left]
  ring

/-- EL-27.3 · Work of the Abraham–Lorentz force over `[t₀, t₁]`: minus the energy radiated
(Larmor) plus the boundary term `K ⟪ẍ, ẋ⟫ |_{t₀}^{t₁}`. -/
theorem integral_radiationReaction_work {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x) (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, ⟪radiationReactionForce q ε₀ c x t, deriv x t⟫_ℝ =
      -(∫ t in t₀..t₁, larmorPower q ε₀ c r (deriv (deriv x) t)) +
        (schottTerm q ε₀ c x t₁ - schottTerm q ε₀ c x t₀) := by
  obtain ⟨-, hd1, hd2, hc3⟩ := regularity hx
  have hc1 := hd1.continuous
  have hc2 := hd2.continuous
  have hcont : Continuous fun t =>
      radiationReactionCoeff q ε₀ c *
        (⟪deriv (deriv (deriv x)) t, deriv x t⟫_ℝ + ‖deriv (deriv x) t‖ ^ 2) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_schottTerm (q := q) (ε₀ := ε₀) (c := c) hx t)
    (hcont.intervalIntegrable t₀ t₁)
  have hP : Continuous fun t => larmorPower q ε₀ c r (deriv (deriv x) t) := by
    simp_rw [larmorPower_eq_coeff hε₀ hc hr]; fun_prop
  have hF : Continuous fun t => ⟪radiationReactionForce q ε₀ c x t, deriv x t⟫_ℝ := by
    unfold radiationReactionForce; fun_prop
  rw [← hFTC, eq_neg_add_iff_add_eq, ← intervalIntegral.integral_add (hP.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]
  congr 1
  funext t
  rw [larmorPower_eq_coeff hε₀ hc hr, radiationReactionForce, real_inner_smul_left]
  ring

/-- If the velocity is `T`-periodic, so is the acceleration. -/
private lemma periodic_deriv {f : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := by
  intro t
  rw [← deriv_comp_add_const]
  congr 1
  funext s
  exact hper s

/-- EL-27.4 · For motion with positive `T`-periodic velocity, the work of the Abraham–Lorentz force
over one period equals minus the energy radiated (Larmor) in that period. -/
theorem integral_radiationReaction_work_periodic {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x) {T : ℝ}
    (_hT : 0 < T) (hper : Function.Periodic (deriv x) T) (t₀ : ℝ) :
    ∫ t in t₀..t₀ + T, ⟪radiationReactionForce q ε₀ c x t, deriv x t⟫_ℝ =
      -∫ t in t₀..t₀ + T, larmorPower q ε₀ c r (deriv (deriv x) t) := by
  rw [integral_radiationReaction_work hε₀ hc hr hx, schottTerm, schottTerm, hper t₀,
    periodic_deriv hper t₀]
  ring

/-- EL-27.5 · Energy-balance characterization: for motion with positive `T`-periodic velocity,
the time-averaged power of the Abraham–Lorentz force equals minus the time-averaged Larmor power. -/
theorem average_radiationReaction_power_periodic {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x) {T : ℝ}
    (_hT : 0 < T) (hper : Function.Periodic (deriv x) T) (t₀ : ℝ) :
    T⁻¹ * ∫ t in t₀..t₀ + T, ⟪radiationReactionForce q ε₀ c x t, deriv x t⟫_ℝ =
      -(T⁻¹ * ∫ t in t₀..t₀ + T, larmorPower q ε₀ c r (deriv (deriv x) t)) := by
  rw [integral_radiationReaction_work_periodic hε₀ hc hr hx _hT hper, mul_neg]

/-- EL-27.6 · Bounded motion: if `|⟪ẍ, ẋ⟫| ≤ M` for all times, the time average over `[t₀, t₀ + T]`
of the Abraham–Lorentz power differs from minus the average Larmor power by at most `2 K M / T`,
which tends to zero as `T → ∞`. -/
theorem average_radiationReaction_power_bounded {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x) {M : ℝ}
    (hbound : ∀ t, |⟪deriv (deriv x) t, deriv x t⟫_ℝ| ≤ M) {T : ℝ} (hT : 0 < T) (t₀ : ℝ) :
    |T⁻¹ * (∫ t in t₀..t₀ + T, ⟪radiationReactionForce q ε₀ c x t, deriv x t⟫_ℝ) +
        T⁻¹ * ∫ t in t₀..t₀ + T, larmorPower q ε₀ c r (deriv (deriv x) t)| ≤
      2 * radiationReactionCoeff q ε₀ c * M / T := by
  have hK : 0 ≤ radiationReactionCoeff q ε₀ c := by
    unfold radiationReactionCoeff; positivity
  rw [integral_radiationReaction_work hε₀ hc hr hx, ← mul_add,
    show ∀ A B : ℝ, -A + B + A = B from fun A B => by ring, schottTerm,
    schottTerm, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hT), abs_of_nonneg hK]
  have h1 := hbound (t₀ + T)
  have h2 := hbound t₀
  have hsub : |⟪deriv (deriv x) (t₀ + T), deriv x (t₀ + T)⟫_ℝ - ⟪deriv (deriv x) t₀, deriv x t₀⟫_ℝ|
      ≤ 2 * M := by
    calc _ ≤ |⟪deriv (deriv x) (t₀ + T), deriv x (t₀ + T)⟫_ℝ| +
          |⟪deriv (deriv x) t₀, deriv x t₀⟫_ℝ| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hT]
  calc _ ≤ radiationReactionCoeff q ε₀ c * (2 * M) := mul_le_mul_of_nonneg_left hsub hK
    _ = _ := by ring

/-- EL-27.7 · Runaway: every `C³` solution of the free Abraham–Lorentz equation `m ẍ = K x⃛`
(`m ≠ 0`, `K ≠ 0`) has acceleration `ẍ(t) = e^{t/τ} ẍ(0)` with `τ = K/m`. -/
theorem abrahamLorentz_runaway {q ε₀ c m : ℝ} (hK : radiationReactionCoeff q ε₀ c ≠ 0)
    (hm : m ≠ 0) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 3 x)
    (heq : ∀ t, m • deriv (deriv x) t = radiationReactionForce q ε₀ c x t) (t : ℝ) :
    deriv (deriv x) t = exp (t / (radiationReactionCoeff q ε₀ c / m)) • deriv (deriv x) 0 := by
  obtain ⟨-, -, hd2, -⟩ := regularity hx
  set K := radiationReactionCoeff q ε₀ c
  set τ := K / m with hτ
  have hτ0 : τ ≠ 0 := div_ne_zero hK hm
  have hj (s : ℝ) : deriv (deriv (deriv x)) s = τ⁻¹ • deriv (deriv x) s := by
    have := heq s
    rw [radiationReactionForce] at this
    rw [hτ, inv_div, div_eq_inv_mul, ← smul_smul, this, smul_smul, inv_mul_cancel₀ hK, one_smul]
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => exp (-(s / τ)) • deriv (deriv x) s
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have hexp : HasDerivAt (fun s => exp (-(s / τ))) (exp (-(s / τ)) * (-(1 / τ))) s := by
      have := ((hasDerivAt_id s).div_const τ).neg.exp
      simpa using this
    convert hexp.smul (hd2 s).hasDerivAt using 1
    rw [hj, smul_smul, ← add_smul]
    simp [one_div]
  have hconst : ∀ s, g s = g 0 := fun s =>
    is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) s 0
  have := hconst t
  simp only [g, zero_div, neg_zero, exp_zero, one_smul] at this
  rw [← this, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

/-- The runaway trajectory `x(t) = τ² e^{t/τ} a₀`. -/
noncomputable def runawayTrajectory (τ : ℝ) (a₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (τ ^ 2 * exp (t / τ)) • a₀

private lemma runaway_derivs {τ : ℝ} (hτ0 : τ ≠ 0) (a₀ : EuclideanSpace ℝ (Fin 3)) :
    deriv (deriv (runawayTrajectory τ a₀)) = (fun s => exp (s / τ) • a₀) ∧
      deriv (deriv (deriv (runawayTrajectory τ a₀))) = (fun s => (τ⁻¹ * exp (s / τ)) • a₀) := by
  have hd (k : ℝ) (s : ℝ) :
      HasDerivAt (fun s => (k * exp (s / τ)) • a₀) ((k / τ * exp (s / τ)) • a₀) s := by
    have := (((hasDerivAt_id' s).div_const τ).exp.const_mul k).smul_const a₀
    convert this using 2
    ring
  have h1 : deriv (runawayTrajectory τ a₀) = fun s => ((τ ^ 2 / τ) * exp (s / τ)) • a₀ :=
    funext fun s => (hd _ s).deriv
  have h2 : deriv (deriv (runawayTrajectory τ a₀)) = fun s => ((τ ^ 2 / τ / τ) * exp (s / τ)) • a₀ :=
    by rw [h1]; exact funext fun s => (hd _ s).deriv
  have h3 : deriv (deriv (deriv (runawayTrajectory τ a₀))) =
      fun s => ((τ ^ 2 / τ / τ / τ) * exp (s / τ)) • a₀ := by
    rw [h2]; exact funext fun s => (hd _ s).deriv
  have e2 : τ ^ 2 / τ / τ = 1 := by field_simp
  have e3 : τ ^ 2 / τ / τ / τ = τ⁻¹ := by rw [e2, one_div]
  refine ⟨?_, ?_⟩
  · rw [h2]; simp only [e2, one_mul]
  · rw [h3, e3]

/-- EL-27.8 · Runaways exist: for `m ≠ 0`, `K ≠ 0` and `τ = K/m`, the trajectory
`x(t) = τ² e^{t/τ} a₀` solves the free Abraham–Lorentz equation `m ẍ = K x⃛` and has acceleration
`ẍ(t) = e^{t/τ} a₀`, growing exponentially for `τ > 0`, `a₀ ≠ 0`, with no external force. -/
theorem runawayTrajectory_solves {q ε₀ c m : ℝ} (hK : radiationReactionCoeff q ε₀ c ≠ 0)
    (hm : m ≠ 0) (a₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (deriv (runawayTrajectory (radiationReactionCoeff q ε₀ c / m) a₀)) t =
        exp (t / (radiationReactionCoeff q ε₀ c / m)) • a₀ ∧
      m • deriv (deriv (runawayTrajectory (radiationReactionCoeff q ε₀ c / m) a₀)) t =
        radiationReactionForce q ε₀ c (runawayTrajectory (radiationReactionCoeff q ε₀ c / m) a₀) t
    := by
  obtain ⟨h2, h3⟩ := runaway_derivs (τ := radiationReactionCoeff q ε₀ c / m) (div_ne_zero hK hm) a₀
  refine ⟨by rw [h2], ?_⟩
  rw [radiationReactionForce, h3, h2]
  simp only [smul_smul]
  congr 1
  field_simp

end Coelestis.Electromagnetism
