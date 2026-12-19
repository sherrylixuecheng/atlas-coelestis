import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsClass

/-!
# R8 Stage 2g — the right-hand side's decay at the landed `ε`-limit, unconditionally

`JointRegularity/RhsClass.lean` states the decay of `unregProfileRhs` at abstract data.  This
module discharges every one of those hypotheses at the `ε`-limit of `EpsilonLimitEquationSetup`,
so that the resulting statements carry **no** analytic hypothesis at all:

* the kernel decay and its constants are `RegClass.hW`, `hCW`, `hgam`, read at the scale `ε = 1`
  (they are scale-independent data of the licence bundle);
* the coefficient field's joint Gevrey bound is the **horizon-uniform** instance
  `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon` of `JointRegularity/Uniform.lean` — this
  is where it matters that the pair `(C, λ)` does not move with `t`, since the constant of the
  right-hand side must not either;
* the equilibrium's homogeneity is `EpsilonLimitSetup.f0_eq_zero_of_ne`, and its analytic
  localization and regularity are `EquilibriumClass.hf0dec` and `hgrad` through the naming equation
  `hf0hat` — i.e. `ass:P10a-analytic`, which the headline theorem already quantifies over and which
  `EpsilonLimitEquationSetup` already carries as its field `equil`.

The output is the pair of statements the time direction of the reconstruction consumes: a
horizon-uniform pointwise bound on `∂_t â₀`, and the fact that `∂_t â₀(t)` lies in the *same*
`HasMixedGevreyDecay` class as `â₀(t)` itself.

Interval and regime: `t ∈ [0, T]` for the decay (the equation itself only holds on the open
interval, but the bound does not need the equation); every mode, every velocity frequency.  The
constants are the `t`-free `rhsGevreyConst`/`rhsGevreyRate` at the horizon-uniform pair.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The equilibrium's two properties, at the setup -/

/-- **The equilibrium fibre is continuous.**  `EquilibriumClass.hgrad` makes `f̂⁰` Fréchet
differentiable everywhere, hence continuous, and `hf0hat` identifies it with the zero mode of the
zeroth moment.  This is the fibre-continuity input of the decay class, and it is not available from
`RegClass`, which controls the equilibrium only in `L²`. -/
theorem EpsilonLimitEquationSetup.continuous_f0_zeroMode {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) :
    Continuous (D.toEpsilonLimitSetup.f0 0 0) := by
  have hcont : Continuous D.equil.f0hat :=
    continuous_iff_continuousAt.2 fun x => (D.equil.hgrad x).continuousAt
  exact hcont.congr fun xi => D.equil.hf0hat xi

/-- **`ass:P10a-analytic` at the zero mode.**  `‖f̂⁰₀(0, ξ)‖ ≤ C_{f⁰}·e^{−λ₀‖ξ‖}` — the sharper
form of `EquilibriumClass.norm_f0_zeroMode_le`, keeping the exponential rather than discarding it,
which is what supplies the whole velocity decay of the background term. -/
theorem EpsilonLimitEquationSetup.norm_f0_zeroMode_exp_le {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖D.toEpsilonLimitSetup.f0 0 0 xi‖ ≤ D.equil.C_f0 * Real.exp (-(D.equil.lam0 * ‖xi‖)) := by
  have h := D.equil.hf0dec xi
  rw [D.equil.hf0hat xi] at h
  exact h

/-! ## The pointwise Gevrey bound on `∂_t â₀`, unconditionally -/

/-- The horizon-uniform Gevrey amplitude of the `ε`-limit's right-hand side. -/
def limitRhsConst {P : LDParameters d} (D : EpsilonLimitEquationSetup P) : ℝ :=
  rhsGevreyConst d D.toEpsilonLimitSetup.C_W
    (gevreySupConst d P 0 D.toEpsilonLimitSetup.M) D.equil.C_f0
    (lam P D.toEpsilonLimitSetup.T) D.equil.lam0 P.s D.toEpsilonLimitSetup.T

/-- The horizon-uniform Gevrey rate of the `ε`-limit's right-hand side. -/
def limitRhsRate {P : LDParameters d} (D : EpsilonLimitEquationSetup P) : ℝ :=
  rhsGevreyRate (lam P D.toEpsilonLimitSetup.T) D.equil.lam0

theorem limitRhsRate_pos {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    0 < limitRhsRate D :=
  rhsGevreyRate_pos (lam_pos P D.toEpsilonLimitSetup.T) D.equil.hlam0

/-- **The deferral `MATH-R8-time-derivative-decay`, closed at the landed `ε`-limit.**

    ‖unregProfileRhs W f⁰ t â₀(t) 0 (k, η)‖ ≤ C′·e^{−λ′⟨k,η⟩^{P.s}}    for every `t ∈ [0,T]` ,

with `C′` and `λ′ > 0` free of `t`, `k` and `η`.  By `hasDerivAt_limitCoeffRep` the left-hand side
**is** `‖∂_t â₀(t, k, η)‖` at every interior horizon time, so this is the size bound the register
entry records as missing — "and NO size bound on its right-hand side at all".

No hypothesis: every input is a field of the setup or of the equilibrium class it carries. -/
theorem EpsilonLimitEquationSetup.norm_unregProfileRhs_limit_le {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) 0 k eta‖
      ≤ limitRhsConst D * Real.exp (-(limitRhsRate D * mixedBracket k eta ^ P.s)) := by
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  exact norm_unregProfileRhs_zero_gevrey_le hC.hgam hC.hCW.le hC.hW
    (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg)
    (lam_pos P D.toEpsilonLimitSetup.T) (s_pos P) (s_le_one P)
    (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon ht m xi)
    (fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
    D.equil.hlam0 D.norm_f0_zeroMode_exp_le ht k eta

/-- **`∂_t â₀(t)` lies in the joint Gevrey decay class, at horizon-uniform constants.**

This is the statement the `∂_t` direction of the classical reconstruction runs on: it puts the time
derivative of the coefficient field into exactly the hypothesis class
`ClassicalReconstruction.lean` is written against, so differentiating the double inversion in the
time costs no estimate beyond this one. -/
theorem EpsilonLimitEquationSetup.hasMixedGevreyDecay_unregProfileRhs {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasMixedGevreyDecay
      (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) 0)
      (limitRhsConst D) (limitRhsRate D) P.s := by
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  exact hasMixedGevreyDecay_unregProfileRhs_zero hC.hgam hC.hCW.le hC.hW
    (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg)
    (lam_pos P D.toEpsilonLimitSetup.T) (s_pos P) (s_le_one P)
    (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon ht m xi)
    (fun m => D.toEpsilonLimitSetup.continuous_limitCoeffRep_freq ht m)
    (fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
    D.continuous_f0_zeroMode D.equil.hlam0 D.norm_f0_zeroMode_exp_le ht

end

end Limit

end LandauDamping
