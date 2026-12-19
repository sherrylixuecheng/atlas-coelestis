import LandauDamping.Volterra.Resolvent.Perturbative.Kernel

/-!
# The P10a hypothesis set is inhabited, nondegenerately (P10a Layer 5)

`thm:P10a-existence` adds **two** things to the landed P10 bundle: one new standing hypothesis on
the background (`ass:P10a-analytic`, `‖f̂⁰(η)‖ ≤ C_{f⁰}e^{-λ₀‖η‖}`) and one smallness threshold
(`eq:P10a-star`, `C_WC_{f⁰} < eλ₀²/4`). `_formalization/run_acceleration.md` §7 measured that a
hypothesis bundle without a **nondegenerate** inhabitation theorem closes nothing — the all-zero
datum satisfied P08's 134-field bundle twice, and here the specific degeneracy to rule out is
`f̂⁰ ≡ 0 ⟹ K ≡ 0 ⟹ R ≡ 0`, which inhabits everything and collapses `prop:P10-volterra` to the
tautology `ρ̂ = H`.

`perturbative_hypotheses_nonvacuous` exhibits

    Ŵ(k) = ¼·|k|^{-2},   f̂⁰(η) = e^{-‖η‖²/2},
    C_W = ¼,  γ_W = 1,  λ₀ = 1,  C_{f⁰} = e^{1/2},

which satisfies `ass:P00-potential`, `ass:P10a-analytic`, measurability, the threshold
`C_WC_{f⁰} = e^{1/2}/4 ≈ 0.412 < e/4 ≈ 0.680`, **and** `K(1,k) ≠ 0` at the mode
`k = (1,…,1) ≠ 0`, which needs `0 < d`.

## What this is not

**This is a hypothesis-set witness, not a physical equilibrium.** Nothing here claims that
`e^{-‖η‖²/2}` is the velocity-Fourier transform of a Vlasov equilibrium in this repository's own
sense, nor that `¼|k|^{-2}` is the Coulomb/Poisson potential at this normalization. The physical
(Maxwellian) witness remains open, `_formalization/deferrals.yaml#MATH-P07-maxwellian`; of it,
`GevreyScalarInequalities.exp_neg_sq_le_exp_neg_linear` discharges the *(P0-analytic)* half only,
and the Gevrey/moment half (`ass:P07-f0`) is untouched.

The general Penrose-stable, `O(1)`-size case is likewise **not** covered — only `eq:P10a-star` is
(`rem:P10a-scope-disclosed`, `_formalization/deferrals.yaml#MATH-P10a-penrose-general`).

## No bridge to the Gaussian tree

Nothing here **uses** `Volterra.ModelKernelBound`, `Volterra.eps0`, `rhoNeumann` or
`volterraSolution_unique` (`rem:P10a-no-bridge`), and nothing imports
`Volterra/GaussianKernel.lean`, `Volterra/GaussianMain.lean` or `Volterra/Uniqueness.lean`, even
transitively. As in `Perturbative/Kernel.lean`, the guarantee is a use-site one: `ModelKernelBound`
and `eps0` are in the transitive closure through `Resolvent/Reduction`. Note also that the Gaussian
in `witnessGaussian` is a Gaussian in the **velocity frequency** of a fixed background, not the
Gaussian-in-time kernel bound `ModelKernelBound` asks for.
-/

open MeasureTheory CylinderFourier PeriodicBox

namespace Volterra.Resolvent

/-! ## The witness pair -/

/-- The witness potential `Ŵ(k) = ¼|k|^{-2}`, i.e. `ass:P00-potential` at `C_W = ¼`, `γ_W = 1`
**with equality**. The exponent is written `-(1 + 1)` rather than `-2` so that it matches the
landed `ass:P00-potential` idiom `latticeNorm k ^ (-(1 + γ_W))` syntactically (a `Real.rpow`). -/
noncomputable def witnessPotential (d : ℕ) : LatticeVec d → ℂ :=
  fun k => (((1 / 4 : ℝ) * latticeNorm k ^ (-(1 + (1 : ℝ)))) : ℝ)

/-- The witness background transform `f̂⁰(η) = e^{-‖η‖²/2}`, a Gaussian in the velocity
frequency. -/
noncomputable def witnessGaussian (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  fun η => ((Real.exp (-(‖η‖ ^ 2 / 2)) : ℝ) : ℂ)

theorem witnessPotential_apply {d : ℕ} (k : LatticeVec d) :
    witnessPotential d k = (((1 / 4 : ℝ) * latticeNorm k ^ (-(1 + (1 : ℝ)))) : ℝ) := rfl

theorem witnessGaussian_apply {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) :
    witnessGaussian d η = ((Real.exp (-(‖η‖ ^ 2 / 2)) : ℝ) : ℂ) := rfl

/-- `ass:P00-potential` for the witness potential, **with equality**: the modulus of a nonnegative
real coercion is itself. -/
theorem norm_witnessPotential {d : ℕ} (k : LatticeVec d) :
    ‖witnessPotential d k‖ = (1 / 4 : ℝ) * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * latticeNorm k ^ (-(1 + (1 : ℝ))) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (latticeNorm_nonneg k) _)
  rw [witnessPotential_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]

/-- The witness background is measurable — it is continuous. -/
theorem measurable_witnessGaussian (d : ℕ) : Measurable (witnessGaussian d) := by
  have hcont : Continuous (witnessGaussian d) := by
    unfold witnessGaussian
    fun_prop
  exact hcont.measurable

/-- **`ass:P10a-analytic` for the witness background, at `λ₀ = 1` and `C_{f⁰} = e^{1/2}`.**
This is `GevreyScalarInequalities.exp_neg_sq_le_exp_neg_linear` at `λ₀ = 1`, `x = ‖η‖`: a Gaussian
is exponentially localized at *every* rate, the constant being `e^{λ₀²/2}`. -/
theorem norm_witnessGaussian_le {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) :
    ‖witnessGaussian d η‖ ≤ Real.exp (1 / 2) * Real.exp (-(1 * ‖η‖)) := by
  have hnorm : ‖witnessGaussian d η‖ = Real.exp (-(‖η‖ ^ 2 / 2)) := by
    rw [witnessGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le]
  have h := GevreyScalarInequalities.exp_neg_sq_le_exp_neg_linear (lam0 := 1) (x := ‖η‖)
    (norm_nonneg η)
  have he : Real.exp ((1 : ℝ) ^ 2 / 2) = Real.exp (1 / 2) := by norm_num
  rw [he] at h
  rw [hnorm]
  exact h

/-! ## `prop:P10a-nonvacuity` — the inhabitation theorem -/

/-- **The P10a hypothesis set is inhabited, and nondegenerately so.** For every `d ≥ 1` there are
a potential `Ŵ`, a background transform `f̂⁰` and constants `C_W, γ_W, λ₀, C_{f⁰}` such that

* `0 < C_W`, `1 ≤ γ_W`, `0 < λ₀`, `0 < C_{f⁰}` and `f̂⁰` is measurable;
* `ass:P00-potential` holds: `‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ_W)}` for every `k ≠ 0`;
* `ass:P10a-analytic` holds: `‖f̂⁰(η)‖ ≤ C_{f⁰}e^{-λ₀‖η‖}`;
* the smallness threshold `eq:P10a-star` holds: `C_WC_{f⁰} < eλ₀²/4`;
* **and the kernel does not vanish identically**: `K(t,k) ≠ 0` for some `t > 0` and some `k ≠ 0`.

Witness: `Ŵ = witnessPotential` (`C_W = ¼`, `γ_W = 1`, with equality), `f̂⁰ = witnessGaussian`
(`λ₀ = 1`, `C_{f⁰} = e^{1/2}`); the threshold reads `e^{1/2}/4 < e/4`, i.e. `e^{1/2} < e`. The
nondegeneracy is checked at `t = 1` and `k = (1,…,1)`, where every factor of `def:P10a-Kern` is
nonzero — this is the only place `0 < d` is used, and it is genuinely needed: at `d = 0` the
punctured lattice is empty and no nondegenerate mode exists.

**Disclosure.** This is a witness for the **hypothesis set**, not a physical equilibrium; see the
module docstring. The last conjunct is what rules out the degenerate inhabitation `f̂⁰ ≡ 0`, under
which `thm:P10a-existence` would be true and empty (`run_acceleration.md` §7). -/
theorem perturbative_hypotheses_nonvacuous (d : ℕ) (hd : 0 < d) :
    ∃ (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (C_W gammaW lam0 C_f0 : ℝ),
      0 < C_W ∧ 1 ≤ gammaW ∧ 0 < lam0 ∧ 0 < C_f0 ∧ Measurable f0hat
        ∧ (∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
        ∧ (∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
        ∧ C_W * C_f0 < Real.exp 1 * lam0 ^ 2 / 4
        ∧ ∃ (t : ℝ) (k : LatticeVec d), 0 < t ∧ k ≠ 0 ∧ kernP10 W f0hat t k ≠ 0 := by
  obtain ⟨i0⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hk0ne : (fun _ => (1 : ℤ)) ≠ (0 : LatticeVec d) := by
    intro h
    have h1 := congrFun h i0
    simp at h1
  have hkap0 : (0 : ℝ) < latticeNorm (fun _ => (1 : ℤ) : LatticeVec d) :=
    latticeNorm_pos hk0ne
  -- `eq:P10a-star` at these constants: `e^{1/2}/4 < e/4`
  have hstar : (1 / 4 : ℝ) * Real.exp (1 / 2) < Real.exp 1 * 1 ^ 2 / 4 := by
    have h : Real.exp (1 / 2 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    nlinarith [h]
  -- nondegeneracy: every factor of `def:P10a-Kern` is nonzero at `t = 1`, `k = (1,…,1)`
  have hnz : kernP10 (witnessPotential d) (witnessGaussian d) 1
      (fun _ => (1 : ℤ) : LatticeVec d) ≠ 0 := by
    rw [kernP10_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact neg_ne_zero.mpr (by norm_num)
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hkap0.ne')
    · rw [witnessPotential_apply]
      refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hkap0 _)
    · rw [witnessGaussian_apply]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact ⟨witnessPotential d, witnessGaussian d, 1 / 4, 1, 1, Real.exp (1 / 2), by norm_num,
    le_rfl, one_pos, Real.exp_pos _, measurable_witnessGaussian d,
    fun k _ => le_of_eq (norm_witnessPotential k), fun η => norm_witnessGaussian_le η, hstar,
    1, (fun _ => (1 : ℤ)), one_pos, hk0ne, hnz⟩

end Volterra.Resolvent
