import Coelestis.AMOPhysics.BetheLambShift
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.BigOperators

/-!
# AM-17 · The Bethe weighted sum from the double-commutator sum rule

**Theory.** In Bethe's estimate (AM-17.1) the channel weights are
`w_m = (E_m − E_n) |⟨m|p|n⟩|² / (M c)²` (gap times squared velocity matrix element, in units of
`c²`), and their sum over the positive-gap channels is supplied by the hypothesis `hSum`,
`∑ w = 4 α² Z⁴ Ry / n³`. The textbook route to that value is the Thomas–Reiche–Kuhn type sum
rule `∑_m (E_m − E_n) |p_mn|² = ½ ⟨n|[p, [H, p]]|n⟩`, followed by `[p, [H, p]] = ħ² ∇²V` and
`∇²(−Zαħc/r) = 4π Zαħc δ³(r)`, so that the right side is `2π Z α ħ³ c |ψ_n(0)|²`, and finally
`|ψ_n(0)|² = Z³/(π n³ a₀³)` for `nS` states.

This module proves the first step exactly, for any Hermitian operator `p` on a finite-dimensional
space written in an eigenbasis of `H`, and derives `hSum` for the ground state from the two
remaining physical inputs: the contact value of the double commutator and the hydrogen density
at the origin.

**Setting.** A finite index set `ι` of energy eigenstates with energies `E : ι → ℝ`;
`H = diag(E)`; the momentum component is a Hermitian matrix `P` (`P.IsHermitian`). For the Bethe
bridge, `n` is a ground state (`E n ≤ E m` for all `m`), so every channel has a nonnegative gap
and only positive-gap channels contribute.

**Assumptions (explicit hypotheses of the bridge).**
* `hContact`: `½ ⟨n|[P,[H,P]]|n⟩ = 2π Z α ħ³ c ρ₀` (the Coulomb contact term, `ρ₀ = |ψ_n(0)|²`).
* `hDensity`: `ρ₀ = Z³/(π n³ a₀³)`, with `a₀ = ħ/(M c α)` and `Ry = α² M c²/2`.
* `hWeight`: the positive-gap weights have positive total (as in AM-17.1).

**What is derived.**
* `double_commutator_sum_rule`: `[P,[H,P]]_nn = 2 ∑_m (E_m − E_n) |P_mn|²` (complex form).
* `double_commutator_sum_rule_re`: `∑_m (E_m − E_n) |P_mn|² = Re [P,[H,P]]_nn / 2`.
* `positive_gap_sum_rule`: the positive-gap part equals `Re [P,[H,P]]_nn / 2` minus the
  negative-gap part (which Bethe's positive-gap model of AM-17.1 omits).
* `bethe_weight_sum_of_contact`: for a ground state the Bethe weights sum to `4 α² Z⁴ Ry / n³`.
* `bethe_s_state_leading_log_of_contact`: AM-17.1's leading-log formula for the ground state with
  `hSum` replaced by the contact and density inputs.

**Version.** Finite-dimensional (truncated) eigenbasis; ground state only, so that no
negative-gap channel arises. Bethe's 2s numbers (AM-17.2) include the negative-gap 1s channel
and are not covered by the bridge.

**Proof sketch.** In the eigenbasis `[H,P]_mn = (E_m − E_n) P_mn`, so the diagonal entry of
`[P,[H,P]]` is `∑_m 2 (E_m − E_n) P_nm P_mn`, and `P_nm = conj P_mn`. Split the sum by the sign
of the gap; the zero-gap terms vanish.

**Not covered.** The canonical identity `[p,[H,p]] = ħ²∇²V` (impossible for finite matrices, by
the trace argument against `[x,p] = iħ`), the distributional Laplacian of the Coulomb potential,
the hydrogen value `|ψ_n(0)|²` for `n ≥ 2`, continuum states, and excited states with
negative-gap channels.

Catalogue id: AM-17 (proposed AM-17.5–AM-17.9). Statement and proof written by Claude Opus 5.5
medium.
-/

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- The Hamiltonian in its eigenbasis: the diagonal matrix of the energies. -/
noncomputable def energyMatrix {ι : Type*} [DecidableEq ι] (E : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (E i : ℂ)

/-- The commutator `[A, B] = A B − B A` of square complex matrices. -/
noncomputable def matrixCommutator {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

-- A sum over a subtype of channels as a sum of `if` terms over all states.
private lemma sum_subtype_eq_sum_ite {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) : ∑ m : {m // p m}, f m = ∑ m, if p m then f m else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f).symm

/-- **Double-commutator sum rule (complex form).** For a Hermitian `P` and `H = diag(E)`, the
diagonal entry of `[P, [H, P]]` at `n` is `2 ∑_m (E_m − E_n) |P_mn|²`. -/
theorem double_commutator_sum_rule {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ)
    (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι) :
    matrixCommutator P (matrixCommutator (energyMatrix E) P) n n =
      2 * ∑ m, ((E m - E n : ℝ) : ℂ) * (Complex.normSq (P m n) : ℂ) := by
  have hC : ∀ i j, matrixCommutator (energyMatrix E) P i j = ((E i : ℂ) - E j) * P i j := by
    intro i j
    simp only [matrixCommutator, energyMatrix, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    ring
  show (P * matrixCommutator (energyMatrix E) P - matrixCommutator (energyMatrix E) P * P) n n = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hC]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hConj : conj (P m n) = P n m := hHerm.apply n m
  rw [Complex.normSq_eq_conj_mul_self, hConj]
  push_cast
  ring

/-- **Double-commutator sum rule (real form).** `∑_m (E_m − E_n) |P_mn|² = Re [P,[H,P]]_nn / 2`. -/
theorem double_commutator_sum_rule_re {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ)
    (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι) :
    ∑ m, (E m - E n) * Complex.normSq (P m n) =
      (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 := by
  rw [double_commutator_sum_rule E P hHerm n]
  have hCast : (2 * ∑ m, ((E m - E n : ℝ) : ℂ) * (Complex.normSq (P m n) : ℂ)) =
      (((2 * ∑ m, (E m - E n) * Complex.normSq (P m n)) : ℝ) : ℂ) := by
    norm_cast
  rw [hCast, Complex.ofReal_re]
  ring

/-- **Positive-gap part of the sum rule.** The channels with `E n < E m` contribute
`Re [P,[H,P]]_nn / 2` minus the contribution of the channels with `E m < E n`. -/
theorem positive_gap_sum_rule {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ)
    (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι) :
    ∑ m : {m : ι // E n < E m}, (E m - E n) * Complex.normSq (P m n) =
      (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 -
        ∑ m : {m : ι // E m < E n}, (E m - E n) * Complex.normSq (P m n) := by
  have hTotal := double_commutator_sum_rule_re E P hHerm n
  have hSplit : ∀ m, (E m - E n) * Complex.normSq (P m n) =
      (if E n < E m then (E m - E n) * Complex.normSq (P m n) else 0) +
        (if E m < E n then (E m - E n) * Complex.normSq (P m n) else 0) := by
    intro m
    rcases lt_trichotomy (E n) (E m) with hLt | hEq | hGt
    · simp [hLt, not_lt.mpr hLt.le]
    · simp [hEq]
    · simp [hGt, not_lt.mpr hGt.le]
  rw [sum_subtype_eq_sum_ite (fun m => E n < E m) (fun m => (E m - E n) * Complex.normSq (P m n)),
    sum_subtype_eq_sum_ite (fun m => E m < E n) (fun m => (E m - E n) * Complex.normSq (P m n)),
    ← hTotal, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => (hSplit m).symm

/-- **Bethe weights of a ground state.** If `n` is a ground state, the contact term is
`½ ⟨n|[P,[H,P]]|n⟩ = 2π Z α ħ³ c ρ₀`, `ρ₀ = Z³/(π n³ a₀³)`, `a₀ = ħ/(M c α)` and
`Ry = α² M c²/2`, then the positive-gap Bethe weights `(E_m − E_n)|P_mn|²/(M c)²` sum to
`4 α² Z⁴ Ry / n³`, the value assumed as `hSum` in AM-17.1. -/
theorem bethe_weight_sum_of_contact {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ)
    (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι) (hGround : ∀ m, E n ≤ E m)
    (mass c ħ alpha Z rydberg nq rho0 a0 : ℝ)
    (hMass : 0 < mass) (hc : 0 < c) (hPlanck : 0 < ħ) (hAlpha : 0 < alpha) (hn : 0 < nq)
    (hContact : (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 =
      2 * Real.pi * Z * alpha * ħ ^ 3 * c * rho0)
    (hDensity : rho0 = Z ^ 3 / (Real.pi * nq ^ 3 * a0 ^ 3))
    (hBohr : a0 = ħ / (mass * c * alpha))
    (hRydberg : rydberg = alpha ^ 2 * mass * c ^ 2 / 2) :
    ∑ m : {m : ι // E n < E m}, (E m - E n) * Complex.normSq (P m n) / (mass * c) ^ 2 =
      4 * alpha ^ 2 * Z ^ 4 * rydberg / nq ^ 3 := by
  have hNeg : ∑ m : {m : ι // E m < E n}, (E m - E n) * Complex.normSq (P m n) = 0 :=
    Finset.sum_eq_zero fun m _ => absurd m.2 (not_lt.mpr (hGround m))
  rw [← Finset.sum_div, positive_gap_sum_rule E P hHerm n, hNeg, sub_zero, hContact, hDensity,
    hBohr, hRydberg]
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hMass' := hMass.ne'
  have hc' := hc.ne'
  have hPlanck' := hPlanck.ne'
  have hAlpha' := hAlpha.ne'
  have hn' := hn.ne'
  field_simp
  ring

/-- **AM-17.1 for a ground state without the assumed sum.** With the channels `E n < E m`,
gaps `E m − E n` and Bethe weights `(E m − E n)|P_mn|²/(M c)²` of a ground state, the contact
and density inputs replace `hSum`, and the leading logarithms combine as in AM-17.1. -/
theorem bethe_s_state_leading_log_of_contact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι) (hGround : ∀ m, E n ≤ E m)
    (mass c ħ cutoff alpha Z rydberg nq rho0 a0 : ℝ)
    (hMass : 0 < mass) (hc : 0 < c) (hPlanck : 0 < ħ) (hAlpha : 0 < alpha) (hn : 0 < nq)
    (hCutoff : 0 < cutoff)
    (hWeight : 0 < ∑ m : {m : ι // E n < E m},
      (E m - E n) * Complex.normSq (P m n) / (mass * c) ^ 2)
    (hContact : (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 =
      2 * Real.pi * Z * alpha * ħ ^ 3 * c * rho0)
    (hDensity : rho0 = Z ^ 3 / (Real.pi * nq ^ 3 * a0 ^ 3))
    (hBohr : a0 = ħ / (mass * c * alpha))
    (hRydberg : rydberg = alpha ^ 2 * mass * c ^ 2 / 2) :
    let gap := fun m : {m : ι // E n < E m} => E m - E n
    let weight := fun m : {m : ι // E n < E m} =>
      (E m - E n) * Complex.normSq (P m n) / (mass * c) ^ 2
    let effectiveGap := Real.exp ((∑ m, weight m * Real.log (gap m)) / (∑ m, weight m))
    2 * alpha / (3 * Real.pi) * (∑ m, weight m * Real.log (cutoff / gap m)) =
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / nq ^ 3 *
        Real.log (cutoff / effectiveGap) := by
  intro gap weight
  exact bethe_s_state_leading_log gap weight cutoff alpha Z rydberg nq
    (fun m => sub_pos.mpr m.2) hCutoff hWeight
    (bethe_weight_sum_of_contact E P hHerm n hGround mass c ħ alpha Z rydberg nq rho0 a0
      hMass hc hPlanck hAlpha hn hContact hDensity hBohr hRydberg)

end Coelestis.AMOPhysics
