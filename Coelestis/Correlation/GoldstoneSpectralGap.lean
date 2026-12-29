import Coelestis.Correlation.GoldstoneZeroTemperature
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# CR-07 · Goldstone zero-temperature limit under a spectral gap

**Theory.** Linked-cluster theorem, zero-temperature (Goldstone) form: the ground-state energy
shift `E₀(λ) − E₀(0)` of `H(λ) = H₀ + λV` is analytic near `λ = 0` and its Taylor coefficients
are the `β → ∞` limits of `−β⁻¹` times the connected thermal Wick-diagram sums.

**Setting.** A finite configuration space; `H₀` diagonal with real energies; `V` an algebraic Fock
operator; complex coupling `λ`. Norms on `Config → ℂ` are sup norms.

**Assumptions (explicit hypotheses).**
* `hgap`: `H₀` has a unique ground configuration `c₀` with gap `Δ > 0`:
  `energy c₀ + Δ ≤ energy c` for `c ≠ c₀`.
* `hV`: the row sums `Σₙ |⟨m|V|n⟩|` are at most `v`.
* `hrv`: the radius satisfies `r v ≤ Δ/8`; it does not depend on `β`.
* For the identification with ground energies (real `λ`): `V` Hermitian.

**Results.**
* CR-07.7 `goldstone_gap_branch_tendsto`: on `|λ| < r` there is a holomorphic `G`, `G 0 = 0`,
  and for large `β` a holomorphic branch `L β` of `log(Z(λ,β)/Z(0,β))` agreeing with the principal
  logarithm near `0`, with `−β⁻¹ L β → G` uniformly; `G λ = E₀(λ) − E₀(0)` at real `λ`
  (Hermitian `V`).
* CR-07.8 `goldstone_gap_tendsto_connected_coeff`: for fermions, the rescaled connected
  Wick-diagram sums of order `n ≥ 1` converge to `G⁽ⁿ⁾(0)`.
* CR-07.9 `goldstone_slit_conv_iteratedDeriv_eq_zero`: the principal-branch hypotheses of CR-07.6
  (`hslit`, `hconv`) force `G⁽ⁿ⁾(0) = 0` for `n ≥ 1`. They fail as soon as the shift is
  non-constant, because `Z(λ,β)/Z(0,β) ≈ e^{−β(E₀(λ)−E₀(0))}` winds around `0` when
  `Im E₀(λ) ≠ 0`. So CR-07.6's hypotheses cannot be derived from a gap; CR-07.7/.8 replace them.

**Proof sketch.** A contraction (fixed point of `x ↦ λ(V(e₀+x))ᵢ/(E(x) − eᵢ)`, Lipschitz
constant `1/2` for `|λ|v ≤ Δ/8`) gives the perturbed ground eigenvector `ψ = e₀ + x` and eigenvalue
`E(λ)`, holomorphic as a uniform limit of holomorphic iterates. The similarity `S = 1 + x e₀ᵀ`
makes `e₀` an eigenvector of `T = S⁻¹HS`; `Tr e^{−βT} − e^{−βE}` is a sum of diagonal entries of
`e^{−βW}` for a matrix `W` equal to `T` off row `c₀`, and `‖e^{−βW}‖ ≤ e^{−β(e₀+Δ−2|λ|v)}` from a
row-sum bound on `c − W`. Hence `Z e^{βE} = 1 + u` with `|u| ≤ N e^{−5βΔ/8}`, and
`L β = −β(E − e₀) + log(1+u) − log(1+u₀)` is the required branch. Weierstrass' theorem and
CR-07.2 give the coefficients. CR-07.9 uses `|Im log| ≤ π` and the open mapping theorem.

**Not covered.** Goldstone's time-ordered ground-state diagram rules; the thermodynamic limit; an
optimal radius (`r v ≤ Δ/8` is not sharp); the radius of convergence of the connected series.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open Filter Topology
open scoped BigOperators

noncomputable section

section Operators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma basis_apply (j i : ι) :
    finiteAnalyticBasis j i = if i = j then (1 : ℂ) else 0 := by
  simp [finiteAnalyticBasis, Pi.single_apply]

private lemma op_apply_eq_sum (A : FiniteContinuousOperator ι) (x : ι → ℂ) (i : ι) :
    A x i = ∑ j, x j * A (finiteAnalyticBasis j) i := by
  conv_lhs => rw [← (Pi.basisFun ℂ ι).sum_repr x]
  simp [map_sum, map_smul, Finset.sum_apply, finiteAnalyticBasis]

private lemma norm_basis_le (j : ι) : ‖finiteAnalyticBasis j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [basis_apply]
  split_ifs <;> simp

/-- Row-sum bound for the operator norm on `ι → ℂ` with the sup norm. -/
private lemma opNorm_le_of_rowSum (A : FiniteContinuousOperator ι) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖A (finiteAnalyticBasis j) i‖ ≤ C) : ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [op_apply_eq_sum]
  calc ‖∑ j, x j * A (finiteAnalyticBasis j) i‖
      ≤ ∑ j, ‖x j * A (finiteAnalyticBasis j) i‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖x‖ * ‖A (finiteAnalyticBasis j) i‖ := by
        gcongr with j
        rw [norm_mul]
        gcongr
        exact norm_le_pi_norm x j
    _ = ‖x‖ * ∑ j, ‖A (finiteAnalyticBasis j) i‖ := by rw [Finset.mul_sum]
    _ ≤ ‖x‖ * C := by gcongr; exact hrow i
    _ = C * ‖x‖ := mul_comm _ _

private lemma norm_exp_le_exp_norm (A : FiniteContinuousOperator ι) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖
  have hre : NormedSpace.exp ‖A‖ = Real.exp ‖A‖ := (congrFun Real.exp_eq_exp_ℝ _).symm
  rw [hre] at hr
  rw [← hs.tsum_eq]
  refine tsum_of_norm_bounded hr fun n => ?_
  rw [norm_smul, smul_eq_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hpow n) (by positivity)

/-- Semigroup bound: if `‖c·1 − W‖ ≤ c − d + k`, then `‖exp(−tW)‖ ≤ e^{−t(d−k)}` for `t ≥ 0`. -/
private lemma norm_exp_neg_smul_le (W : FiniteContinuousOperator ι) {c d k t : ℝ} (ht : 0 ≤ t)
    (hW : ‖(c : ℂ) • (1 : FiniteContinuousOperator ι) - W‖ ≤ c - d + k) :
    ‖NormedSpace.exp ((-t) • W)‖ ≤ Real.exp (-t * (d - k)) := by
  set M := (c : ℂ) • (1 : FiniteContinuousOperator ι) - W with hM
  have hsplit : (-t) • W = algebraMap ℂ (FiniteContinuousOperator ι) ((-(t * c) : ℝ) : ℂ) +
      (t : ℂ) • M := by
    ext v i
    simp [hM, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    ring
  have hcomm : Commute (algebraMap ℂ (FiniteContinuousOperator ι) ((-(t * c) : ℝ) : ℂ))
      ((t : ℂ) • M) := Algebra.commutes _ _
  let +nondep : NormedAlgebra ℚ (FiniteContinuousOperator ι) := .restrictScalars ℚ ℂ _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, ← NormedSpace.algebraMap_exp_comm,
    ← Algebra.smul_def, norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp_ofReal]
  calc Real.exp (-(t * c)) * ‖NormedSpace.exp ((t : ℂ) • M)‖
      ≤ Real.exp (-(t * c)) * Real.exp (t * (c - d + k)) := by
        gcongr
        refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left hW ht
    _ = Real.exp (-t * (d - k)) := by rw [← Real.exp_add]; ring_nf

/-- `exp A` acts on an eigenvector of `A` by the exponential of the eigenvalue. -/
private lemma exp_apply_of_eigen (A : FiniteContinuousOperator ι) (μ : ℂ) (v : ι → ℂ)
    (hv : A v = μ • v) : NormedSpace.exp A v = Complex.exp μ • v := by
  have hpow : ∀ k : ℕ, (A ^ k) v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, hv, map_smul, ih, smul_smul, ← pow_succ']
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (ContinuousLinearMap.apply ℂ (ι → ℂ) v)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const v
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, hpow,
    smul_smul] at h1
  simp only [smul_eq_mul] at h2
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique (by simpa only [smul_smul] using h2)

/-- If `M` and `N` agree on every row except `c₀`, and `N` maps `e_{c₀}` into its span, then
all powers agree on those rows. -/
private lemma pow_apply_eq_of_rows (M N : FiniteContinuousOperator ι) (c₀ : ι) (n : ℂ)
    (hN : N (finiteAnalyticBasis c₀) = n • finiteAnalyticBasis c₀)
    (hrow : ∀ v i, i ≠ c₀ → M v i = N v i) (k : ℕ) :
    ∀ v i, i ≠ c₀ → (M ^ k) v i = (N ^ k) v i := by
  induction k with
  | zero => intro v i _; rfl
  | succ k ih =>
    intro v i hi
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      hrow _ _ hi]
    have hdiff : (M ^ k) v = (N ^ k) v +
        ((M ^ k) v c₀ - (N ^ k) v c₀) • finiteAnalyticBasis c₀ := by
      funext j
      by_cases hj : j = c₀
      · subst hj; simp [basis_apply]
      · simp [basis_apply, hj, ih v j hj]
    rw [hdiff, map_add, map_smul, hN, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      basis_apply, if_neg hi]
    simp

private lemma exp_apply_eq_of_rows (M N : FiniteContinuousOperator ι) (c₀ : ι) (n : ℂ)
    (hN : N (finiteAnalyticBasis c₀) = n • finiteAnalyticBasis c₀)
    (hrow : ∀ v i, i ≠ c₀ → M v i = N v i) (v : ι → ℂ) (i : ι) (hi : i ≠ c₀) :
    NormedSpace.exp M v i = NormedSpace.exp N v i := by
  let L : FiniteContinuousOperator ι →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ (ι → ℂ) v)
  have hM := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).mapL L
  have hN' := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) N).mapL L
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply] at hM hN'
  refine hM.unique ?_
  convert hN' using 2 with k
  rw [pow_apply_eq_of_rows M N c₀ n hN hrow k v i hi]

/-- Trace of `exp(−βT)` when `e_{c₀}` is an eigenvector of `T`, compared with a matrix `W` that
agrees with `T` off row `c₀`. -/
private lemma norm_trace_exp_sub_le (T W : FiniteContinuousOperator ι) (c₀ : ι) (E a : ℂ)
    (β : ℝ) (hT : T (finiteAnalyticBasis c₀) = E • finiteAnalyticBasis c₀)
    (hW : W (finiteAnalyticBasis c₀) = a • finiteAnalyticBasis c₀)
    (hrow : ∀ v i, i ≠ c₀ → T v i = W v i) :
    ‖ContinuousLinearMap.finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • T)) -
        Complex.exp (-β * E)‖ ≤
      (Fintype.card ι : ℝ) * ‖NormedSpace.exp ((-β) • W)‖ := by
  have hT' : ((-β) • T) (finiteAnalyticBasis c₀) =
      ((-β : ℝ) * E : ℂ) • finiteAnalyticBasis c₀ := by
    rw [ContinuousLinearMap.smul_apply, hT, ← Complex.coe_smul, smul_smul]
  have hW' : ((-β) • W) (finiteAnalyticBasis c₀) =
      ((-β : ℝ) * a : ℂ) • finiteAnalyticBasis c₀ := by
    rw [ContinuousLinearMap.smul_apply, hW, ← Complex.coe_smul, smul_smul]
  have hrow' : ∀ v i, i ≠ c₀ → ((-β) • T) v i = ((-β) • W) v i := by
    intro v i hi
    simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, hrow v i hi]
  rw [finiteDimensionalOperatorTrace_finiteAnalyticBasis, Fintype.sum_eq_add_sum_compl c₀]
  have h0 : NormedSpace.exp ((-β) • T) (finiteAnalyticBasis c₀) c₀ = Complex.exp (-β * E) := by
    rw [exp_apply_of_eigen _ _ _ hT', Pi.smul_apply, basis_apply, if_pos rfl, smul_eq_mul,
      mul_one]
    push_cast
    ring_nf
  rw [h0, add_sub_cancel_left]
  have hsum : ∑ i ∈ ({c₀}ᶜ : Finset ι), NormedSpace.exp ((-β) • T) (finiteAnalyticBasis i) i =
      ∑ i ∈ ({c₀}ᶜ : Finset ι), NormedSpace.exp ((-β) • W) (finiteAnalyticBasis i) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≠ c₀ := by simpa using hi
    exact exp_apply_eq_of_rows _ _ c₀ _ hW' hrow' _ i hi'
  rw [hsum]
  have hterm : ∀ i, ‖NormedSpace.exp ((-β) • W) (finiteAnalyticBasis i) i‖ ≤
      ‖NormedSpace.exp ((-β) • W)‖ := by
    intro i
    refine (norm_le_pi_norm _ i).trans ?_
    refine ((NormedSpace.exp ((-β) • W)).le_opNorm _).trans ?_
    calc ‖NormedSpace.exp ((-β) • W)‖ * ‖finiteAnalyticBasis i‖
        ≤ ‖NormedSpace.exp ((-β) • W)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_basis_le i) (norm_nonneg _)
      _ = _ := mul_one _
  calc ‖∑ i ∈ ({c₀}ᶜ : Finset ι), NormedSpace.exp ((-β) • W) (finiteAnalyticBasis i) i‖
      ≤ ∑ i ∈ ({c₀}ᶜ : Finset ι), ‖NormedSpace.exp ((-β) • W)‖ :=
        norm_sum_le_of_le _ fun i _ => hterm i
    _ ≤ ∑ _i : ι, ‖NormedSpace.exp ((-β) • W)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => norm_nonneg _
    _ = (Fintype.card ι : ℝ) * ‖NormedSpace.exp ((-β) • W)‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Similarity invariance of the trace of an exponential. -/
private lemma trace_exp_conj (H S S' : FiniteContinuousOperator ι) (hSS : S * S' = 1)
    (hS'S : S' * S = 1) (β : ℝ) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • (S' * H * S))) =
      ContinuousLinearMap.finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • H)) := by
  let u : (FiniteContinuousOperator ι)ˣ := ⟨S, S', hSS, hS'S⟩
  have h : (-β) • (S' * H * S) = (↑u⁻¹ : FiniteContinuousOperator ι) * ((-β) • H) * ↑u := by
    show (-β) • (S' * H * S) = S' * ((-β) • H) * S
    ext v i
    change ((-β) • (S' (H (S v)))) i = (S' ((-β) • H (S v))) i
    rw [ContinuousLinearMap.map_smul_of_tower]
  let +nondep : NormedAlgebra ℚ (FiniteContinuousOperator ι) := .restrictScalars ℚ ℂ _
  rw [h, NormedSpace.exp_units_conj',
    ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm, ← mul_assoc]
  simp [u, hSS]

end Operators

section GroundBranch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trial ground vector `e_{c₀} + x`. -/
private def gsVec (c₀ : ι) (x : ι → ℂ) : ι → ℂ := x + Pi.single c₀ 1

/-- The action of the interaction matrix `Vm` on a vector. -/
private def gsApplyV (Vm : ι → ι → ℂ) (y : ι → ℂ) (i : ι) : ℂ := ∑ j, Vm i j * y j

/-- The Rayleigh-type energy `e_{c₀} + λ (V(e_{c₀} + x))_{c₀}`. -/
private def gsEnergy (energy : ι → ℝ) (Vm : ι → ι → ℂ) (c₀ : ι) (lam : ℂ) (x : ι → ℂ) : ℂ :=
  energy c₀ + lam * gsApplyV Vm (gsVec c₀ x) c₀

/-- The fixed-point map whose fixed point gives the perturbed ground vector. -/
private def gsMap (energy : ι → ℝ) (Vm : ι → ι → ℂ) (c₀ : ι) (lam : ℂ) (x : ι → ℂ) :
    ι → ℂ :=
  fun i => if i = c₀ then 0 else
    lam * gsApplyV Vm (gsVec c₀ x) i / (gsEnergy energy Vm c₀ lam x - energy i)

private def InDom (c₀ : ι) (x : ι → ℂ) : Prop := x c₀ = 0 ∧ ‖x‖ ≤ 1

private lemma gsVec_apply_self (c₀ : ι) (x : ι → ℂ) : gsVec c₀ x c₀ = x c₀ + 1 := by
  simp [gsVec]

private lemma gsVec_apply_ne {c₀ i : ι} (x : ι → ℂ) (hi : i ≠ c₀) : gsVec c₀ x i = x i := by
  simp [gsVec, Pi.single_apply, hi]

private lemma gsVec_sub (c₀ : ι) (x y : ι → ℂ) : gsVec c₀ x - gsVec c₀ y = x - y := by
  simp [gsVec]

private lemma norm_gsVec_le {c₀ : ι} {x : ι → ℂ} (hx : InDom c₀ x) : ‖gsVec c₀ x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases hi : i = c₀
  · subst hi; simp [gsVec_apply_self, hx.1]
  · rw [gsVec_apply_ne x hi]; exact (norm_le_pi_norm x i).trans hx.2

private lemma norm_applyV_le {Vm : ι → ι → ℂ} {v : ℝ} (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v)
    (y : ι → ℂ) (i : ι) : ‖gsApplyV Vm y i‖ ≤ v * ‖y‖ := by
  unfold gsApplyV
  calc ‖∑ j, Vm i j * y j‖ ≤ ∑ j, ‖Vm i j‖ * ‖y‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]; gcongr; exact norm_le_pi_norm y j
    _ = (∑ j, ‖Vm i j‖) * ‖y‖ := by rw [Finset.sum_mul]
    _ ≤ v * ‖y‖ := by gcongr; exact hv i

private lemma applyV_sub (Vm : ι → ι → ℂ) (y z : ι → ℂ) (i : ι) :
    gsApplyV Vm y i - gsApplyV Vm z i = gsApplyV Vm (y - z) i := by
  simp [gsApplyV, ← Finset.sum_sub_distrib, mul_sub]

private lemma nonneg_of_rowSum {Vm : ι → ι → ℂ} {v : ℝ} (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v) (c₀ : ι) :
    0 ≤ v := (Finset.sum_nonneg fun j _ => norm_nonneg _).trans (hv c₀)

private lemma norm_gsApplyV_le_of_mem {Vm : ι → ι → ℂ} {v : ℝ} (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v)
    {c₀ : ι} {x : ι → ℂ} (hx : InDom c₀ x) (i : ι) : ‖gsApplyV Vm (gsVec c₀ x) i‖ ≤ v :=
  (norm_applyV_le hv _ i).trans
    (mul_le_of_le_one_right (nonneg_of_rowSum hv c₀) (norm_gsVec_le hx))

private lemma norm_gsEnergy_sub_le {energy : ι → ℝ} {Vm : ι → ι → ℂ} {v : ℝ}
    (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v) {c₀ : ι} {lam : ℂ} {x : ι → ℂ} (hx : InDom c₀ x) :
    ‖gsEnergy energy Vm c₀ lam x - energy c₀‖ ≤ ‖lam‖ * v := by
  rw [gsEnergy, add_sub_cancel_left, norm_mul]
  gcongr
  exact norm_gsApplyV_le_of_mem hv hx c₀

private lemma half_le_norm_denom {energy : ι → ℝ} {Vm : ι → ι → ℂ} {c₀ : ι} {Δ v : ℝ}
    (hgap : ∀ i, i ≠ c₀ → energy c₀ + Δ ≤ energy i) (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v)
    {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) {x : ι → ℂ} (hx : InDom c₀ x) {i : ι} (hi : i ≠ c₀) :
    Δ / 2 ≤ ‖gsEnergy energy Vm c₀ lam x - energy i‖ := by
  have hE := norm_gsEnergy_sub_le (energy := energy) (lam := lam) hv hx
  have hgi := hgap i hi
  have h1 : ((energy i - energy c₀ : ℝ) : ℂ) =
      (gsEnergy energy Vm c₀ lam x - energy c₀) - (gsEnergy energy Vm c₀ lam x - energy i) := by
    push_cast; ring
  have hΔ0 : 0 ≤ Δ := by
    have := mul_nonneg (norm_nonneg lam) (nonneg_of_rowSum hv c₀)
    linarith
  have h2 : ‖((energy i - energy c₀ : ℝ) : ℂ)‖ = energy i - energy c₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 := norm_sub_le (gsEnergy energy Vm c₀ lam x - energy c₀)
    (gsEnergy energy Vm c₀ lam x - energy i)
  rw [← h1, h2] at h3
  linarith

private lemma gsMap_apply_self (energy : ι → ℝ) (Vm : ι → ι → ℂ) (c₀ : ι) (lam : ℂ)
    (x : ι → ℂ) : gsMap energy Vm c₀ lam x c₀ = 0 := by
  simp [gsMap]

private lemma norm_gsMap_le {energy : ι → ℝ} {Vm : ι → ι → ℂ} {c₀ : ι} {Δ v : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ i, i ≠ c₀ → energy c₀ + Δ ≤ energy i)
    (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v) {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) {x : ι → ℂ}
    (hx : InDom c₀ x) : ‖gsMap energy Vm c₀ lam x‖ ≤ 1 / 4 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  by_cases hi : i = c₀
  · simp [gsMap, hi]
  · have hd := half_le_norm_denom hgap hv hlam hx hi
    have ha := norm_gsApplyV_le_of_mem hv hx i
    simp only [gsMap, if_neg hi, norm_div, norm_mul]
    rw [div_le_iff₀ (by linarith)]
    calc ‖lam‖ * ‖gsApplyV Vm (gsVec c₀ x) i‖ ≤ ‖lam‖ * v := by gcongr
      _ ≤ Δ / 8 := hlam
      _ ≤ 1 / 4 * ‖gsEnergy energy Vm c₀ lam x - energy i‖ := by linarith

private lemma norm_gsMap_sub_le {energy : ι → ℝ} {Vm : ι → ι → ℂ} {c₀ : ι} {Δ v : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ i, i ≠ c₀ → energy c₀ + Δ ≤ energy i)
    (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v) {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) {x y : ι → ℂ}
    (hx : InDom c₀ x) (hy : InDom c₀ y) :
    ‖gsMap energy Vm c₀ lam x - gsMap energy Vm c₀ lam y‖ ≤ 1 / 2 * ‖x - y‖ := by
  have hv0 := nonneg_of_rowSum hv c₀
  have hD : 0 ≤ ‖x - y‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases hi : i = c₀
  · simp only [Pi.sub_apply, hi, gsMap_apply_self, sub_zero, norm_zero]; positivity
  · set ax := gsApplyV Vm (gsVec c₀ x) i with hax
    set ay := gsApplyV Vm (gsVec c₀ y) i with hay
    set bx := gsEnergy energy Vm c₀ lam x - energy i with hbx
    set bY := gsEnergy energy Vm c₀ lam y - energy i with hbY
    have hbxn := half_le_norm_denom hgap hv hlam hx hi
    have hbyn := half_le_norm_denom hgap hv hlam hy hi
    rw [← hbx] at hbxn
    rw [← hbY] at hbyn
    have hbx0 : bx ≠ 0 := by
      intro h; rw [h, norm_zero] at hbxn; linarith
    have hby0 : bY ≠ 0 := by
      intro h; rw [h, norm_zero] at hbyn; linarith
    have hdiffb : bY - bx = lam * gsApplyV Vm (y - x) c₀ := by
      have h := applyV_sub Vm (gsVec c₀ y) (gsVec c₀ x) c₀
      rw [gsVec_sub] at h
      simp only [hbY, hbx, gsEnergy]
      linear_combination lam * h
    have hdiffa : ax - ay = gsApplyV Vm (x - y) i := by
      rw [hax, hay, applyV_sub, gsVec_sub]
    have hid : (gsMap energy Vm c₀ lam x - gsMap energy Vm c₀ lam y) i =
        lam * (ax - ay) / bx + lam * ay * (bY - bx) / (bx * bY) := by
      simp only [Pi.sub_apply, gsMap, if_neg hi]
      rw [← hax, ← hay, ← hbx, ← hbY]
      field_simp
      ring
    rw [hid]
    have ht : ‖lam‖ * v ≤ Δ / 8 := hlam
    have h1 : ‖lam * (ax - ay) / bx‖ ≤ 1 / 4 * ‖x - y‖ := by
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
      calc ‖lam‖ * ‖ax - ay‖ ≤ ‖lam‖ * (v * ‖x - y‖) := by
            gcongr; rw [hdiffa]; exact norm_applyV_le hv _ _
        _ = (‖lam‖ * v) * ‖x - y‖ := by ring
        _ ≤ (Δ / 8) * ‖x - y‖ := by gcongr
        _ ≤ 1 / 4 * ‖x - y‖ * ‖bx‖ := by nlinarith
    have h2 : ‖lam * ay * (bY - bx) / (bx * bY)‖ ≤ 1 / 16 * ‖x - y‖ := by
      have hprod : Δ / 2 * (Δ / 2) ≤ ‖bx‖ * ‖bY‖ :=
        mul_le_mul hbxn hbyn (by linarith) (norm_nonneg _)
      rw [norm_div, norm_mul, norm_mul, norm_mul, div_le_iff₀ (by nlinarith)]
      have hay' : ‖ay‖ ≤ v := norm_gsApplyV_le_of_mem hv hy i
      have hb' : ‖bY - bx‖ ≤ ‖lam‖ * (v * ‖x - y‖) := by
        rw [hdiffb, norm_mul]
        gcongr
        rw [norm_sub_rev x y]
        exact norm_applyV_le hv (y - x) c₀
      calc ‖lam‖ * ‖ay‖ * ‖bY - bx‖ ≤ ‖lam‖ * v * (‖lam‖ * (v * ‖x - y‖)) := by
            gcongr
        _ = (‖lam‖ * v) * ((‖lam‖ * v) * ‖x - y‖) := by ring
        _ ≤ (Δ / 8) * ((Δ / 8) * ‖x - y‖) := by
            apply mul_le_mul ht (mul_le_mul_of_nonneg_right ht hD) (by positivity) (by positivity)
        _ = 1 / 16 * ‖x - y‖ * (Δ / 2 * (Δ / 2)) := by ring
        _ ≤ 1 / 16 * ‖x - y‖ * (‖bx‖ * ‖bY‖) := by gcongr
    calc ‖lam * (ax - ay) / bx + lam * ay * (bY - bx) / (bx * bY)‖
        ≤ ‖lam * (ax - ay) / bx‖ + ‖lam * ay * (bY - bx) / (bx * bY)‖ := norm_add_le _ _
      _ ≤ 1 / 4 * ‖x - y‖ + 1 / 16 * ‖x - y‖ := add_le_add h1 h2
      _ ≤ 1 / 2 * ‖x - y‖ := by nlinarith

/-- The iterates of the fixed-point map, starting from `0`. -/
private def gsIter (energy : ι → ℝ) (Vm : ι → ι → ℂ) (c₀ : ι) (lam : ℂ) (k : ℕ) : ι → ℂ :=
  (gsMap energy Vm c₀ lam)^[k] 0

private lemma gsIter_succ (energy : ι → ℝ) (Vm : ι → ι → ℂ) (c₀ : ι) (lam : ℂ) (k : ℕ) :
    gsIter energy Vm c₀ lam (k + 1) = gsMap energy Vm c₀ lam (gsIter energy Vm c₀ lam k) :=
  Function.iterate_succ_apply' _ _ _

private lemma inDom_zero (c₀ : ι) : InDom c₀ (0 : ι → ℂ) := ⟨rfl, by simp⟩

section Iteration

variable {energy : ι → ℝ} {Vm : ι → ι → ℂ} {c₀ : ι} {Δ v : ℝ}
  (hΔ : 0 < Δ) (hgap : ∀ i, i ≠ c₀ → energy c₀ + Δ ≤ energy i)
  (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v)
include hΔ hgap hv

private lemma gsIter_mem {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) (k : ℕ) :
    InDom c₀ (gsIter energy Vm c₀ lam k) := by
  induction k with
  | zero => exact inDom_zero c₀
  | succ k ih =>
    rw [gsIter_succ]
    exact ⟨gsMap_apply_self _ _ _ _ _,
      (norm_gsMap_le hΔ hgap hv hlam ih).trans (by norm_num)⟩

private lemma gsIter_step {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) (k : ℕ) :
    ‖gsIter energy Vm c₀ lam (k + 1) - gsIter energy Vm c₀ lam k‖ ≤ 1 / 4 * (1 / 2) ^ k := by
  induction k with
  | zero =>
    rw [gsIter_succ]
    have h0 : gsIter energy Vm c₀ lam 0 = 0 := rfl
    rw [h0, sub_zero, pow_zero, mul_one]
    exact norm_gsMap_le hΔ hgap hv hlam (inDom_zero c₀)
  | succ k ih =>
    have e1 := gsIter_succ energy Vm c₀ lam (k + 1)
    have e2 := gsIter_succ energy Vm c₀ lam k
    calc ‖gsIter energy Vm c₀ lam (k + 1 + 1) - gsIter energy Vm c₀ lam (k + 1)‖
        = ‖gsMap energy Vm c₀ lam (gsIter energy Vm c₀ lam (k + 1)) -
          gsMap energy Vm c₀ lam (gsIter energy Vm c₀ lam k)‖ := by rw [e1, ← e2]
      _ ≤ 1 / 2 * ‖gsIter energy Vm c₀ lam (k + 1) - gsIter energy Vm c₀ lam k‖ :=
          norm_gsMap_sub_le hΔ hgap hv hlam (gsIter_mem hΔ hgap hv hlam _)
            (gsIter_mem hΔ hgap hv hlam _)
      _ ≤ 1 / 2 * (1 / 4 * (1 / 2) ^ k) := by gcongr
      _ = 1 / 4 * (1 / 2) ^ (k + 1) := by ring

private lemma gsIter_dist {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) (k : ℕ) :
    dist (gsIter energy Vm c₀ lam k) (gsIter energy Vm c₀ lam (k + 1)) ≤ 1 / 4 * (1 / 2) ^ k := by
  rw [dist_eq_norm, norm_sub_rev]; exact gsIter_step hΔ hgap hv hlam k

end Iteration

/-- The perturbed ground vector minus `e_{c₀}`: the limit of the iterates. -/
private def gsLimit (energy : ι → ℝ) (Vm : ι → ι → ℂ) (c₀ : ι) (lam : ℂ) : ι → ℂ :=
  limUnder atTop (gsIter energy Vm c₀ lam)

section Limit

variable {energy : ι → ℝ} {Vm : ι → ι → ℂ} {c₀ : ι} {Δ v : ℝ}
  (hΔ : 0 < Δ) (hgap : ∀ i, i ≠ c₀ → energy c₀ + Δ ≤ energy i)
  (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v)
include hΔ hgap hv

private lemma tendsto_gsIter {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) :
    Tendsto (gsIter energy Vm c₀ lam) atTop (𝓝 (gsLimit energy Vm c₀ lam)) :=
  (cauchySeq_of_le_geometric (1 / 2) (1 / 4) (by norm_num)
    (gsIter_dist hΔ hgap hv hlam)).tendsto_limUnder

private lemma dist_gsIter_le {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) (k : ℕ) :
    dist (gsIter energy Vm c₀ lam k) (gsLimit energy Vm c₀ lam) ≤ (1 / 2) ^ (k + 1) := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2) (1 / 4) (by norm_num)
    (gsIter_dist hΔ hgap hv hlam) (tendsto_gsIter hΔ hgap hv hlam) k
  calc _ ≤ 1 / 4 * (1 / 2) ^ k / (1 - 1 / 2) := h
    _ = (1 / 2) ^ (k + 1) := by ring

private lemma gsLimit_mem {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) :
    InDom c₀ (gsLimit energy Vm c₀ lam) := by
  have ht := tendsto_gsIter hΔ hgap hv hlam
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun k => gsIter energy Vm c₀ lam k c₀) atTop
        (𝓝 (gsLimit energy Vm c₀ lam c₀)) := ((continuous_apply c₀).tendsto _).comp ht
    have h2 : (fun k => gsIter energy Vm c₀ lam k c₀) = fun _ => 0 :=
      funext fun k => (gsIter_mem hΔ hgap hv hlam k).1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact le_of_tendsto ((continuous_norm.tendsto _).comp ht)
      (Eventually.of_forall fun k => (gsIter_mem hΔ hgap hv hlam k).2)

private lemma gsLimit_fixed {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) :
    gsMap energy Vm c₀ lam (gsLimit energy Vm c₀ lam) = gsLimit energy Vm c₀ lam := by
  have ht := tendsto_gsIter hΔ hgap hv hlam
  have h1 : Tendsto (fun k => gsIter energy Vm c₀ lam (k + 1)) atTop
      (𝓝 (gsLimit energy Vm c₀ lam)) := (tendsto_add_atTop_iff_nat 1).2 ht
  have h2 : Tendsto (fun k => gsIter energy Vm c₀ lam (k + 1)) atTop
      (𝓝 (gsMap energy Vm c₀ lam (gsLimit energy Vm c₀ lam))) := by
    simp_rw [gsIter_succ]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _)
      (fun k => norm_gsMap_sub_le hΔ hgap hv hlam (gsIter_mem hΔ hgap hv hlam k)
        (gsLimit_mem hΔ hgap hv hlam)) ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 ht).const_mul (1 / 2)
    simpa using this
  exact tendsto_nhds_unique h2 h1

/-- The fixed point is an eigenvector of `H = diag(energy) + λ Vm`. -/
private lemma gsLimit_eigen {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8) (H : FiniteContinuousOperator ι)
    (hH : ∀ y i, H y i = energy i * y i + lam * gsApplyV Vm y i) :
    H (gsVec c₀ (gsLimit energy Vm c₀ lam)) =
      gsEnergy energy Vm c₀ lam (gsLimit energy Vm c₀ lam) •
        gsVec c₀ (gsLimit energy Vm c₀ lam) := by
  have hfix := gsLimit_fixed hΔ hgap hv hlam
  have hmem := gsLimit_mem hΔ hgap hv hlam
  set x := gsLimit energy Vm c₀ lam with hxdef
  funext i
  rw [hH, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = c₀
  · subst hi
    rw [gsVec_apply_self, hmem.1, gsEnergy]
    ring
  · have hd := half_le_norm_denom hgap hv hlam hmem hi
    have hb0 : gsEnergy energy Vm c₀ lam x - energy i ≠ 0 := by
      intro h; rw [h, norm_zero] at hd; linarith
    have hxi : x i = lam * gsApplyV Vm (gsVec c₀ x) i / (gsEnergy energy Vm c₀ lam x - energy i) := by
      conv_lhs => rw [← hfix]
      simp only [gsMap, if_neg hi]
    rw [gsVec_apply_ne x hi, hxi]
    field_simp
    ring

private lemma differentiableOn_gsIter {r : ℝ} (hrv : r * v ≤ Δ / 8) (k : ℕ) :
    DifferentiableOn ℂ (fun lam => gsIter energy Vm c₀ lam k) (Metric.ball 0 r) := by
  have hv0 := nonneg_of_rowSum hv c₀
  have hlamB : ∀ lam ∈ Metric.ball (0 : ℂ) r, ‖lam‖ * v ≤ Δ / 8 := by
    intro lam hlam
    rw [mem_ball_zero_iff] at hlam
    exact (mul_le_mul_of_nonneg_right hlam.le hv0).trans hrv
  induction k with
  | zero => exact differentiableOn_const _
  | succ k ih =>
    simp only [gsIter_succ]
    rw [differentiableOn_pi]
    intro i
    by_cases hi : i = c₀
    · simp only [gsMap, if_pos hi]; exact differentiableOn_const _
    · simp only [gsMap, if_neg hi]
      have hcoord : ∀ j, DifferentiableOn ℂ (fun lam => gsIter energy Vm c₀ lam k j)
          (Metric.ball 0 r) := fun j => (differentiableOn_pi.1 ih) j
      have happ : ∀ l, DifferentiableOn ℂ
          (fun lam => gsApplyV Vm (gsVec c₀ (gsIter energy Vm c₀ lam k)) l) (Metric.ball 0 r) := by
        intro l
        simp only [gsApplyV, gsVec, Pi.add_apply]
        exact DifferentiableOn.fun_sum fun j _ =>
          (differentiableOn_const _).mul ((hcoord j).add (differentiableOn_const _))
      refine (differentiableOn_id.mul (happ i)).div ?_ ?_
      · simp only [gsEnergy]
        exact ((differentiableOn_const _).add (differentiableOn_id.mul (happ c₀))).sub
          (differentiableOn_const _)
      · intro lam hlam h0
        have := half_le_norm_denom hgap hv (hlamB lam hlam)
          (gsIter_mem hΔ hgap hv (hlamB lam hlam) k) hi
        rw [h0, norm_zero] at this
        linarith

private lemma differentiableOn_gsLimit {r : ℝ} (hrv : r * v ≤ Δ / 8) :
    DifferentiableOn ℂ (fun lam => gsLimit energy Vm c₀ lam) (Metric.ball 0 r) := by
  have hv0 := nonneg_of_rowSum hv c₀
  have hlamB : ∀ lam ∈ Metric.ball (0 : ℂ) r, ‖lam‖ * v ≤ Δ / 8 := by
    intro lam hlam
    rw [mem_ball_zero_iff] at hlam
    exact (mul_le_mul_of_nonneg_right hlam.le hv0).trans hrv
  have hunif : TendstoUniformlyOn (fun k lam => gsIter energy Vm c₀ lam k)
      (fun lam => gsLimit energy Vm c₀ lam) atTop (Metric.ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk
    intro lam hlam
    rw [dist_comm]
    calc dist (gsIter energy Vm c₀ lam k) (gsLimit energy Vm c₀ lam) ≤ (1 / 2) ^ (k + 1) :=
          dist_gsIter_le hΔ hgap hv (hlamB lam hlam) k
      _ ≤ (1 / 2) ^ k := by
          rw [pow_succ]
          have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k
          linarith
      _ < ε := hk
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun k => differentiableOn_gsIter hΔ hgap hv hrv k) Metric.isOpen_ball

end Limit

/-- The rank-one operator `v ↦ v_{c₀} • x`. -/
private def rankOne (c₀ : ι) (x : ι → ℂ) : FiniteContinuousOperator ι :=
  (ContinuousLinearMap.proj c₀ : (ι → ℂ) →L[ℂ] ℂ).smulRight x

private lemma rankOne_apply (c₀ : ι) (x v : ι → ℂ) : rankOne c₀ x v = v c₀ • x := rfl

private lemma norm_entry_le (a lam b₁ b₂ w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖a - lam * b₁ + lam * b₂ * w‖ ≤ ‖a‖ + ‖lam‖ * ‖b₁‖ + ‖lam‖ * ‖b₂‖ := by
  calc ‖a - lam * b₁ + lam * b₂ * w‖ ≤ ‖a - lam * b₁‖ + ‖lam * b₂ * w‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖lam * b₁‖ + ‖lam * b₂ * w‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖a‖ + ‖lam‖ * ‖b₁‖ + ‖lam‖ * ‖b₂‖ := by
        rw [norm_mul, norm_mul, norm_mul]
        linarith [mul_le_of_le_one_right (mul_nonneg (norm_nonneg lam) (norm_nonneg b₂)) hw]

/-- **Gap estimate.** For `‖λ‖‖V‖ ≤ Δ/8` the trace `Tr e^{−βH(λ)}` differs from
`e^{−βE(λ)}` (with `E(λ)` the perturbed ground eigenvalue) by at most
`N e^{−β(e₀ + Δ − 2‖λ‖‖V‖)}`. -/
private lemma norm_trace_exp_sub_le_gap {energy : ι → ℝ} {Vm : ι → ι → ℂ} {c₀ : ι} {Δ v : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ i, i ≠ c₀ → energy c₀ + Δ ≤ energy i)
    (hv : ∀ i, ∑ j, ‖Vm i j‖ ≤ v) {lam : ℂ} (hlam : ‖lam‖ * v ≤ Δ / 8)
    (H : FiniteContinuousOperator ι)
    (hH : ∀ y i, H y i = energy i * y i + lam * gsApplyV Vm y i) {β : ℝ} (hβ : 0 ≤ β) :
    ‖ContinuousLinearMap.finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • H)) -
        Complex.exp (-β * gsEnergy energy Vm c₀ lam (gsLimit energy Vm c₀ lam))‖ ≤
      (Fintype.card ι : ℝ) * Real.exp (-β * (energy c₀ + Δ - 2 * (‖lam‖ * v))) := by
  have hv0 := nonneg_of_rowSum hv c₀
  have hmem := gsLimit_mem hΔ hgap hv hlam
  have hEig := gsLimit_eigen hΔ hgap hv hlam H hH
  set x := gsLimit energy Vm c₀ lam with hxdef
  set E := gsEnergy energy Vm c₀ lam x with hEdef
  set S : FiniteContinuousOperator ι := 1 + rankOne c₀ x with hSdef
  set S' : FiniteContinuousOperator ι := 1 - rankOne c₀ x with hS'def
  have hSS : S * S' = 1 := by
    ext v i
    simp [hSdef, hS'def, rankOne_apply, hmem.1]
  have hS'S : S' * S = 1 := by
    ext v i
    simp [hSdef, hS'def, rankOne_apply, hmem.1]
  have hSe : S (finiteAnalyticBasis c₀) = gsVec c₀ x := by
    funext i
    by_cases hi : i = c₀
    · subst hi; simp [hSdef, rankOne_apply, gsVec, basis_apply, hmem.1]
    · simp [hSdef, rankOne_apply, gsVec, basis_apply, hi]
  set T : FiniteContinuousOperator ι := S' * H * S with hTdef
  have hT : T (finiteAnalyticBasis c₀) = E • finiteAnalyticBasis c₀ := by
    show S' (H (S (finiteAnalyticBasis c₀))) = _
    rw [hSe, hEig]
    funext i
    by_cases hi : i = c₀
    · subst hi; simp [hS'def, rankOne_apply, gsVec, basis_apply, hmem.1]
    · simp [hS'def, rankOne_apply, gsVec, basis_apply, hi, hmem.1]
  have hHcol : ∀ j l, H (finiteAnalyticBasis j) l =
      (if l = j then (energy l : ℂ) else 0) + lam * Vm l j := by
    intro j l
    rw [hH]
    simp [gsApplyV, basis_apply]
  have hTentry : ∀ i j, i ≠ c₀ → j ≠ c₀ → T (finiteAnalyticBasis j) i =
      (if i = j then (energy i : ℂ) else 0) + lam * Vm i j - lam * Vm c₀ j * x i := by
    intro i j hi hj
    have hSj : S (finiteAnalyticBasis j) = finiteAnalyticBasis j := by
      funext l
      simp [hSdef, rankOne_apply, basis_apply, Ne.symm hj]
    show S' (H (S (finiteAnalyticBasis j))) i = _
    rw [hSj]
    simp only [hS'def, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      rankOne_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hHcol]
    simp [Ne.symm hj]
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨c₀, Finset.mem_univ _⟩
  set d : ℝ := energy c₀ + Δ with hd
  set c : ℝ := max d (Finset.univ.sup' hne energy) with hc
  have hcd : d ≤ c := le_max_left _ _
  have hce : ∀ i, energy i ≤ c := fun i =>
    (Finset.le_sup' energy (Finset.mem_univ i)).trans (le_max_right _ _)
  set W : FiniteContinuousOperator ι :=
    T - ((ContinuousLinearMap.proj c₀ : (ι → ℂ) →L[ℂ] ℂ).comp T).smulRight
      (finiteAnalyticBasis c₀) + (d : ℂ) • rankOne c₀ (finiteAnalyticBasis c₀) with hWdef
  have hrow : ∀ y i, i ≠ c₀ → T y i = W y i := by
    intro y i hi
    simp [hWdef, rankOne_apply, basis_apply, hi]
  have hW : W (finiteAnalyticBasis c₀) = (d : ℂ) • finiteAnalyticBasis c₀ := by
    funext i
    by_cases hi : i = c₀
    · subst hi; simp [hWdef, rankOne_apply, basis_apply, hT]
    · simp [hWdef, rankOne_apply, basis_apply, hi, hT]
  have hWnorm : ‖(c : ℂ) • (1 : FiniteContinuousOperator ι) - W‖ ≤ c - d + 2 * (‖lam‖ * v) := by
    refine opNorm_le_of_rowSum _ (by nlinarith [mul_nonneg (norm_nonneg lam) hv0]) fun i => ?_
    by_cases hi : i = c₀
    · subst hi
      have hentry : ∀ j, ((c : ℂ) • (1 : FiniteContinuousOperator ι) - W)
          (finiteAnalyticBasis j) i = ((c - d : ℝ) : ℂ) * finiteAnalyticBasis j i := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [hWdef, rankOne_apply, basis_apply]
        · simp [hWdef, rankOne_apply, basis_apply, hij]
      simp_rw [hentry, norm_mul, basis_apply]
      simp only [apply_ite norm, norm_one, norm_zero, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (norm_nonneg lam) hv0]
    · have hxi : ‖x i‖ ≤ 1 := (norm_le_pi_norm x i).trans hmem.2
      have hbound : ∀ j, ‖((c : ℂ) • (1 : FiniteContinuousOperator ι) - W)
          (finiteAnalyticBasis j) i‖ ≤
          (if i = j then c - energy i else 0) + ‖lam‖ * ‖Vm i j‖ + ‖lam‖ * ‖Vm c₀ j‖ := by
        intro j
        have hci := hce i
        have hpos : 0 ≤ (if i = j then c - energy i else 0) := by split_ifs <;> linarith
        have he : ((c : ℂ) • (1 : FiniteContinuousOperator ι) - W) (finiteAnalyticBasis j) i =
            (c : ℂ) * finiteAnalyticBasis j i - T (finiteAnalyticBasis j) i := by
          rw [hrow _ i hi]
          simp
        rw [he]
        by_cases hj : j = c₀
        · subst hj
          rw [hT]
          simp only [Pi.smul_apply, smul_eq_mul, basis_apply, if_neg hi, mul_zero, sub_zero,
            norm_zero]
          positivity
        · rw [hTentry i j hi hj, basis_apply]
          have hform : (c : ℂ) * (if i = j then 1 else 0) -
              ((if i = j then (energy i : ℂ) else 0) + lam * Vm i j - lam * Vm c₀ j * x i) =
              (if i = j then ((c - energy i : ℝ) : ℂ) else 0) - lam * Vm i j +
                lam * Vm c₀ j * x i := by
            split_ifs <;> push_cast <;> ring
          rw [hform]
          refine (norm_entry_le _ _ _ _ _ hxi).trans (le_of_eq ?_)
          congr 2
          split_ifs
          · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          · simp
      calc ∑ j, ‖((c : ℂ) • (1 : FiniteContinuousOperator ι) - W) (finiteAnalyticBasis j) i‖
          ≤ ∑ j, ((if i = j then c - energy i else 0) + ‖lam‖ * ‖Vm i j‖ +
              ‖lam‖ * ‖Vm c₀ j‖) := Finset.sum_le_sum fun j _ => hbound j
        _ = (c - energy i) + ‖lam‖ * ∑ j, ‖Vm i j‖ + ‖lam‖ * ∑ j, ‖Vm c₀ j‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
              if_pos (Finset.mem_univ _), Finset.mul_sum, Finset.mul_sum]
        _ ≤ (c - d) + ‖lam‖ * v + ‖lam‖ * v := by
            have hgi := hgap i hi
            have h1 := mul_le_mul_of_nonneg_left (hv i) (norm_nonneg lam)
            have h2 := mul_le_mul_of_nonneg_left (hv c₀) (norm_nonneg lam)
            linarith
        _ = c - d + 2 * (‖lam‖ * v) := by ring
  rw [← trace_exp_conj H S S' hSS hS'S β]
  refine (norm_trace_exp_sub_le T W c₀ E (d : ℂ) β hT hW hrow).trans ?_
  gcongr
  exact norm_exp_neg_smul_le W hβ hWnorm

end GroundBranch

section Assembly

variable {Config : Type*} [Fintype Config] [DecidableEq Config]

private lemma hamiltonian_apply (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) (y : Config → ℂ)
    (i : Config) :
    continuousInteractingHamiltonian energy V lam y i =
      energy i * y i + lam * gsApplyV (matrixCoeff V) y i := by
  rw [op_apply_eq_sum]
  simp_rw [continuousInteractingHamiltonian_basis_apply, mul_add, Finset.sum_add_distrib,
    gsApplyV, Finset.mul_sum]
  congr 1
  · simp [mul_comm]
  · exact Finset.sum_congr rfl fun j _ => by ring

private lemma differentiable_analyticDysonPartitionFunction (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    Differentiable ℂ (analyticDysonPartitionFunction energy β V) := by
  intro z
  have hinner : Differentiable ℂ
      (fun w : ℂ => (-β) • continuousInteractingHamiltonian energy V w) := by
    unfold continuousInteractingHamiltonian
    fun_prop
  unfold analyticDysonPartitionFunction
  exact (ContinuousLinearMap.finiteDimensionalOperatorTrace).differentiableAt.comp z
    ((NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (hinner z))

private lemma normalized_eq_div (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (z : ℂ) :
    normalizedAnalyticDysonPartitionFunction energy β V z =
      analyticDysonPartitionFunction energy β V z / analyticDysonPartitionFunction energy β V 0 := by
  have hconstant : analyticDysonPartitionFunction energy β V 0 =
      PowerSeries.constantCoeff (dysonTraceSeries energy β V) := by
    rw [analyticDysonPartitionFunction_zero energy β V, constantCoeff_dysonTraceSeries]
    exact coe_eigenbasisPartitionFunction_eq_sum_boltzmannWeight energy β
  change (PowerSeries.constantCoeff (dysonTraceSeries energy β V))⁻¹ *
    analyticDysonPartitionFunction energy β V z = _
  rw [← hconstant, div_eq_inv_mul]

private lemma one_add_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 + w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have := Complex.abs_re_le_norm w
  rw [Complex.add_re, Complex.one_re]
  have := neg_abs_le w.re
  linarith

private lemma re_neg_inv_mul (β : ℝ) (w : ℂ) : (-(β : ℂ)⁻¹ * w).re = -β⁻¹ * w.re := by
  rw [show -(β : ℂ)⁻¹ = ((-β⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]

private lemma im_neg_inv_mul (β : ℝ) (w : ℂ) : (-(β : ℂ)⁻¹ * w).im = -β⁻¹ * w.im := by
  rw [show -(β : ℂ)⁻¹ = ((-β⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]

/-- An eigenvalue of a Hermitian `diag(energy) + λ Vm` (real `λ`) with an eigenvector having a
nonzero component is real. -/
private lemma im_eigen_eq_zero {ι : Type*} [Fintype ι] (energy : ι → ℝ) (Vm : ι → ι → ℂ)
    (hHerm : ∀ i j, Vm i j = star (Vm j i)) (lam : ℝ) (ψ : ι → ℂ) (E : ℂ) (c₀ : ι)
    (hψ : ψ c₀ = 1)
    (heig : ∀ i, (energy i : ℂ) * ψ i + lam * gsApplyV Vm ψ i = E * ψ i) : E.im = 0 := by
  set Q := ∑ i, ∑ j, star (ψ i) * Vm i j * ψ j with hQdef
  have hQ : star Q = Q := by
    simp only [hQdef, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hHerm i j]
    ring
  have hQim : Q.im = 0 := Complex.conj_eq_iff_im.1 hQ
  have hmain : E * ∑ i, star (ψ i) * ψ i =
      ∑ i, (energy i : ℂ) * (star (ψ i) * ψ i) + (lam : ℂ) * Q := by
    rw [Finset.mul_sum, hQdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ j, star (ψ i) * Vm i j * ψ j = star (ψ i) * gsApplyV Vm ψ i := by
      simp only [gsApplyV, Finset.mul_sum, mul_assoc]
    rw [h2]
    linear_combination (-(star (ψ i))) * heig i
  have hterm : ∀ z : ℂ, (star z * z).im = 0 := fun z => by
    simp [Complex.mul_im]; ring
  have hS : (∑ i, star (ψ i) * ψ i).re = ∑ i, Complex.normSq (ψ i) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.normSq_apply]
  have hSim : (∑ i, star (ψ i) * ψ i).im = 0 := by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => hterm _
  have hRim : (∑ i, (energy i : ℂ) * (star (ψ i) * ψ i) + (lam : ℂ) * Q).im = 0 := by
    rw [Complex.add_im, Complex.im_sum, Complex.im_ofReal_mul, hQim, mul_zero, add_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [Complex.im_ofReal_mul, hterm, mul_zero]
  have hpos : 0 < ∑ i, Complex.normSq (ψ i) := by
    have h := Finset.single_le_sum (f := fun i => Complex.normSq (ψ i))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ c₀)
    simp only [hψ, map_one] at h
    linarith
  have h := congrArg Complex.im hmain
  rw [hRim, Complex.mul_im, hSim, mul_zero, zero_add, hS] at h
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · linarith

/-- **CR-07.7 · Goldstone limit on a `β`-independent disk under a spectral gap.**
Let `H₀` have a unique ground configuration `c₀` with gap `Δ > 0`, and let the row sums of
`|⟨m|V|n⟩|` be at most `v`. On the disk `|λ| < r` with `r v ≤ Δ/8` (a radius independent of `β`)
there is a holomorphic `G` with `G 0 = 0` and, for all large `β`, a holomorphic branch `L β` of
`log(Z(λ,β)/Z(0,β))` on the disk that agrees with the principal logarithm near `0`, such that
`−β⁻¹ L β → G` uniformly on the disk. For Hermitian `V` and real `λ` in the disk, `G λ` is the
ground-state shift `E₀(λ) − E₀(0)`. -/
theorem goldstone_gap_branch_tendsto (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {c₀ : Config} {Δ v r : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ c, c ≠ c₀ → energy c₀ + Δ ≤ energy c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff V m n‖ ≤ v) (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      (∀ _hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian energy V 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ)) ∧
      ∃ L : ℝ → ℂ → ℂ,
        (∀ᶠ β : ℝ in atTop, DifferentiableOn ℂ (L β) (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) r,
            Complex.exp (L β z) = normalizedAnalyticDysonPartitionFunction energy β V z) ∧
          L β =ᶠ[𝓝 0] analyticNormalizedLogPartitionFunction energy β V) ∧
        TendstoUniformlyOn (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * L β z) G atTop
          (Metric.ball 0 r) := by
  haveI : Nonempty Config := ⟨c₀⟩
  set N : ℝ := (Fintype.card Config : ℝ) with hN
  have hv0 : 0 ≤ v := nonneg_of_rowSum hV c₀
  have hball : ∀ lam ∈ Metric.ball (0 : ℂ) r, ‖lam‖ * v ≤ Δ / 8 := by
    intro lam hlam
    rw [mem_ball_zero_iff] at hlam
    exact (mul_le_mul_of_nonneg_right hlam.le hv0).trans hrv
  have hzero : ‖(0 : ℂ)‖ * v ≤ Δ / 8 := by rw [norm_zero, zero_mul]; positivity
  -- the perturbed ground eigenvalue
  set Eg : ℂ → ℂ := fun lam =>
    gsEnergy energy (matrixCoeff V) c₀ lam (gsLimit energy (matrixCoeff V) c₀ lam) with hEgdef
  have hEg0 : Eg 0 = energy c₀ := by simp [hEgdef, gsEnergy]
  have hEgdiff : DifferentiableOn ℂ Eg (Metric.ball 0 r) := by
    have hX := differentiableOn_gsLimit hΔ hgap hV hrv
    simp only [hEgdef, gsEnergy, gsApplyV, gsVec, Pi.add_apply]
    exact (differentiableOn_const _).add (differentiableOn_id.mul
      (DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul
        (((differentiableOn_pi.1 hX) j).add (differentiableOn_const _))))
  have hEgre : ∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → (Eg lam).re ≤ energy c₀ + Δ / 8 := by
    intro lam hlam
    have h := norm_gsEnergy_sub_le (energy := energy) (lam := lam) hV
      (gsLimit_mem hΔ hgap hV hlam)
    have h2 := Complex.re_le_norm (Eg lam - energy c₀)
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    simp only [hEgdef] at h2 ⊢
    linarith
  -- the partition function and the small remainder
  set Z : ℝ → ℂ → ℂ := fun β lam => analyticDysonPartitionFunction energy β V lam with hZdef
  have hZest : ∀ β : ℝ, 0 ≤ β → ∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 →
      ‖Z β lam - Complex.exp (-β * Eg lam)‖ ≤ N * Real.exp (-β * (energy c₀ + Δ - Δ / 4)) := by
    intro β hβ lam hlam
    have h := norm_trace_exp_sub_le_gap hΔ hgap hV hlam
      (continuousInteractingHamiltonian energy V lam) (hamiltonian_apply energy V lam) hβ
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _))
    nlinarith
  set u : ℝ → ℂ → ℂ := fun β lam => Z β lam * Complex.exp (β * Eg lam) - 1 with hudef
  have hu : ∀ β : ℝ, 0 ≤ β → ∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 →
      ‖u β lam‖ ≤ N * Real.exp (-(β * (5 * Δ / 8))) := by
    intro β hβ lam hlam
    have h1 : u β lam = (Z β lam - Complex.exp (-β * Eg lam)) * Complex.exp (β * Eg lam) := by
      rw [hudef, sub_mul, ← Complex.exp_add, show -(β : ℂ) * Eg lam + β * Eg lam = 0 by ring,
        Complex.exp_zero]
    rw [h1, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    calc ‖Z β lam - Complex.exp (-β * Eg lam)‖ * Real.exp (β * (Eg lam).re)
        ≤ N * Real.exp (-β * (energy c₀ + Δ - Δ / 4)) * Real.exp (β * (energy c₀ + Δ / 8)) :=
          mul_le_mul (hZest β hβ lam hlam)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hEgre lam hlam) hβ))
            (Real.exp_pos _).le (by positivity)
      _ = N * Real.exp (-(β * (5 * Δ / 8))) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hsmall : ∀ᶠ β : ℝ in atTop, N * Real.exp (-(β * (5 * Δ / 8))) ≤ 1 / 2 := by
    have h : Tendsto (fun β : ℝ => N * Real.exp (-(β * (5 * Δ / 8)))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (by positivity : (0 : ℝ) < 5 * Δ / 8))
      simpa using h1.const_mul N
    filter_upwards [h.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with β hβ
    exact hβ
  have hgood : ∀ᶠ β : ℝ in atTop, 0 < β ∧ ∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → ‖u β lam‖ ≤ 1 / 2 := by
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with β hβ hβ0
    exact ⟨hβ0, fun lam hlam => (hu β hβ0.le lam hlam).trans hβ⟩
  -- the branch of the logarithm
  set L : ℝ → ℂ → ℂ := fun β lam => -(β : ℂ) * (Eg lam - energy c₀) +
    Complex.log (1 + u β lam) - Complex.log (1 + u β 0) with hLdef
  have hL0 : ∀ β, L β 0 = 0 := by intro β; simp [hLdef, hEg0]
  have hZdiff : ∀ β, Differentiable ℂ (Z β) := fun β =>
    differentiable_analyticDysonPartitionFunction energy β V
  have hudiff : ∀ β : ℝ, DifferentiableOn ℂ (u β) (Metric.ball 0 r) := by
    intro β
    simp only [hudef]
    exact ((hZdiff β).differentiableOn.mul
      ((differentiableOn_const _).mul hEgdiff).cexp).sub (differentiableOn_const _)
  have hLdiff : ∀ β : ℝ, (∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → ‖u β lam‖ ≤ 1 / 2) →
      DifferentiableOn ℂ (L β) (Metric.ball 0 r) := by
    intro β hβ
    simp only [hLdef]
    refine (((differentiableOn_const _).mul (hEgdiff.sub (differentiableOn_const _))).add
      (((differentiableOn_const _).add (hudiff β)).clog fun lam hlam =>
        one_add_mem_slitPlane (hβ lam (hball lam hlam)))).sub (differentiableOn_const _)
  have hne : ∀ β : ℝ, (∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → ‖u β lam‖ ≤ 1 / 2) →
      ∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → 1 + u β lam ≠ 0 := by
    intro β hβ lam hlam h0
    have h := hβ lam hlam
    rw [show u β lam = -1 by linear_combination h0, norm_neg, norm_one] at h
    norm_num at h
  have hexpL : ∀ β : ℝ, (∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → ‖u β lam‖ ≤ 1 / 2) →
      ∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 →
      Complex.exp (L β lam) = normalizedAnalyticDysonPartitionFunction energy β V lam := by
    intro β hβ lam hlam
    have h1 := hne β hβ lam hlam
    have h0 := hne β hβ 0 hzero
    have hZ0 : Z β 0 ≠ 0 := by
      intro h; apply h0; simp [hudef, h]
    have hAB : Complex.exp (-(β : ℂ) * (Eg lam - energy c₀)) * Complex.exp (β * Eg lam) =
        Complex.exp (β * Eg 0) := by
      rw [← Complex.exp_add, hEg0]; congr 1; ring
    rw [normalized_eq_div, hLdef]
    simp only
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h0]
    have hu1 : 1 + u β lam = Z β lam * Complex.exp (β * Eg lam) := by simp [hudef]
    have hu0 : 1 + u β 0 = Z β 0 * Complex.exp (β * Eg 0) := by simp [hudef]
    rw [hu1, hu0]
    have hE0 : Complex.exp (β * Eg 0) ≠ 0 := Complex.exp_ne_zero _
    rw [div_eq_div_iff (mul_ne_zero hZ0 hE0) hZ0]
    simp only [hZdef]
    linear_combination (analyticDysonPartitionFunction energy β V lam *
      analyticDysonPartitionFunction energy β V 0) * hAB
  have hlocal : ∀ β : ℝ, (∀ lam : ℂ, ‖lam‖ * v ≤ Δ / 8 → ‖u β lam‖ ≤ 1 / 2) →
      L β =ᶠ[𝓝 0] analyticNormalizedLogPartitionFunction energy β V := by
    intro β hβ
    have hballnhds : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr
    have hLcont : ContinuousAt (L β) 0 :=
      ((hLdiff β hβ).differentiableAt hballnhds).continuousAt
    have hZn1 : normalizedAnalyticDysonPartitionFunction energy β V 0 = 1 :=
      normalizedAnalyticDysonPartitionFunction_zero energy β V
    have hZncont : ContinuousAt (normalizedAnalyticDysonPartitionFunction energy β V) 0 := by
      have : (normalizedAnalyticDysonPartitionFunction energy β V) =
          fun z => Z β z / Z β 0 := funext fun z => normalized_eq_div energy β V z
      rw [this]
      exact ((hZdiff β) 0).continuousAt.div_const _
    have hlogcont : ContinuousAt (analyticNormalizedLogPartitionFunction energy β V) 0 := by
      have h1 : normalizedAnalyticDysonPartitionFunction energy β V 0 ∈ Complex.slitPlane := by
        rw [hZn1]; exact Complex.one_mem_slitPlane
      exact (continuousAt_clog h1).comp hZncont
    have hdiff : Tendsto (fun z => L β z - analyticNormalizedLogPartitionFunction energy β V z)
        (𝓝 0) (𝓝 0) := by
      have h := hLcont.sub hlogcont
      have hv : L β 0 - analyticNormalizedLogPartitionFunction energy β V 0 = 0 := by
        rw [hL0, analyticNormalizedLogPartitionFunction, hZn1, Complex.log_one, sub_zero]
      have h' : Tendsto (fun z => L β z - analyticNormalizedLogPartitionFunction energy β V z)
          (𝓝 0) (𝓝 (L β 0 - analyticNormalizedLogPartitionFunction energy β V 0)) := h
      rwa [hv] at h'
    have hsmallnbhd := hdiff.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.two_pi_pos)
    filter_upwards [hsmallnbhd, hballnhds] with z hz hzball
    rw [dist_zero_right] at hz
    have hexp : Complex.exp (L β z - analyticNormalizedLogPartitionFunction energy β V z) = 1 := by
      rw [Complex.exp_sub, hexpL β hβ z (hball z hzball), analyticNormalizedLogPartitionFunction,
        Complex.exp_log]
      · exact div_self (by
          rw [← hexpL β hβ z (hball z hzball)]; exact Complex.exp_ne_zero _)
      · rw [← hexpL β hβ z (hball z hzball)]; exact Complex.exp_ne_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
    have hnorm : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Complex.norm_two, Real.norm_of_nonneg Real.pi_pos.le]
      ring
    rw [hn, hnorm] at hz
    have hn1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hn1
      exact hn1
    rw [hn0, Int.cast_zero, zero_mul] at hn
    exact sub_eq_zero.1 hn
  have hunif : TendstoUniformlyOn (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * L β z)
      (fun lam => Eg lam - energy c₀) atTop (Metric.ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hgood, eventually_gt_atTop (3 / (2 * ε))] with β hβ hβε
    intro z hz
    have hβ0 := hβ.1
    have hA := Complex.norm_log_one_add_half_le_self (hβ.2 z (hball z hz))
    have hB := Complex.norm_log_one_add_half_le_self (hβ.2 0 hzero)
    have hA' : ‖Complex.log (1 + u β z)‖ ≤ 3 / 4 := by linarith [hβ.2 z (hball z hz)]
    have hB' : ‖Complex.log (1 + u β 0)‖ ≤ 3 / 4 := by linarith [hβ.2 0 hzero]
    have hβne : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
    have hval : (Eg z - energy c₀) - -(β : ℂ)⁻¹ * L β z =
        (β : ℂ)⁻¹ * (Complex.log (1 + u β z) - Complex.log (1 + u β 0)) := by
      simp only [hLdef]
      field_simp
      ring
    rw [dist_eq_norm, hval, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
    have hsub : ‖Complex.log (1 + u β z) - Complex.log (1 + u β 0)‖ ≤ 3 / 2 := by
      have := norm_sub_le (Complex.log (1 + u β z)) (Complex.log (1 + u β 0))
      linarith
    calc β⁻¹ * ‖Complex.log (1 + u β z) - Complex.log (1 + u β 0)‖ ≤ β⁻¹ * (3 / 2) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hβ0.le)
      _ < ε := by
          rw [inv_mul_lt_iff₀ hβ0]
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 hβε
          linarith
  refine ⟨fun lam => Eg lam - energy c₀, hEgdiff.sub (differentiableOn_const _),
    by simp [hEg0], ?_, L, ?_, hunif⟩
  · -- identification with the ground-state shift at real couplings
    intro hHerm lam hlam E E₀ hE hE₀
    have hlamv := hball (lam : ℂ) hlam
    have hre : (Eg lam - energy c₀).re = E - E₀ := by
      have ht2 := goldstone_zeroTemperature_limit energy V hHerm lam hE hE₀
      have h1 := (Complex.continuous_re.tendsto _).comp (hunif.tendsto_at hlam)
      have h2 := (Complex.continuous_re.tendsto _).comp ht2
      have heq : (fun β : ℝ => (-(β : ℂ)⁻¹ * L β lam).re) =ᶠ[atTop]
          (fun β : ℝ => (-(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V lam).re) := by
        filter_upwards [hgood] with β hβ
        rw [re_neg_inv_mul, re_neg_inv_mul]
        congr 1
        have hexp := hexpL β hβ.2 lam hlamv
        rw [analyticNormalizedLogPartitionFunction, Complex.log_re, ← hexp, Complex.norm_exp,
          Real.log_exp]
      have h1' := h1.congr' heq
      have := tendsto_nhds_unique h1' h2
      simpa using this
    have him : (Eg lam).im = 0 := by
      have hEig := gsLimit_eigen hΔ hgap hV hlamv (continuousInteractingHamiltonian energy V lam)
        (hamiltonian_apply energy V lam)
      refine im_eigen_eq_zero energy (matrixCoeff V) hHerm lam
        (gsVec c₀ (gsLimit energy (matrixCoeff V) c₀ lam)) (Eg lam) c₀ ?_ ?_
      · rw [gsVec_apply_self, (gsLimit_mem hΔ hgap hV hlamv).1, zero_add]
      · intro i
        have := congrFun hEig i
        rw [hamiltonian_apply, Pi.smul_apply, smul_eq_mul] at this
        exact this
    show Eg lam - energy c₀ = ((E - E₀ : ℝ) : ℂ)
    apply Complex.ext
    · rw [hre, Complex.ofReal_re]
    · simp [him]
  · filter_upwards [hgood] with β hβ
    exact ⟨hLdiff β hβ.2, fun z hz => hexpL β hβ.2 z (hball z hz), hlocal β hβ.2⟩

end Assembly

section Coefficients

/-- Weierstrass: locally uniform convergence of holomorphic functions on an open set passes to
all iterated derivatives. -/
private lemma tendsto_iteratedDeriv_of_locallyUniform {ι : Type*} {φ : Filter ι}
    {F : ι → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U) (hconv : TendstoLocallyUniformlyOn F G φ U)
    (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun i => iteratedDeriv n (F i) z) φ (𝓝 (iteratedDeriv n G z)) := by
  have key : TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n G) φ U ∧
      ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv n (F i)) U := by
    induction n with
    | zero => simpa using And.intro hconv hF
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · have h := ih.1.deriv ih.2 hU
        simpa only [iteratedDeriv_succ, Function.comp_def] using h
      · filter_upwards [ih.2] with i hi
        rw [iteratedDeriv_succ]
        exact hi.deriv hU
  exact key.1.tendsto_at hz

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- **CR-07.8 · Goldstone coefficient form under a spectral gap (fermions).** If the free
fermionic Hamiltonian has a unique ground configuration with gap `Δ > 0` and the interaction's
row sums are at most `v`, then on the `β`-independent disk `|λ| < r` (`r v ≤ Δ/8`) there is a
holomorphic `G` with `G 0 = 0`, equal to the ground-state shift `E₀(λ) − E₀(0)` at real `λ` for
Hermitian interactions, such that for every `n ≥ 1` the rescaled connected Wick-diagram sum of
order `n` converges to `G⁽ⁿ⁾(0)` as `β → ∞`. -/
theorem goldstone_gap_tendsto_connected_coeff {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (g : Label → ℂ) {c₀ : Occupation Mode} {Δ v r : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff (fieldInteractionOn Finset.univ create annihilate legs g) m n‖
      ≤ v)
    (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      (∀ _hHerm : ∀ m n, matrixCoeff (fieldInteractionOn Finset.univ create annihilate legs g) m n
          = star (matrixCoeff (fieldInteractionOn Finset.univ create annihilate legs g) n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε)
            (fieldInteractionOn Finset.univ create annihilate legs g) lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε)
            (fieldInteractionOn Finset.univ create annihilate legs g) 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ)) ∧
      ∀ n : ℕ, n ≠ 0 → Tendsto (fun β : ℝ => -(β : ℂ)⁻¹ *
          ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
            (Finset.univ : Finset (Fin n)) // d.IsConnected},
            wickDiagramAmplitude legs ε β g d.1)
        atTop (𝓝 (iteratedDeriv n G 0)) := by
  obtain ⟨G, hG, hG0, hId, L, hL, hunif⟩ := goldstone_gap_branch_tendsto (fermionEnergy ε)
    (fieldInteractionOn Finset.univ create annihilate legs g) hΔ hgap hV hr hrv
  refine ⟨G, hG, hG0, hId, fun n hn => ?_⟩
  have hdiff : ∀ᶠ β : ℝ in atTop,
      DifferentiableOn ℂ (fun z => -(β : ℂ)⁻¹ * L β z) (Metric.ball 0 r) := by
    filter_upwards [hL] with β hβ
    exact (differentiableOn_const _).mul hβ.1
  have hlim := tendsto_iteratedDeriv_of_locallyUniform Metric.isOpen_ball hdiff
    hunif.tendstoLocallyUniformlyOn n (Metric.mem_ball_self hr)
  refine hlim.congr' ?_
  filter_upwards [hL, eventually_ge_atTop (0 : ℝ)] with β hβ hβ0
  have hsmul : (fun z => -(β : ℂ)⁻¹ * L β z) = (-(β : ℂ)⁻¹) • L β := by
    funext z; simp [smul_eq_mul]
  rw [hsmul, iteratedDeriv_const_smul_field, smul_eq_mul, hβ.2.2.iteratedDeriv_eq n,
    iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
      heven legs ε hβ0 g n hn]

end Coefficients

section Degeneracy

variable {Config : Type*} [Fintype Config] [DecidableEq Config]

/-- **CR-07.9 · The principal-branch hypotheses of CR-07.6 force a trivial limit.** If on an open
set `U ∋ 0` the normalized partition function avoids the branch cut for all large `β` and the
principal `−β⁻¹ log(Z(λ,β)/Z(0,β))` converges locally uniformly to `G`, then `G` is real-valued
on `U`, hence locally constant at `0`, so every derivative `G⁽ⁿ⁾(0)`, `n ≥ 1`, vanishes. Thus
the hypotheses of CR-07.6 cannot hold whenever the ground-state shift is non-constant near `0`;
CR-07.7/CR-07.8 use the continuous branch instead. -/
theorem goldstone_slit_conv_iteratedDeriv_eq_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {U : Set ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) {G : ℂ → ℂ}
    (hslit : ∀ᶠ β : ℝ in atTop, ∀ z ∈ U,
      normalizedAnalyticDysonPartitionFunction energy β V z ∈ Complex.slitPlane)
    (hconv : TendstoLocallyUniformlyOn
      (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V z)
      G atTop U)
    (n : ℕ) (hn : n ≠ 0) : iteratedDeriv n G 0 = 0 := by
  have hdiff : ∀ᶠ β : ℝ in atTop, DifferentiableOn ℂ
      (fun z => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V z) U := by
    filter_upwards [hslit] with β hβ
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_mul
    have hZn : Differentiable ℂ (normalizedAnalyticDysonPartitionFunction energy β V) := by
      have : normalizedAnalyticDysonPartitionFunction energy β V = fun z =>
          analyticDysonPartitionFunction energy β V z /
            analyticDysonPartitionFunction energy β V 0 :=
        funext fun z => normalized_eq_div energy β V z
      rw [this]
      exact (differentiable_analyticDysonPartitionFunction energy β V).div_const _
    exact (hZn z).clog (hβ z hz)
  have hG := hconv.differentiableOn hdiff hU
  have him : ∀ z ∈ U, (G z).im = 0 := by
    intro z hz
    have h1 := (Complex.continuous_im.tendsto _).comp (hconv.tendsto_at hz)
    have h2 : Tendsto (fun β : ℝ =>
        (-(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V z).im) atTop (𝓝 0) := by
      have hb : Tendsto (fun β : ℝ => β⁻¹ * Real.pi) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const Real.pi
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [im_neg_inv_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos hβ,
        analyticNormalizedLogPartitionFunction, Complex.log_im]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (inv_nonneg.2 hβ.le)
    exact tendsto_nhds_unique h1 h2
  have hana : AnalyticAt ℂ G 0 := hG.analyticAt (hU.mem_nhds h0)
  rcases hana.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have hEq : G =ᶠ[𝓝 0] fun _ => G 0 := hconst
    rw [hEq.iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn]
  · exfalso
    have hA : {w : ℂ | w.im = 0} ∈ 𝓝 (G 0) := hopen (by
      rw [Filter.mem_map]
      filter_upwards [hU.mem_nhds h0] with z hz
      exact him z hz)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hA
    have hmem : G 0 + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (G 0) δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have := hball hmem
    simp only [Set.mem_setOf_eq, Complex.add_im, him 0 h0, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at this <;> linarith

end Degeneracy

end

end Coelestis.Correlation
