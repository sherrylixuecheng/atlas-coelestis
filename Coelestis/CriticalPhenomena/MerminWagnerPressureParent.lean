import Coelestis.CriticalPhenomena.MerminWagnerFiniteRangeParent
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# CP-11 · Zero-field thermodynamic pressure response

The Gibbs partition uses the actual finite-volume Hamiltonian spectrum.
A finite Gibbs tangent inequality follows by Jensen's inequality in two
eigenbases. Secants at zero are squeezed by the joint finite-volume
magnetization limit when the normalized pressures converge pointwise.
-/

set_option autoImplicit false
open Matrix Filter Set
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- Exact finite Gibbs partition function in the energy eigenbasis. -/
noncomputable def mwQuantumPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-β * hH.eigenvalues i)

/-- Gibbs weights associated with the exact finite partition function. -/
noncomputable def mwQuantumWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-β * hH.eigenvalues i) / mwQuantumPartition hH β

private theorem mw_pressure_jensen_exp {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hOne : ∑ i, w i = 1) :
    Real.exp (∑ i, w i * x i) ≤ ∑ i, w i * Real.exp (x i) := by
  simpa only [smul_eq_mul] using
    (convexOn_exp.map_sum_le (t := Finset.univ) (w := w) (p := x)
      (fun i _ => hw i) hOne (fun _ _ => Set.mem_univ _))

private theorem mw_pressure_partition_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) : 0 < mwQuantumPartition hH β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem mw_pressure_unitary_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : unitary (Matrix ι ι ℂ)) (i : ι) :
    ∑ j, ‖(W : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M i i) (Unitary.coe_mul_star_self W)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj',
    Matrix.one_apply_eq, ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
  exact_mod_cast h

private theorem mw_pressure_unitary_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : unitary (Matrix ι ι ℂ)) (j : ι) :
    ∑ i, ‖(W : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M j j) (Unitary.coe_star_mul_self W)
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.conj_mul',
    Matrix.one_apply_eq, ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
  exact_mod_cast h

private theorem mw_pressure_diagonal_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : unitary (Matrix ι ι ℂ)) (d : ι → ℝ) (i : ι) :
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) W (Matrix.diagonal fun j => (d j : ℂ))) i i).re =
      ∑ j, ‖(W : Matrix ι ι ℂ) i j‖ ^ 2 * d j := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul, Matrix.star_apply]
  change (((W : Matrix ι ι ℂ) i j) * ((d j : ℂ) *
    (star ((W : Matrix ι ι ℂ) i j)))).re = _
  rw [show (W : Matrix ι ι ℂ) i j * ((d j : ℂ) * star ((W : Matrix ι ι ℂ) i j)) =
      ((W : Matrix ι ι ℂ) i j * star ((W : Matrix ι ι ℂ) i j)) * (d j : ℂ) by ring,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The Gibbs tangent inequality for two finite Hermitian Hamiltonians.
The second matrix can fail to commute with the first. -/
theorem mw_quantum_log_partition_tangent {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (β : ℝ) :
    let C := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary).symm
    (-β) * (mwAverage (mwQuantumWeights hA β) (C (B - A))).re ≤
      Real.log (mwQuantumPartition hB β) - Real.log (mwQuantumPartition hA β) := by
  classical
  let C := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary).symm
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  let w (i j : ι) := ‖(W : Matrix ι ι ℂ) i j‖ ^ 2
  let x (i : ι) := -β * hA.eigenvalues i
  let y (i : ι) := -β * (C B i i).re
  let p := mwQuantumWeights hA β
  let Z := mwQuantumPartition hA β
  let Z' := mwQuantumPartition hB β
  have hZ : 0 < Z := mw_pressure_partition_pos hA β
  have hZ' : 0 < Z' := mw_pressure_partition_pos hB β
  have hCB : C B = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) W
      (Matrix.diagonal fun j => (hB.eigenvalues j : ℂ)) := by
    have hBspec : B = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hB.eigenvectorUnitary
        (Matrix.diagonal fun j => (hB.eigenvalues j : ℂ)) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hB.spectral_theorem
    calc
      C B = C (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hB.eigenvectorUnitary
          (Matrix.diagonal fun j => (hB.eigenvalues j : ℂ))) := congrArg C hBspec
      _ = _ := by
        dsimp only [C, W]
        rw [Unitary.conjStarAlgAut_symm, Unitary.conjStarAlgAut_mul_apply]
  have hCA (i) : (C A i i).re = hA.eigenvalues i := by
    dsimp only [C]
    rw [Unitary.conjStarAlgAut_symm, hA.conjStarAlgAut_star_eigenvectorUnitary,
      Matrix.diagonal_apply_eq]
    rfl
  have hRow (i) : y i = ∑ j, w i j * (-β * hB.eigenvalues j) := by
    dsimp only [y]
    rw [hCB, mw_pressure_diagonal_row, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [w]; ring
  have hPinch : (∑ i, Real.exp (y i)) ≤ Z' := by
    calc
      _ ≤ ∑ i, ∑ j, w i j * Real.exp (-β * hB.eigenvalues j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hRow i]
        exact mw_pressure_jensen_exp (w i) _ (fun _ => sq_nonneg _) (mw_pressure_unitary_rows W i)
      _ = Z' := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, show ∀ j, (∑ i, w i j) = 1 from mw_pressure_unitary_cols W,
          one_mul, Z', mwQuantumPartition]
  have hp (i) : 0 ≤ p i := div_nonneg (Real.exp_pos _).le hZ.le
  have hpOne : (∑ i, p i) = 1 := by
    change (∑ i, Real.exp (x i) / Z) = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hExpo : Real.exp (∑ i, p i * (y i - x i)) ≤ Z' / Z := by
    refine (mw_pressure_jensen_exp p _ hp hpOne).trans ?_
    have he (i) : p i * Real.exp (y i - x i) = Real.exp (y i) / Z := by
      change Real.exp (x i) / Z * Real.exp (y i - x i) = _
      rw [Real.exp_sub]
      field_simp [hZ.ne', (Real.exp_pos (x i)).ne']
    simp only [he, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hPinch hZ.le
  have hEval : (-β) * (mwAverage p (C (B - A))).re = ∑ i, p i * (y i - x i) := by
    simp only [mwAverage, map_sub, Complex.re_sum, Complex.re_ofReal_mul, Matrix.sub_apply,
      Complex.sub_re, hCA, y, x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change (-β) * (mwAverage p (C (B - A))).re ≤ Real.log Z' - Real.log Z
  rw [hEval, ← Real.log_div hZ'.ne' hZ.ne']
  exact (Real.le_log_iff_exp_le (div_pos hZ' hZ)).2 hExpo

/-- Log Gibbs partition function per site of the concrete signed-source
finite-range Heisenberg system. -/
noncomputable def mwFiniteRangePressure {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) : ℝ :=
  Real.log (mwQuantumPartition (mw_finite_range_hermitian q shift J σ b) β) /
    (Fintype.card V : ℝ)

/-- The two finite Gibbs expectations bound the pressure difference even
when the signed longitudinal source does not commute with the exchange. -/
theorem mw_finite_range_pressure_secants {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β x y : ℝ) :
    let f := mwFiniteRangePressure q shift J σ β
    let m := fun b => mwFiniteRangeMagnetization q shift J σ β b (mw_finite_range_hermitian q shift J σ b)
    β * (y - x) * m x ≤ f y - f x ∧ f y - f x ≤ β * (y - x) * m y := by
  let H (b : ℝ) := mwFiniteRangeHamiltonian q shift J σ b
  let hH (b : ℝ) := mw_finite_range_hermitian q shift J σ b
  let S := ∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)
  let N := (Fintype.card V : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hDiff (u v : ℝ) : H v - H u = ((u - v : ℝ) : ℂ) • S := by
    dsimp only [H, mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_neg, smul_neg, neg_sub_neg, ← sub_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hLower (u v : ℝ) :
      β * (v - u) * mwFiniteRangeMagnetization q shift J σ β u (hH u) ≤
        mwFiniteRangePressure q shift J σ β v - mwFiniteRangePressure q shift J σ β u := by
    have hh := mw_quantum_log_partition_tangent (hH u) (hH v) β
    let C := (Unitary.conjStarAlgAut ℂ _ (hH u).eigenvectorUnitary).symm
    let p := mwQuantumWeights (hH u) β
    change (-β) * (mwAverage p (C (H v - H u))).re ≤
      Real.log (mwQuantumPartition (hH v) β) -
        Real.log (mwQuantumPartition (hH u) β) at hh
    rw [hDiff, map_smul] at hh
    have hs : (mwAverage p (((u - v : ℝ) : ℂ) • C S)).re =
        (u - v) * (mwAverage p (C S)).re := by
      simp only [mwAverage, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs] at hh
    change β * (v - u) * ((mwAverage p (C S)).re / N) ≤
      Real.log (mwQuantumPartition (hH v) β) / N -
        Real.log (mwQuantumPartition (hH u) β) / N
    rw [← sub_div, ← mul_div_assoc, le_div_iff₀ hN, div_mul_cancel₀ _ hN.ne']
    nlinarith only [hh]
  exact ⟨hLower x y, by linarith only [hLower y x]⟩

private noncomputable def mwPressureMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) : ℝ :=
  (mwAverage (mwQuantumWeights hH β)
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm X)).re

private theorem mw_pressure_mean_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (β : ℝ) (X : Matrix ι ι ℂ) : mwPressureMean hA β X = mwPressureMean hB β X := by
  subst B
  rfl

private theorem mw_pressure_mean_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) :
    mwPressureMean hA β (-X) = -mwPressureMean hA β X := by
  simp only [mwPressureMean, map_neg, mwAverage, Matrix.neg_apply, mul_neg,
    Finset.sum_neg_distrib, Complex.neg_re]

set_option maxRecDepth 3000 in
private theorem mw_pressure_negative_magnetization {V D : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) :
    mwFiniteRangeMagnetization q shift J σ β (-b) (mw_finite_range_hermitian q shift J σ (-b)) =
      -mwFiniteRangeMagnetization q shift J (fun i => -σ i) β b
        (mw_finite_range_hermitian q shift J (fun i => -σ i) b) := by
  let σ' := fun i => -σ i
  let X := ∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)
  let X' := ∑ i, (σ' i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)
  let hA := mw_finite_range_hermitian q shift J σ (-b)
  let hB := mw_finite_range_hermitian q shift J σ' b
  have he : mwFiniteRangeHamiltonian q shift J σ (-b) = mwFiniteRangeHamiltonian q shift J σ' b := by
    dsimp only [mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian, σ']
    simp only [neg_mul, mul_neg]
  have hX : X' = -X := by
    simp only [X', X, σ', Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  dsimp only [mwFiniteRangeMagnetization]
  change mwPressureMean hA β X / (Fintype.card V : ℝ) =
    -(mwPressureMean hB β X' / (Fintype.card V : ℝ))
  rw [hX, mw_pressure_mean_neg, neg_div, neg_neg, mw_pressure_mean_congr he hA hB]

private theorem mw_pressure_abs_secant {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β : ℝ) (hβ : 0 < β) (b : ℝ) (hb : b ≠ 0) :
    let f := mwFiniteRangePressure q shift J σ β
    let m := fun t => mwFiniteRangeMagnetization q shift J σ β t (mw_finite_range_hermitian q shift J σ t)
    |(f b - f 0) / b| ≤ β * max (abs (m (-|b|))) (abs (m |b|)) := by
  let f := mwFiniteRangePressure q shift J σ β
  let m := fun t => mwFiniteRangeMagnetization q shift J σ β t (mw_finite_range_hermitian q shift J σ t)
  have hSlope (x y : ℝ) (hxy : x < y) :
      β * m x ≤ (f y - f x) / (y - x) ∧
        (f y - f x) / (y - x) ≤ β * m y := by
    obtain ⟨hA, hB⟩ := mw_finite_range_pressure_secants q shift J σ β x y
    refine ⟨(le_div_iff₀ (sub_pos.mpr hxy)).2 ?_, (div_le_iff₀ (sub_pos.mpr hxy)).2 ?_⟩
    · simpa only [mul_right_comm β (m x) (y - x)] using hA
    · simpa only [mul_right_comm β (m y) (y - x)] using hB
  have hMono (x y : ℝ) (hxy : x < y) : β * m x ≤ β * m y :=
    (hSlope x y hxy).1.trans (hSlope x y hxy).2
  have hP : 0 < |b| := abs_pos.mpr hb
  have hBounds : β * m (-|b|) ≤ (f b - f 0) / b ∧ (f b - f 0) / b ≤ β * m |b| := by
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · have h := hSlope b 0 hneg
      rw [zero_sub, div_neg, ← neg_div, neg_sub] at h
      rw [abs_of_neg hneg, neg_neg]
      exact ⟨h.1, h.2.trans (hMono 0 (-b) (by linarith))⟩
    · have h := hSlope 0 b hpos
      rw [sub_zero] at h
      rw [abs_of_pos hpos]
      exact ⟨(hMono (-b) 0 (by linarith)).trans h.1, h.2⟩
  simpa only [abs_mul, abs_of_pos hβ, ← mul_max_of_nonneg _ _ hβ.le] using
    (abs_le_max_abs_abs hBounds.1 hBounds.2)

private theorem mw_pressure_uniform_small_field {M : ℕ → ℝ → ℝ}
    (hJoint : ∀ (k : ℕ → ℕ) (b : ℕ → ℝ), Tendsto k atTop atTop →
      Tendsto b atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < b n) →
      Tendsto (fun n => M (k n) (b n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ K : ℕ, ∀ n ≥ K, ∀ b, 0 < b → b < δ → M n b ≤ ε := by
  by_contra! h
  have hh (j : ℕ) : ∃ n ≥ j, ∃ b : ℝ, 0 < b ∧ b < 1 / (((j + 1 : ℕ)) : ℝ) ∧ ε < M n b :=
    h (1 / (((j + 1 : ℕ)) : ℝ)) (by positivity) j
  choose k hk b hb hbsmall hBad using hh
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun j => hk j) tendsto_id
  have hb' : Tendsto b atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => (hb n).le)
      (Eventually.of_forall fun n => (hbsmall n).le)
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hSmall := (hJoint k b hk' hb' (Eventually.of_forall hb)).eventually_lt_const hε
  obtain ⟨n, hn⟩ := hSmall.exists
  exact (not_lt_of_ge (hBad n).le) hn

private theorem mw_pressure_derivative_of_joint {P : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {M : ℕ → ℝ → ℝ}
    (ρ : ℝ) (hρ : 0 < ρ) (hLim : ∀ b, |b| < ρ → Tendsto (fun n => P n b) atTop (𝓝 (F b)))
    (hBound : ∀ n b, b ≠ 0 → |(P n b - P n 0) / b| ≤ M n |b|)
    (hJoint : ∀ (k : ℕ → ℕ) (b : ℕ → ℝ), Tendsto k atTop atTop →
      Tendsto b atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < b n) →
      Tendsto (fun n => M (k n) (b n)) atTop (𝓝 0)) :
    HasDerivAt F 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, K, hK⟩ := mw_pressure_uniform_small_field hJoint (ε / 2) (by positivity)
  have hLocal : ∀ᶠ b : ℝ in 𝓝[≠] (0 : ℝ), |b| < δ :=
    nhdsWithin_le_nhds (by
      simpa only [Metric.ball, Real.dist_eq, sub_zero] using Metric.ball_mem_nhds (0 : ℝ) hδ)
  have hNe : ∀ᶠ b : ℝ in 𝓝[≠] (0 : ℝ), b ≠ 0 := self_mem_nhdsWithin
  have hNear : ∀ᶠ b : ℝ in 𝓝[≠] (0 : ℝ), |b| < ρ :=
    nhdsWithin_le_nhds (by
      simpa only [Metric.ball, Real.dist_eq, sub_zero] using Metric.ball_mem_nhds (0 : ℝ) hρ)
  filter_upwards [hLocal, hNe, hNear] with b hb hbne hbρ
  have hZero : |(0 : ℝ)| < ρ := by simpa only [abs_zero] using hρ
  have hLimB : Tendsto (fun n => |(P n b - P n 0) / b|) atTop (𝓝 (|(F b - F 0) / b|)) :=
    (((hLim b hbρ).sub (hLim 0 hZero)).div_const b).abs
  have hEstimate : |(F b - F 0) / b| ≤ ε / 2 := by
    apply le_of_tendsto hLimB
    filter_upwards [eventually_ge_atTop K] with n hn
    exact (hBound n b hbne).trans (hK n hn |b| (abs_pos.mpr hbne) hb)
  rw [Real.dist_eq, sub_zero, slope_def_field, sub_zero]
  exact hEstimate.trans_lt (by linarith)
set_option maxHeartbeats 600000 in
/-- The pressure limit in a neighborhood of zero for the weighted ring is differentiable
at zero source with derivative zero. -/
theorem mw_finite_range_ring_pressure_zero_derivative {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, (ZMod (N n + 1)) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hPressure : ∀ b, |b| < ρ → Tendsto (fun n => mwFiniteRangePressure q
      (fun (x : ZMod (N n + 1)) j => x + (r j : ZMod (N n + 1))) J (σ n) β b) atTop (𝓝 (F b))) :
    HasDerivAt F 0 0 := by
  let s (n : ℕ) (x : ZMod (N n + 1)) (j : D) := x + (r j : ZMod (N n + 1))
  let m (n : ℕ) (b : ℝ) :=
    mwFiniteRangeMagnetization q (s n) J (σ n) β b (mw_finite_range_hermitian q (s n) J (σ n) b)
  let M (n : ℕ) (b : ℝ) := β * max |m n (-b)| |m n b|
  refine mw_pressure_derivative_of_joint (P := fun n => mwFiniteRangePressure q (s n) J (σ n) β)
    (M := M) ρ hρ hPressure ?_ ?_
  · intro n b hb
    exact mw_pressure_abs_secant q (s n) J (σ n) β hβ b hb
  · intro k b hk hb hbPos
    have hPlus : Tendsto (fun j => m (k j) (b j)) atTop (𝓝 0) :=
      mw_finite_range_ring_zero_field q J r (N ∘ k) (hN.comp hk) (fun j => σ (k j))
        (fun j => hσ (k j)) β hβ b hb hbPos
        (fun j => mw_finite_range_hermitian q (s (k j)) J (σ (k j)) (b j))
    let m' (j : ℕ) :=
      mwFiniteRangeMagnetization q (s (k j)) J (fun x => -σ (k j) x) β (b j)
        (mw_finite_range_hermitian q (s (k j)) J (fun x => -σ (k j) x) (b j))
    have hLaw : Tendsto m' atTop (𝓝 0) :=
      mw_finite_range_ring_zero_field q J r (N ∘ k) (hN.comp hk) (fun j x => -σ (k j) x)
        (fun j x => by rw [neg_sq, hσ]) β hβ b hb hbPos
        (fun j => mw_finite_range_hermitian q (s (k j)) J (fun x => -σ (k j) x) (b j))
    have hNeg : Tendsto (fun j => m (k j) (-b j)) atTop (𝓝 0) := by
      rw [← (neg_zero : -(0 : ℝ) = 0)]
      exact hLaw.neg.congr (fun j => (mw_pressure_negative_magnetization q (s (k j)) J
        (σ (k j)) β (b j)).symm)
    simpa only [M, abs_zero, max_self, mul_zero] using (hNeg.abs.max hPlus.abs).const_mul β

set_option maxHeartbeats 600000 in
/-- The pressure limit in a neighborhood of zero for the weighted square is differentiable
at zero source with derivative zero. -/
theorem mw_finite_range_square_pressure_zero_derivative {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, (ZMod (N n + 1) × ZMod (N n + 1)) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hPressure : ∀ b, |b| < ρ → Tendsto (fun n => mwFiniteRangePressure q
      (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j => mwFiniteRangeSquareShift (r j) x) J (σ n) β b) atTop (𝓝 (F b))) :
    HasDerivAt F 0 0 := by
  let s (n : ℕ) (x : ZMod (N n + 1) × ZMod (N n + 1)) (j : D) := mwFiniteRangeSquareShift (r j) x
  let m (n : ℕ) (b : ℝ) :=
    mwFiniteRangeMagnetization q (s n) J (σ n) β b (mw_finite_range_hermitian q (s n) J (σ n) b)
  let M (n : ℕ) (b : ℝ) := β * max |m n (-b)| |m n b|
  refine mw_pressure_derivative_of_joint (P := fun n => mwFiniteRangePressure q (s n) J (σ n) β)
    (M := M) ρ hρ hPressure ?_ ?_
  · intro n b hb
    exact mw_pressure_abs_secant q (s n) J (σ n) β hβ b hb
  · intro k b hk hb hbPos
    have hPlus : Tendsto (fun j => m (k j) (b j)) atTop (𝓝 0) :=
      mw_finite_range_square_zero_field q J r (N ∘ k) (hN.comp hk) (fun j => σ (k j))
        (fun j => hσ (k j)) β hβ b hb hbPos
        (fun j => mw_finite_range_hermitian q (s (k j)) J (σ (k j)) (b j))
    let m' (j : ℕ) :=
      mwFiniteRangeMagnetization q (s (k j)) J (fun x => -σ (k j) x) β (b j)
        (mw_finite_range_hermitian q (s (k j)) J (fun x => -σ (k j) x) (b j))
    have hLaw : Tendsto m' atTop (𝓝 0) :=
      mw_finite_range_square_zero_field q J r (N ∘ k) (hN.comp hk) (fun j x => -σ (k j) x)
        (fun j x => by rw [neg_sq, hσ]) β hβ b hb hbPos
        (fun j => mw_finite_range_hermitian q (s (k j)) J (fun x => -σ (k j) x) (b j))
    have hNeg : Tendsto (fun j => m (k j) (-b j)) atTop (𝓝 0) := by
      rw [← (neg_zero : -(0 : ℝ) = 0)]
      exact hLaw.neg.congr (fun j => (mw_pressure_negative_magnetization q (s (k j)) J
        (σ (k j)) β (b j)).symm)
    simpa only [M, abs_zero, max_self, mul_zero] using (hNeg.abs.max hPlus.abs).const_mul β


/-- The spectral partition sum is the trace of the full matrix
exponential of the Gibbs Hamiltonian. -/
theorem mw_quantum_partition_eq_trace_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (mwQuantumPartition hH β : ℂ) =
      Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H)) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((-β * hH.eigenvalues i : ℝ) : ℂ))
  have hL : star U * U = 1 := Unitary.coe_star_mul_self _
  have hR : U * star U = 1 := Unitary.coe_mul_star_self _
  have hInv : U⁻¹ = star U := Matrix.inv_eq_left_inv hL
  have hUnit : IsUnit U := ⟨⟨U, star U, hR, hL⟩, rfl⟩
  have hSpec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def, U]
      using hH.spectral_theorem
  have hScaled : (((-β : ℝ) : ℂ) • H) = U * D * U⁻¹ := by
    rw [hInv, hSpec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [hScaled, Matrix.exp_conj _ _ hUnit, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
    Matrix.mul_assoc, hInv, hL, mul_one]
  simp only [D, Matrix.exp_diagonal, Matrix.trace_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ,
    Complex.ofReal_exp, mwQuantumPartition, Complex.ofReal_sum]

/-- The finite pressure is convex in the signed source strength. -/
theorem mw_finite_range_pressure_convex {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β : ℝ) : ConvexOn ℝ univ (mwFiniteRangePressure q shift J σ β) := by
  let f := mwFiniteRangePressure q shift J σ β
  let m := fun t => mwFiniteRangeMagnetization q shift J σ β t (mw_finite_range_hermitian q shift J σ t)
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a * x + b * y
  have h₁ : β * (x - z) * m z ≤ f x - f z := (mw_finite_range_pressure_secants q shift J σ β z x).1
  have h₂ : β * (y - z) * m z ≤ f y - f z := (mw_finite_range_pressure_secants q shift J σ β z y).1
  have hs : a * (x - z) + b * (y - z) = 0 := by
    calc
      _ = z - (a + b) * z := by dsimp only [z]; ring
      _ = 0 := by rw [hab, one_mul, sub_self]
  have hh : 0 ≤ a * (f x - f z) + b * (f y - f z) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    have he : a * (β * (x - z) * m z) + b * (β * (y - z) * m z) =
        β * (a * (x - z) + b * (y - z)) * m z := by ring
    rwa [he, hs, mul_zero, zero_mul] at h
  change f z ≤ a * f x + b * f y
  have he : a * (f x - f z) + b * (f y - f z) = a * f x + b * f y - f z := by
    calc
      _ = a * f x + b * f y - (a + b) * f z := by ring
      _ = _ := by rw [hab, one_mul]
  rwa [he, sub_nonneg] at hh

end Coelestis.CriticalPhenomena
