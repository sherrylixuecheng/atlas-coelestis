import Coelestis.CriticalPhenomena.MerminWagnerFixedFieldLimitParent
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# CP-11 · Boundary-stable zero-field Gibbs response

Field-independent Hermitian changes of subextensive Euclidean operator norm
preserve the pointwise pressure limit. The field couples to the same
observable after perturbation. Finite Gibbs secants at fixed auxiliary
fields then control the actual magnetization along joint zero-field and
thermodynamic limits.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- The perturbed Hamiltonian remains Hermitian at every field. -/
theorem mw_boundary_hermitian {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (b : ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) :
    (mwFiniteRangeHamiltonian q shift J σ b + B).IsHermitian := by
  exact (mw_finite_range_hermitian q shift J σ b).add hB

/-- Real Gibbs expectation in the spectral basis of a finite Hamiltonian. -/
noncomputable def mwBoundaryGibbsMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) : ℝ :=
  (mwAverage (mwQuantumWeights hH β)
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm X)).re

/-- Normalized log partition after a field-independent Hermitian boundary term. -/
noncomputable def mwBoundaryPressure {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (β b : ℝ) : ℝ :=
  Real.log (mwQuantumPartition (mw_boundary_hermitian q shift J σ b hB) β) / (Fintype.card V : ℝ)

/-- Actual longitudinal Gibbs magnetization in the perturbed Hamiltonian. -/
noncomputable def mwBoundaryMagnetization {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (β b : ℝ) : ℝ :=
  mwBoundaryGibbsMean (mw_boundary_hermitian q shift J σ b hB) β
    (∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)) / (Fintype.card V : ℝ)

/-- Joint zero-field and volume response under every subextensive,
field-independent Hermitian boundary perturbation. -/
def mwBoundaryStableResponse {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (shift : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) : Prop :=
  ∀ (B : ∀ n, Matrix (V n → Fin (q + 1)) (V n → Fin (q + 1)) ℂ)
    (hB : ∀ n, (B n).IsHermitian),
    Tendsto (fun n => ‖B n‖ / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) →
    ∀ (k : ℕ → ℕ) (b : ℕ → ℝ), Tendsto k atTop atTop → Tendsto b atTop (𝓝 0) →
      Tendsto (fun n => mwBoundaryMagnetization q (shift (k n)) J (σ (k n)) (hB (k n)) β (b n))
        atTop (𝓝 0)

private theorem mw_boundary_mean_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β c : ℝ) (X : Matrix ι ι ℂ) :
    mwBoundaryGibbsMean hH β ((c : ℂ) • X) = c * mwBoundaryGibbsMean hH β X := by
  simp only [mwBoundaryGibbsMean, mwAverage, map_smul, Matrix.smul_apply, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mw_boundary_mean_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) :
    |mwBoundaryGibbsMean hH β X| ≤ ‖X‖ := by
  let U := hH.eigenvectorUnitary
  let Y := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).symm X
  let p := mwQuantumWeights hH β
  have hP : 0 < mwQuantumPartition hH β :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp (i : ι) : 0 ≤ p i := div_nonneg (Real.exp_pos _).le hP.le
  have hpOne : ∑ i, p i = 1 := by
    dsimp only [p, mwQuantumWeights]
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have hNorm : ‖Y‖ = ‖X‖ := by
    rw [show Y = ((star U : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ) * X * U from
      Unitary.conjStarAlgAut_symm_apply U X]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  change |(mwAverage p Y).re| ≤ _
  simp only [mwAverage, Complex.re_sum, Complex.re_ofReal_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * ‖X‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
        ((Matrix.norm_apply_le_l2_opNorm Y i i).trans_eq hNorm)) (hp i)
    _ = _ := by rw [← Finset.sum_mul, hpOne, one_mul]

/-- Exact finite Gibbs log partitions are Lipschitz in the Euclidean
operator norm even for noncommuting Hermitian Hamiltonians. -/
theorem mw_log_partition_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (β : ℝ) :
    |Real.log (mwQuantumPartition hA β) - Real.log (mwQuantumPartition hB β)| ≤
      |β| * ‖A - B‖ := by
  have hLeft := mw_quantum_log_partition_tangent hA hB β
  have hRight := mw_quantum_log_partition_tangent hB hA β
  let a := mwBoundaryGibbsMean hA β (B - A)
  let b := mwBoundaryGibbsMean hB β (A - B)
  let z := Real.log (mwQuantumPartition hA β) - Real.log (mwQuantumPartition hB β)
  change (-β) * a ≤ Real.log (mwQuantumPartition hB β) - Real.log (mwQuantumPartition hA β)
    at hLeft
  rw [show Real.log (mwQuantumPartition hB β) - Real.log (mwQuantumPartition hA β) =
    -z from (neg_sub _ _).symm] at hLeft
  change (-β) * b ≤ z at hRight
  have hA' : |a| ≤ ‖A - B‖ := by
    rw [norm_sub_rev]
    exact mw_boundary_mean_le_norm hA β _
  have hB' : |b| ≤ ‖A - B‖ := mw_boundary_mean_le_norm hB β _
  have ha : |β * a| ≤ |β| * ‖A - B‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hA' (abs_nonneg _)
  have hb : |β * b| ≤ |β| * ‖A - B‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hB' (abs_nonneg _)
  change |z| ≤ _
  exact abs_le.mpr ⟨by linarith only [hRight, (abs_le.mp hb).2],
    by linarith only [hLeft, (abs_le.mp ha).2]⟩

/-- The Gibbs magnetization after a field-independent Hermitian perturbation
still bounds both pressure secants. -/
theorem mw_boundary_pressure_secants {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (β x y : ℝ) :
    let f := mwBoundaryPressure q shift J σ hB β
    let m := mwBoundaryMagnetization q shift J σ hB β
    β * (y - x) * m x ≤ f y - f x ∧ f y - f x ≤ β * (y - x) * m y := by
  let H (b : ℝ) := mwFiniteRangeHamiltonian q shift J σ b + B
  let hH (b : ℝ) : (H b).IsHermitian := mw_boundary_hermitian q shift J σ b hB
  let S := ∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)
  let N := (Fintype.card V : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hDiff (u v : ℝ) : H v - H u = ((u - v : ℝ) : ℂ) • S := by
    dsimp only [H, mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian]
    rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_neg, smul_neg, neg_sub_neg, ← sub_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hLower (u v : ℝ) :
      β * (v - u) * mwBoundaryMagnetization q shift J σ hB β u ≤
        mwBoundaryPressure q shift J σ hB β v - mwBoundaryPressure q shift J σ hB β u := by
    have h := mw_quantum_log_partition_tangent (hH u) (hH v) β
    change (-β) * mwBoundaryGibbsMean (hH u) β (H v - H u) ≤
      Real.log (mwQuantumPartition (hH v) β) - Real.log (mwQuantumPartition (hH u) β) at h
    rw [hDiff, mw_boundary_mean_real_smul] at h
    change β * (v - u) * (mwBoundaryGibbsMean (hH u) β S / N) ≤
      Real.log (mwQuantumPartition (hH v) β) / N - Real.log (mwQuantumPartition (hH u) β) / N
    rw [← sub_div, ← mul_div_assoc, le_div_iff₀ hN, div_mul_cancel₀ _ hN.ne']
    linarith only [h]
  exact ⟨hLower x y, by linarith only [hLower y x]⟩

/-- Fixed secants also squeeze finite responses at moving fields tending to a
differentiability point of the limiting pressure. -/
theorem mw_moving_fields_secants_limit {p m : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {d : ℝ}
    (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (F x)))
    (hSec : ∀ n x y, x < y → m n x ≤ slope (p n) x y ∧ slope (p n) x y ≤ m n y)
    (hd : HasDerivAt F d 0) (k : ℕ → ℕ) (b : ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => m (k n) (b n)) atTop (𝓝 d) := by
  have hs (x y : ℝ) : Tendsto (fun n => slope (p (k n)) x y) atTop (𝓝 (slope F x y)) := by
    simpa only [slope_def_field, Function.comp_apply] using
      ((((hp y).comp hk).sub ((hp x).comp hk)).div_const (y - x))
  have hMono (n : ℕ) {x y : ℝ} (hxy : x < y) : m n x ≤ m n y :=
    (hSec n x y hxy).1.trans (hSec n x y hxy).2
  have hSlopeAtZero (x : ℝ) (hx : x ≠ 0) :
      Tendsto (slope F x) (𝓝 0) (𝓝 (slope F x 0)) := by
    rw [slope_fun_def_field]
    exact (hd.continuousAt.tendsto.sub tendsto_const_nhds).div
      (tendsto_id.sub tendsto_const_nhds) (sub_ne_zero.mpr (Ne.symm hx))
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hNhl : 𝓝[<] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hNhr : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hMemL : ∀ᶠ x : ℝ in 𝓝[<] (0 : ℝ), x < 0 := self_mem_nhdsWithin
  have hMemR : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx, hcx⟩ := (hMemL.and (hl.eventually (eventually_gt_nhds hc))).exists
    rw [slope_comm] at hcx
    have hE := ((hSlopeAtZero x hx.ne).eventually (eventually_gt_nhds hcx)).filter_mono hNhl
    have hNear := (eventually_gt_nhds hx).filter_mono hNhl
    obtain ⟨y, hy, hxy, hcy⟩ := (hMemL.and (hNear.and hE)).exists
    filter_upwards [(hs x y).eventually (eventually_gt_nhds hcy),
      hb.eventually (eventually_gt_nhds hy)] with n hn hyn
    exact hn.trans_le ((hSec (k n) x y hxy).2.trans (hMono (k n) hyn))
  · intro c hc
    obtain ⟨y, hy, hyc⟩ := (hMemR.and (hr.eventually (eventually_lt_nhds hc))).exists
    rw [slope_comm] at hyc
    have hE := ((hSlopeAtZero y hy.ne').eventually (eventually_lt_nhds hyc)).filter_mono hNhr
    have hNear := (eventually_lt_nhds hy).filter_mono hNhr
    obtain ⟨x, hx, hxy, hxc⟩ := (hMemR.and (hNear.and hE)).exists
    rw [slope_comm] at hxc
    filter_upwards [(hs x y).eventually (eventually_lt_nhds hxc),
      hb.eventually (eventually_lt_nhds hx)] with n hn hnx
    exact ((hMono (k n) hnx).trans (hSec (k n) x y hxy).1).trans_lt hn

/-- Differentiability at zero of the actual reference pressure gives joint
zero-field magnetization vanishing for every subextensive boundary term. -/
theorem mw_finite_range_boundary_stable_response
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (shift : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ)
    (hP : ∀ b, Tendsto (fun n => mwFiniteRangePressure q (shift n) J (σ n) β b)
      atTop (𝓝 (F b))) (hZero : HasDerivAt F 0 0) :
    mwBoundaryStableResponse q shift J σ β := by
  intro B hB hSmall k b hk hb
  let f (n : ℕ) := mwFiniteRangePressure q (shift n) J (σ n) β
  let g (n : ℕ) := mwBoundaryPressure q (shift n) J (σ n) (hB n) β
  let m (n : ℕ) := mwBoundaryMagnetization q (shift n) J (σ n) (hB n) β
  have hDiff (n : ℕ) (x : ℝ) : |g n x - f n x| ≤
      |β| * (‖B n‖ / (Fintype.card (V n) : ℝ)) := by
    have h := mw_log_partition_opNorm_bound (mw_boundary_hermitian q (shift n) J (σ n) x (hB n))
      (mw_finite_range_hermitian q (shift n) J (σ n) x) β
    have hBsub : mwFiniteRangeHamiltonian q (shift n) J (σ n) x + B n -
        mwFiniteRangeHamiltonian q (shift n) J (σ n) x = B n := add_sub_cancel_left _ _
    rw [hBsub] at h
    have hN : 0 ≤ (Fintype.card (V n) : ℝ) := by positivity
    dsimp only [g, f, mwBoundaryPressure, mwFiniteRangePressure]
    rw [← sub_div, abs_div, abs_of_nonneg hN, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hN
  have hG (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (F x)) := by
    have hSub : Tendsto (fun n => g n x - f n x) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [Real.dist_eq, sub_zero]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => hDiff n x)
        (by simpa only [mul_zero] using hSmall.const_mul |β|)
    have hf : Tendsto (fun n => f n x) atTop (𝓝 (F x)) := hP x
    simpa only [sub_add_cancel, zero_add] using hSub.add hf
  have hSec (n : ℕ) (x y : ℝ) (hxy : x < y) :
      β * m n x ≤ slope (g n) x y ∧ slope (g n) x y ≤ β * m n y := by
    have h := mw_boundary_pressure_secants q (shift n) J (σ n) (hB n) β x y
    rw [slope_def_field]
    refine ⟨(le_div_iff₀ (sub_pos.mpr hxy)).2 ?_, (div_le_iff₀ (sub_pos.mpr hxy)).2 ?_⟩
    · simpa only [g, m, mul_right_comm β (m n x) (y - x)] using h.1
    · simpa only [g, m, mul_right_comm β (m n y) (y - x)] using h.2
  have h := mw_moving_fields_secants_limit hG hSec hZero k b hk hb
  have he (n : ℕ) : (β * m (k n) (b n)) / β = m (k n) (b n) := by
    rw [mul_comm, mul_div_cancel_right₀ _ hβ.ne']
  simpa only [zero_div, he] using h.div_const β

/-- Boundary-independent zero-field response of the uniformly sourced ring. -/
theorem mw_uniform_ring_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (n + 1)) q
      (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) β := by
  obtain ⟨F, hP, hZero⟩ := mw_periodic_ring_pressure_zero_field q J r β hβ
  exact mw_finite_range_boundary_stable_response (V := fun n => ZMod (n + 1)) q
    (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) β hβ F hP hZero

/-- Boundary-independent zero-field response of the uniformly sourced square torus. -/
theorem mw_uniform_square_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (n + 1) × ZMod (n + 1)) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) β := by
  obtain ⟨F, hP, hZero⟩ := mw_periodic_square_pressure_zero_field q J r β hβ
  exact mw_finite_range_boundary_stable_response (V := fun n => ZMod (n + 1) × ZMod (n + 1)) q
    (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) β hβ F hP hZero

/-- Boundary-independent zero-field response of the checkerboard even ring. -/
theorem mw_staggered_ring_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (2 * (n + 1))) q
      (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
      (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) β := by
  obtain ⟨F, hP, hZero⟩ := mw_even_ring_staggered_pressure_zero_field q J r β hβ
  exact mw_finite_range_boundary_stable_response (V := fun n => ZMod (2 * (n + 1))) q
    (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
    (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) β hβ F hP hZero

/-- Boundary-independent zero-field response of the checkerboard even square torus. -/
theorem mw_staggered_square_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
      (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) β := by
  obtain ⟨F, hP, hZero⟩ := mw_even_square_staggered_pressure_zero_field q J r β hβ
  exact mw_finite_range_boundary_stable_response
    (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) q
    (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
    (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) β hβ F hP hZero

end Coelestis.CriticalPhenomena
