import Coelestis.CriticalPhenomena.MerminWagnerCartesianRotationParent
import Mathlib.Analysis.Matrix.Order

/-!
# CP-11 · Boundary-stable full vector magnetization

The three Cartesian pressure probes have the same unperturbed pressure.
The original boundary term and the small vector field are a common
subextensive perturbation for all three probes. The Gibbs secants then
identify every component of the actual vector magnetization.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped Matrix BigOperators Topology Matrix.Norms.L2Operator MatrixOrder

namespace Coelestis.CriticalPhenomena

/-- The vector field contributes a real linear combination of the three
signed total-spin observables. -/
noncomputable def mwVectorFieldCorrection {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (σ : V → ℝ) (B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    (f : Fin 3 → ℝ) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  B - ∑ a, (f a : ℂ) • mwCartesianObservable q σ a

private theorem mw_vector_observable_hermitian {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (σ : V → ℝ) (a : Fin 3) : (mwCartesianObservable q σ a).IsHermitian := by
  obtain ⟨hS, hY, hZ, _⟩ := mw_higher_spin_tensor_sites (V := V) q
  have h (i : V) : (mwCartesianSite q a i)ᴴ = mwCartesianSite q a i := by
    fin_cases a
    · exact hS.herm i
    · exact hY i
    · exact hZ i
  unfold Matrix.IsHermitian mwCartesianObservable
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h]

/-- A real Cartesian field and Hermitian boundary term give a Hermitian Hamiltonian. -/
theorem mw_vector_field_hermitian {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (f : Fin 3 → ℝ) :
    (mwFiniteRangeHamiltonian q s J σ 0 + mwVectorFieldCorrection q σ B f).IsHermitian := by
  apply (mw_finite_range_hermitian q s J σ 0).add
  apply hB.sub
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (mw_vector_observable_hermitian q σ _).eq]

/-- The three actual Gibbs magnetizations in the vector-field Hamiltonian. -/
noncomputable def mwVectorGibbsMagnetization {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian)
    (β : ℝ) (f : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  mwBoundaryGibbsMean (mw_vector_field_hermitian q s J σ hB f) β (mwCartesianObservable q σ a) /
    (Fintype.card V : ℝ)

/-- Joint thermodynamic and vector zero-field response under arbitrary
Hermitian boundary terms of subextensive Euclidean operator norm. -/
def mwVectorStableResponse {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (s : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
    ∀ (B : ∀ n, Matrix (V (k n) → Fin (q + 1)) (V (k n) → Fin (q + 1)) ℂ)
      (hB : ∀ n, (B n).IsHermitian),
      Tendsto (fun n => ‖B n‖ / (Fintype.card (V (k n)) : ℝ)) atTop (𝓝 0) →
      ∀ f : ℕ → Fin 3 → ℝ, Tendsto f atTop (𝓝 0) →
        Tendsto (fun n => mwVectorGibbsMagnetization q (s (k n)) J (σ (k n)) (hB n) β (f n))
          atTop (𝓝 0)

private theorem mw_vector_conj_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u X‖ = ‖X‖ := by
  rw [Unitary.conjStarAlgAut_apply]
  change ‖(u : Matrix ι ι ℂ) * X * ((star u : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ)‖ = _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem mw_vector_Z_norm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (q : ℕ) (x : V) :
    ‖mwCartesianSite q 2 x‖ ≤ Real.sqrt (mwHigherSpinCasimir q) := by
  let X := mwCartesianSite q 0 x
  let Y := mwCartesianSite q 1 x
  let Z := mwCartesianSite q 2 x
  let C := mwHigherSpinCasimir q
  obtain ⟨hS, hY, hZ, hSum⟩ := mw_higher_spin_tensor_sites (V := V) q
  have hXs : Xᴴ = X := hS.herm x
  have hYs : Yᴴ = Y := hY x
  have hZs : Zᴴ = Z := hZ x
  have hC : 0 ≤ C := by dsimp [C, mwHigherSpinCasimir]; positivity
  have posX : 0 ≤ X * X := by simpa only [Matrix.star_eq_conjTranspose, hXs] using star_mul_self_nonneg X
  have posY : 0 ≤ Y * Y := by simpa only [Matrix.star_eq_conjTranspose, hYs] using star_mul_self_nonneg Y
  have posZ : 0 ≤ Z * Z := by simpa only [Matrix.star_eq_conjTranspose, hZs] using star_mul_self_nonneg Z
  have hSm : X * X + Y * Y + Z * Z = (C : ℂ) • 1 := hSum x
  have hle : Z * Z ≤ (C : ℂ) • (1 : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) := by
    rw [← hSm]
    exact le_add_of_nonneg_left (add_nonneg posX posY)
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle posZ
  rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] at hnorm
  have he : ‖Z * Z‖ = ‖Z‖ * ‖Z‖ := by simpa only [hZs] using Matrix.l2_opNorm_conjTranspose_mul_self Z
  have hSq := he.symm.le.trans hnorm
  change ‖Z‖ ≤ Real.sqrt C
  nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg Z]

private theorem mw_vector_affine_secants {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H A : Matrix ι ι ℂ) (h : ∀ x : ℝ, (H - (x : ℂ) • A).IsHermitian)
    (β N : ℝ) (hN : 0 < N) (x y : ℝ) (hxy : x < y) :
    let p := fun b => Real.log (mwQuantumPartition (h b) β) / N
    let m := fun b => β * (mwBoundaryGibbsMean (h b) β A / N)
    m x ≤ slope p x y ∧ slope p x y ≤ m y := by
  let p := fun b => Real.log (mwQuantumPartition (h b) β) / N
  let m := fun b => β * (mwBoundaryGibbsMean (h b) β A / N)
  have hs (u v : ℝ) :
      H - (v : ℂ) • A - (H - (u : ℂ) • A) = ((u - v : ℝ) : ℂ) • A := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  have hScale (b c : ℝ) :
      mwBoundaryGibbsMean (h b) β ((c : ℂ) • A) = c * mwBoundaryGibbsMean (h b) β A := by
    simp only [mwBoundaryGibbsMean, mwAverage, map_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hLow (u v : ℝ) : (v - u) * m u ≤ p v - p u := by
    have hh := mw_quantum_log_partition_tangent (h u) (h v) β
    change (-β) * mwBoundaryGibbsMean (h u) β (H - (v : ℂ) • A - (H - (u : ℂ) • A)) ≤
      Real.log (mwQuantumPartition (h v) β) - Real.log (mwQuantumPartition (h u) β) at hh
    rw [hs, hScale] at hh
    dsimp only [m, p]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, le_div_iff₀ hN, div_mul_cancel₀ _ hN.ne']
    linarith only [hh]
  change m x ≤ slope p x y ∧ slope p x y ≤ m y
  rw [slope_def_field]
  refine ⟨(le_div_iff₀ (sub_pos.mpr hxy)).2 ?_, (div_le_iff₀ (sub_pos.mpr hxy)).2 ?_⟩
  · simpa only [mul_comm (m x)] using hLow x y
  · linarith only [hLow y x]

/-- The operator norm of the signed total-spin observable is at most
the sum of the absolute profile weights times the square root of the spin Casimir. -/
theorem mw_cartesian_observable_norm_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (σ : V → ℝ) (a : Fin 3) :
    ‖mwCartesianObservable q σ a‖ ≤ Real.sqrt (mwHigherSpinCasimir q) * ∑ x, |σ x| := by
  obtain ⟨u, v, _, _, hU, hV⟩ := mw_global_spin_quarter_turns (V := V) q
  have hSite (x : V) : ‖mwCartesianSite q a x‖ ≤ Real.sqrt (mwHigherSpinCasimir q) := by
    have hz := mw_vector_Z_norm q x
    fin_cases a
    · exact ((congrArg norm (hU x).2.2).symm.trans (mw_vector_conj_norm u _)).le.trans hz
    · exact ((congrArg norm (hV x).2.2).symm.trans (mw_vector_conj_norm v _)).le.trans hz
    · exact hz
  unfold mwCartesianObservable
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Real.sqrt _) (|σ x|)]
  exact mul_le_mul_of_nonneg_left (hSite x) (abs_nonneg _)

private theorem mw_vector_norm_div_bound {A : Type*} [SeminormedAddGroup A]
    (B X : A) (C N : ℝ) (hN : 0 < N) (hX : ‖X‖ ≤ C * N) :
    ‖B - X‖ / N ≤ ‖B‖ / N + C := by
  rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
  exact (norm_sub_le B X).trans (add_le_add_right hX ‖B‖)

private theorem mw_vector_mean_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} (he : H = K) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (β : ℝ) (A : Matrix ι ι ℂ) :
    mwBoundaryGibbsMean hH β A = mwBoundaryGibbsMean hK β A := by
  subst K
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual three-component response vanishes jointly with a weak vector
field if the longitudinal reference pressure is differentiable at zero with zero derivative. -/
theorem mw_finite_range_vector_stable_response
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (s : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (hσ : ∀ n x, |σ n x| ≤ 1) (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ)
    (hP : ∀ b, Tendsto (fun n => mwFiniteRangePressure q (s n) J (σ n) β b) atTop (𝓝 (F b)))
    (hZero : HasDerivAt F 0 0) : mwVectorStableResponse q s J σ β := by
  intro k hk B hB hSmall f hf
  let W (n : ℕ) := V (k n)
  let s' (n : ℕ) := s (k n)
  let σ' (n : ℕ) := σ (k n)
  let C := Real.sqrt (mwHigherSpinCasimir q)
  let D' (n : ℕ) := mwVectorFieldCorrection q (σ' n) (B n) (f n)
  let H (n : ℕ) := mwFiniteRangeHamiltonian q (s' n) J (σ' n) 0 + D' n
  let hH (n : ℕ) : (H n).IsHermitian := mw_vector_field_hermitian q (s' n) J (σ' n) (hB n) (f n)
  let T (n : ℕ) (a : Fin 3) := mwCartesianObservable q (σ' n) a
  let N (n : ℕ) := (Fintype.card (W n) : ℝ)
  have hN (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hTN (n : ℕ) (a : Fin 3) : ‖T n a‖ ≤ C * N n := by
    refine (mw_cartesian_observable_norm_bound q (σ' n) a).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    change ∑ x : W n, |σ' n x| ≤ (Fintype.card (W n) : ℝ)
    simpa using (Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (W n))) => hσ (k n) x)
  have hFieldSmall : Tendsto (fun n => ∑ a : Fin 3, |f n a|) atTop (𝓝 0) := by
    have hComp (a : Fin 3) : Tendsto (fun n => |f n a|) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, abs_zero] using ((tendsto_pi_nhds.1 hf) a).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ => hComp a)
  have hBase : Tendsto (fun n => ‖B n‖ / N n) atTop (𝓝 0) := hSmall
  have hTiny : Tendsto (fun n => C * ∑ a : Fin 3, |f n a|) atTop (𝓝 0) := by
    have h := hFieldSmall.const_mul C
    rwa [mul_zero] at h
  have hBoth : Tendsto (fun n => ‖B n‖ / N n + C * ∑ a : Fin 3, |f n a|) atTop (𝓝 0) := by
    have h := hBase.add hTiny
    rwa [zero_add] at h
  have hDsmall : Tendsto (fun n => ‖D' n‖ / N n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (norm_nonneg _) (hN n).le)
      (g := fun n => ‖B n‖ / N n + C * ∑ a : Fin 3, |f n a|) ?_ hBoth
    · intro n
      have hVec : ‖∑ a, (f n a : ℂ) • T n a‖ ≤ C * (∑ a, |f n a|) * N n := by
        refine (norm_sum_le _ _).trans ?_
        rw [mul_assoc, show C * ((∑ a : Fin 3, |f n a|) * N n) =
          (∑ a : Fin 3, |f n a|) * (C * N n) by ring, Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hTN n a) (abs_nonneg _)
      exact mw_vector_norm_div_bound (B n) (∑ a, (f n a : ℂ) • T n a)
        (C * ∑ a : Fin 3, |f n a|) (N n) (hN n) hVec
  refine tendsto_pi_nhds.2 fun a => ?_
  have hProbe (n : ℕ) (x : ℝ) : (H n - (x : ℂ) • T n a).IsHermitian :=
    (hH n).sub ((mw_vector_observable_hermitian q (σ' n) a).smul (k := (x : ℂ))
      (by simp [IsSelfAdjoint]))
  have hRef (n : ℕ) (x : ℝ) :
      (mwFiniteRangeHamiltonian q (s' n) J (σ' n) 0 - (x : ℂ) • T n a).IsHermitian :=
    (mw_finite_range_hermitian q (s' n) J (σ' n) 0).sub
      ((mw_vector_observable_hermitian q (σ' n) a).smul (k := (x : ℂ)) (by simp [IsSelfAdjoint]))
  let g (n : ℕ) (x : ℝ) := Real.log (mwQuantumPartition (hProbe n x) β) / N n
  let m (n : ℕ) (x : ℝ) := β * (mwBoundaryGibbsMean (hProbe n x) β (T n a) / N n)
  have hG (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (F x)) := by
    let p (n : ℕ) := mwFiniteRangePressure q (s' n) J (σ' n) β x
    have hp : Tendsto p atTop (𝓝 (F x)) := (hP x).comp hk
    have hSub : Tendsto (fun n => g n x - p n) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [Real.dist_eq, sub_zero]
      refine squeeze_zero (fun _ => abs_nonneg _) (g := fun n => |β| * (‖D' n‖ / N n)) ?_ ?_
      · intro n
        have he := mw_cartesian_pressure_eq q (s' n) J (σ' n) a β x (hRef n x)
        change |g n x - p n| ≤ _
        rw [show p n = Real.log (mwQuantumPartition (hRef n x) β) / N n from he.symm]
        dsimp only [g]
        rw [← sub_div, abs_div, abs_of_pos (hN n), ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (hN n).le
        have h := mw_log_partition_opNorm_bound (hProbe n x) (hRef n x) β
        have hEq : H n - (x : ℂ) • T n a -
            (mwFiniteRangeHamiltonian q (s' n) J (σ' n) 0 - (x : ℂ) • T n a) = D' n := by
          dsimp only [H]
          abel
        rw [hEq] at h
        exact h
      · simpa only [mul_zero] using hDsmall.const_mul |β|
    simpa only [sub_add_cancel, zero_add] using hSub.add hp
  have hSec (n : ℕ) (x y : ℝ) (hxy : x < y) :
      m n x ≤ slope (g n) x y ∧ slope (g n) x y ≤ m n y :=
    mw_vector_affine_secants _ _ (hProbe n) β (N n) (hN n) x y hxy
  have hm : Tendsto (fun n => m n 0) atTop (𝓝 0) :=
    mw_moving_fields_secants_limit hG hSec hZero id (fun _ => 0) tendsto_id tendsto_const_nhds
  have he (n : ℕ) : m n 0 / β =
      mwVectorGibbsMagnetization q (s' n) J (σ' n) (hB n) β (f n) a := by
    have hEq : H n - ((0 : ℝ) : ℂ) • T n a = H n := by simp
    have hMean := mw_vector_mean_congr hEq (hProbe n 0) (hH n) β (T n a)
    change (β * (mwBoundaryGibbsMean (hProbe n 0) β (T n a) / N n)) / β =
      mwBoundaryGibbsMean (hH n) β (T n a) / N n
    rw [hMean, mul_comm β, mul_div_cancel_right₀ _ hβ.ne']
  have hUnscale := hm.div_const β
  rw [zero_div] at hUnscale
  exact hUnscale.congr he

/-- Full uniform-source vector response on finite-range periodic rings. -/
theorem mw_uniform_ring_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (n + 1)) q
      (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) β := by
  obtain ⟨F, hP, hZero⟩ := mw_periodic_ring_pressure_zero_field q J r β hβ
  exact mw_finite_range_vector_stable_response (V := fun n => ZMod (n + 1)) q
    (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) (by simp) β hβ F hP hZero

/-- Full uniform-source vector response on finite-range periodic square tori. -/
theorem mw_uniform_square_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (n + 1) × ZMod (n + 1)) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) β := by
  obtain ⟨F, hP, hZero⟩ := mw_periodic_square_pressure_zero_field q J r β hβ
  exact mw_finite_range_vector_stable_response (V := fun n => ZMod (n + 1) × ZMod (n + 1)) q
    (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) (by simp) β hβ F hP hZero

/-- Full checkerboard vector response on even finite-range periodic rings. -/
theorem mw_staggered_ring_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (2 * (n + 1))) q
      (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
      (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) β := by
  obtain ⟨F, hP, hZero⟩ := mw_even_ring_staggered_pressure_zero_field q J r β hβ
  refine mw_finite_range_vector_stable_response (V := fun n => ZMod (2 * (n + 1))) q
    (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
    (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) ?_ β hβ F hP hZero
  intro n x
  unfold mwEvenRingSign
  split_ifs <;> norm_num

/-- Full checkerboard vector response on even finite-range periodic square tori. -/
theorem mw_staggered_square_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
      (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) β := by
  obtain ⟨F, hP, hZero⟩ := mw_even_square_staggered_pressure_zero_field q J r β hβ
  refine mw_finite_range_vector_stable_response
    (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) q
    (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
    (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) ?_ β hβ F hP hZero
  intro n x
  unfold mwEvenSquareSign mwEvenRingSign
  split_ifs <;> norm_num

end Coelestis.CriticalPhenomena
