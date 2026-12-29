import Coelestis.NuclearPhysics.BetheBlochBondCurrent

/-!
# NP-20 · Finite-wave-number error in the transverse Born interval

The momentum direction and the one polarization selected by the transverse projectile
velocity are paired. The estimate is uniform over pairs of unit directions, so it
also applies to a joint orientation law supported on perpendicular pairs. The
polarization marginal for isotropic targets is normalized Euclidean surface measure.
No independence of the paired directions is used.

A radius bound `R` controls the phase at every point of each straight bond. The
transition size `W` is the sum of absolute hopping matrix coefficients times the bond
lengths. The unit-circle chord bound gives a current difference at most `R W |s|`
and a square difference at most `2 R W² |s|`. In the small-recoil Coulomb-gauge Born
weight, `Q - E²/(2mc²) ≥ (1-β²) Q` on the transverse interval. The resulting majorant
is proportional to `E Q^(-3/2)` and integrates from positive `Qmin` to the finite cutoff.
The potentially large factor `E / √Qmin` equals `√(2m) speed` for positive gaps.
The reference loss uses the actual isotropic Cartesian oscillator-strength average
and the existing finite transverse kernel.

The same small-recoil coupling as in `BetheBlochBondCurrent` is used. Hard-transfer
matching, accuracy of that coupling beyond leading recoil order, magnetic spin
currents, and continuum channels remain outside this finite-coordinate model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Filter Metric
open scoped BigOperators Interval Topology RealInnerProductSpace

/-- Sum of absolute energy-transition hopping coefficients weighted by bond lengths. -/
noncomputable def betheBondTransitionSize {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ : ℝ) : ℝ :=
  ∑ b, ∑ a, ‖star (basis a n) * (Complex.I / (ħ : ℂ) * H a b) * basis b g‖ *
    ∑ k, ‖x k b - x k a‖

/-- Current projected onto the second direction, per target electron after squaring.
The first direction determines the Fourier phase. -/
noncomputable def betheFrameCurrentSq {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ : ℝ) (p : BetheDirection × BetheDirection) (s : ℝ) : ℝ :=
  Complex.normSq (betheCoordinateTransition basis
    (betheBondCurrent H (fun k a => betheProjectedPosition p.1 (x k a))
      (fun k a => betheProjectedPosition p.2 (x k a)) ħ s) n g) / (Fintype.card κ : ℝ)

/-- Energy-weighted small-recoil transverse Born factor multiplying the current square. -/
noncomputable def betheTransverseBornFactor (prefactor mass speed c E Q : ℝ) : ℝ :=
  prefactor / 2 * E * ((speed ^ 2 - E ^ 2 / (2 * mass * Q)) / c ^ 4) /
    (Q - E ^ 2 / (2 * mass * c ^ 2)) ^ 2

private theorem bethe_bond_phase_at_zero (a b : ℝ) : betheBondPhase 0 a b = 1 := by
  simp [betheBondPhase, intervalIntegral.integral_const, Complex.real_smul]

private theorem bethe_bond_phase_norm (s a b : ℝ) : ‖betheBondPhase s a b‖ ≤ 1 := by
  unfold betheBondPhase
  simpa only [Complex.norm_exp_I_mul_ofReal, sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun t => Complex.exp (Complex.I * ((s * (a + t * (b - a)) : ℝ) : ℂ)))
      (fun t _ => (Complex.norm_exp_I_mul_ofReal (s * (a + t * (b - a)))).le))

private theorem bethe_bond_phase_sub_one_bound (s a b R : ℝ)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ‖betheBondPhase s a b - 1‖ ≤ |s| * R := by
  let f := fun t : ℝ => Complex.exp (Complex.I * ((s * (a + t * (b - a)) : ℝ) : ℂ))
  have hf : IntervalIntegrable f volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hOne : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℂ)) = 1 := by
    simp [intervalIntegral.integral_const, Complex.real_smul]
  change ‖(∫ t in (0 : ℝ)..1, f t) - 1‖ ≤ _
  rw [← hOne, ← intervalIntegral.integral_sub hf (continuous_const.intervalIntegrable 0 1)]
  have hPoint (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) : ‖f t - 1‖ ≤ |s| * R := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hConvex : |a + t * (b - a)| ≤ R := calc
      _ = |(1 - t) * a + t * b| := by congr 1; ring
      _ ≤ |(1 - t) * a| + |t * b| := abs_add_le _ _
      _ = (1 - t) * |a| + t * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1.le]
      _ ≤ (1 - t) * R + t * R :=
        add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hb ht.1.le)
      _ = R := by ring
    calc
      _ ≤ |s * (a + t * (b - a))| := by
        simpa only [f, Real.norm_eq_abs] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * (a + t * (b - a))))
      _ ≤ |s| * R := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hConvex (abs_nonneg _)
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hPoint

private theorem bethe_projection_abs_bound (u : BetheDirection) (x : EuclideanSpace ℝ (Fin 3)) :
    |betheProjectedPosition u x| ≤ ‖x‖ := by
  have hu : ‖u.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using u.property
  simpa only [betheProjectedPosition, hu, one_mul] using abs_real_inner_le_norm u.val x

/-- Every directional current square has a linear finite-wave-number error bound. -/
theorem bethe_frame_current_sq_sub_dipole_bound {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ R s : ℝ) (p : BetheDirection × BetheDirection)
    (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) :
    |betheFrameCurrentSq basis H x n g ħ p s - betheFrameCurrentSq basis H x n g ħ p 0| ≤
      2 * R * betheBondTransitionSize basis H x n g ħ ^ 2 * |s| / (Fintype.card κ : ℝ) := by
  let X := fun k a => betheProjectedPosition p.1 (x k a)
  let Y := fun k a => betheProjectedPosition p.2 (x k a)
  let A := fun a b => star (basis a n) * (Complex.I / (ħ : ℂ) * H a b) * basis b g
  let D := fun k a b => Y k b - Y k a
  let J := fun t => betheCoordinateTransition basis (betheBondCurrent H X Y ħ t) n g
  let W := betheBondTransitionSize basis H x n g ħ
  have hExpand (t : ℝ) : J t = ∑ b, ∑ a, ∑ k,
      A a b * (D k a b : ℂ) * betheBondPhase t (X k a) (X k b) := by
    simp only [J, betheCoordinateTransition, Matrix.mul_apply, Matrix.conjTranspose_apply,
      betheBondCurrent, Finset.sum_mul, Finset.mul_sum, A, D]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    ring
  have hDisplacement (k : κ) (a b : σ) : |D k a b| ≤ ‖x k b - x k a‖ := by
    change |betheProjectedPosition p.2 (x k b) - betheProjectedPosition p.2 (x k a)| ≤ _
    simpa only [betheProjectedPosition, inner_sub_right] using
      bethe_projection_abs_bound p.2 (x k b - x k a)
  have hSum (f : κ → σ → σ → ℂ) (C : ℝ)
      (hC : 0 ≤ C) (hf : ∀ k a b, ‖f k a b‖ ≤ C) :
      ‖∑ b, ∑ a, ∑ k, A a b * (D k a b : ℂ) * f k a b‖ ≤ C * W := by
    change _ ≤ C * ∑ b, ∑ a, ‖A a b‖ * ∑ k, ‖x k b - x k a‖
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (‖A a b‖ * ‖x k b - x k a‖) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hDisplacement k a b) (norm_nonneg _))
          (hf k a b) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hSize (t : ℝ) : ‖J t‖ ≤ W := by
    rw [hExpand]
    simpa only [one_mul] using hSum (fun k a b => betheBondPhase t (X k a) (X k b)) 1
      zero_le_one (fun k a b => bethe_bond_phase_norm t (X k a) (X k b))
  have hDiff : ‖J s - J 0‖ ≤ (|s| * R) * W := by
    rw [hExpand, hExpand]
    simp_rw [bethe_bond_phase_at_zero, ← Finset.sum_sub_distrib, ← mul_sub]
    exact hSum (fun k a b => betheBondPhase s (X k a) (X k b) - 1) (|s| * R)
      (mul_nonneg (abs_nonneg _) hR) (fun k a b => bethe_bond_phase_sub_one_bound s _ _ R
        ((bethe_projection_abs_bound p.1 (x k a)).trans (hRadius k a))
        ((bethe_projection_abs_bound p.1 (x k b)).trans (hRadius k b)))
  change |Complex.normSq (J s) / (Fintype.card κ : ℝ) -
    Complex.normSq (J 0) / (Fintype.card κ : ℝ)| ≤ 2 * R * W ^ 2 * |s| / (Fintype.card κ : ℝ)
  rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card κ : ℝ) by positivity),
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    |‖J s‖ ^ 2 - ‖J 0‖ ^ 2| = |‖J s‖ - ‖J 0‖| * (‖J s‖ + ‖J 0‖) := by
      rw [show ‖J s‖ ^ 2 - ‖J 0‖ ^ 2 =
        (‖J s‖ - ‖J 0‖) * (‖J s‖ + ‖J 0‖) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖J s‖ + ‖J 0‖)]
    _ ≤ ((|s| * R) * W) * (2 * W) :=
      mul_le_mul ((abs_norm_sub_norm_le _ _).trans hDiff) (by linarith [hSize s, hSize 0])
        (by positivity) ((norm_nonneg _).trans hDiff)
    _ = _ := by ring

private theorem bethe_bond_phase_joint_continuous :
    Continuous (fun v : ℝ × ℝ × ℝ => betheBondPhase v.1 v.2.1 v.2.2) := by
  let f := fun (v : ℝ × ℝ × ℝ) (t : ℝ) =>
    Complex.exp (Complex.I * ((v.1 * (v.2.1 + t * (v.2.2 - v.2.1)) : ℝ) : ℂ))
  have ha : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hb : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hPath : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.2.1 + p.2 * (p.1.2.2 - p.1.2.1)) :=
    ha.add (continuous_snd.mul (hb.sub ha))
  have hProduct : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      p.1.1 * (p.1.2.1 + p.2 * (p.1.2.2 - p.1.2.1))) :=
    (continuous_fst.comp continuous_fst).mul hPath
  have hF : Continuous (Function.uncurry f) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hProduct))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

private theorem bethe_bond_phase_comp_continuous {α : Type*} [TopologicalSpace α]
    (s a b : α → ℝ) (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun q => betheBondPhase (s q) (a q) (b q)) := by
  let f := fun v : ℝ × ℝ × ℝ => betheBondPhase v.1 v.2.1 v.2.2
  let g := fun q => (s q, a q, b q)
  change Continuous (f ∘ g)
  have hf : Continuous f := bethe_bond_phase_joint_continuous
  have hg : Continuous g := hs.prodMk (ha.prodMk hb)
  exact hf.comp hg

set_option maxHeartbeats 600000 in
private theorem bethe_frame_current_sq_joint_continuous {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ : ℝ) :
    Continuous (fun q : ℝ × (BetheDirection × BetheDirection) =>
      betheFrameCurrentSq basis H x n g ħ q.2 q.1) := by
  let X := fun (q : ℝ × (BetheDirection × BetheDirection)) k a =>
    betheProjectedPosition q.2.1 (x k a)
  let Y := fun (q : ℝ × (BetheDirection × BetheDirection)) k a =>
    betheProjectedPosition q.2.2 (x k a)
  let B := fun q => betheBondCurrent H (X q) (Y q) ħ q.1
  have hX (k : κ) (a : σ) : Continuous (fun q => X q k a) :=
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).inner continuous_const
  have hY (k : κ) (a : σ) : Continuous (fun q => Y q k a) :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).inner continuous_const
  have hB (a b : σ) : Continuous (fun q => B q a b) := by
    unfold B betheBondCurrent
    apply Continuous.mul continuous_const
    apply continuous_finsetSum _
    intro k _
    have hPhase : Continuous (fun q => betheBondPhase q.1 (X q k a) (X q k b)) :=
      bethe_bond_phase_comp_continuous Prod.fst (fun q => X q k a) (fun q => X q k b)
        continuous_fst (hX k a) (hX k b)
    exact (Complex.continuous_ofReal.comp ((hY k b).sub (hY k a))).mul hPhase
  have hC : Continuous (fun q => betheCoordinateTransition basis (B q) n g) := by
    simp only [betheCoordinateTransition, Matrix.mul_apply]
    apply continuous_finsetSum _
    intro b _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetSum _
    intro a _
    exact continuous_const.mul (hB a b)
  exact (Complex.continuous_normSq.comp hC).div_const _

private theorem bethe_frame_continuous_mean
    (F : ℝ → BetheDirection × BetheDirection → ℝ)
    (μ : Measure (BetheDirection × BetheDirection)) [IsProbabilityMeasure μ]
    (hJoint : Continuous (Function.uncurry F)) : Continuous (fun s => ∫ p, F s p ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hCompact : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ
      (Set.univ : Set (BetheDirection × BetheDirection))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image hJoint.norm.continuousOn
  have hSlice (s : ℝ) : Continuous (F s) :=
    hJoint.comp (continuous_const.prodMk continuous_id)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => (hSlice s).aestronglyMeasurable) ?_ (integrable_const C) ?_
  · have hNhd : Set.Icc (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hNhd] with s hs
    exact Eventually.of_forall fun p => hC ⟨(s, p), ⟨hs, Set.mem_univ p⟩, rfl⟩
  · exact Eventually.of_forall fun p => (hJoint.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem bethe_frame_mean_zero_eq {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (n g : ι) (mass ħ : ℝ) (μ : Measure (BetheDirection × BetheDirection))
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    (∫ p, betheFrameCurrentSq basis H x n g ħ p 0 ∂μ) =
      (e n - e g) / (2 * mass) *
        ((∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
          (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)) := by
  let X : κ → σ → ℝ := fun _ _ => 0
  let Y := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
  let f := fun u : BetheDirection =>
    Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ 0) n g) /
      (Fintype.card κ : ℝ)
  have hEq (p : BetheDirection × BetheDirection) :
      betheFrameCurrentSq basis H x n g ħ p 0 = f p.2 := by
    unfold betheFrameCurrentSq f
    simp only [bethe_bond_current_zero_eq_commutator, Y]
  have hf : Continuous f := by
    have hMap : Continuous (fun u : BetheDirection => ((0 : ℝ), (u, u))) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_id)
    let F := fun q : ℝ × (BetheDirection × BetheDirection) =>
      betheFrameCurrentSq basis H x n g ħ q.2 q.1
    have hCont : Continuous F := bethe_frame_current_sq_joint_continuous basis H x n g ħ
    have hc : Continuous (F ∘ fun u : BetheDirection => ((0 : ℝ), (u, u))) := hCont.comp hMap
    have hFun : (F ∘ fun u : BetheDirection => ((0 : ℝ), (u, u))) = f :=
      funext (fun u => hEq (u, u))
    rwa [hFun] at hc
  have hc := bethe_isotropic_dipole_current_strength basis H X x e n g mass ħ hMass hH hEigen
  change betheSphereMean f = _ at hc
  rw [← hc]
  simp_rw [hEq]
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, hPolarization,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (4 * Real.pi)⁻¹)]
  unfold betheSphereMean
  rw [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Averaging over paired directions preserves the uniform error and identifies the exact
dipole reference using the isotropic polarization marginal. -/
theorem bethe_frame_mean_current_sq_sub_dipole_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (n g : ι) (mass ħ R s : ℝ) (μ : Measure (BetheDirection × BetheDirection))
    [IsProbabilityMeasure μ]
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) :
    let weight := (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
      (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    |(∫ p, betheFrameCurrentSq basis H x n g ħ p s ∂μ) -
        (e n - e g) / (2 * mass) * weight| ≤
      2 * R * betheBondTransitionSize basis H x n g ħ ^ 2 * |s| / (Fintype.card κ : ℝ) := by
  intro weight
  have hZero := bethe_frame_mean_zero_eq basis H x e n g mass ħ μ hPolarization hMass hH hEigen
  change (∫ p, betheFrameCurrentSq basis H x n g ħ p 0 ∂μ) =
    (e n - e g) / (2 * mass) * weight at hZero
  rw [← hZero]
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hInt (t : ℝ) : Integrable (fun p => betheFrameCurrentSq basis H x n g ħ p t) μ :=
    ((bethe_frame_current_sq_joint_continuous basis H x n g ħ).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hInt s) (hInt 0), ← Real.norm_eq_abs]
  have hPoint (p : BetheDirection × BetheDirection) :
      ‖betheFrameCurrentSq basis H x n g ħ p s - betheFrameCurrentSq basis H x n g ħ p 0‖ ≤
        2 * R * betheBondTransitionSize basis H x n g ħ ^ 2 * |s| / (Fintype.card κ : ℝ) := by
    simpa only [Real.norm_eq_abs] using
      bethe_frame_current_sq_sub_dipole_bound basis H x n g ħ R s p hR hRadius
  have h := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hPoint)
  simpa only [MeasureTheory.probReal_univ, mul_one] using h

set_option maxHeartbeats 800000 in
/-- The finite transverse recoil integral of the exact bond current differs from the
dipole transverse kernel by an explicit integrable error on the positive recoil band. -/
theorem bethe_frame_transverse_loss_sub_dipole_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (n g : ι) (prefactor mass speed c ħ R cutoff : ℝ)
    (μ : Measure (BetheDirection × BetheDirection)) [IsProbabilityMeasure μ]
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hMass : 0 < mass) (hSpeed : 0 < speed) (hLight : speed < c) (hPlanck : 0 < ħ)
    (hGap : e g < e n) (hRange : (e n - e g) ^ 2 / (2 * mass * speed ^ 2) ≤ cutoff)
    (hH : H.IsHermitian) (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hPrefactor : 0 ≤ prefactor) (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) :
    let E := e n - e g
    let qMin := E ^ 2 / (2 * mass * speed ^ 2)
    let b := (speed / c) ^ 2
    let weight := (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
      (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    let W := betheBondTransitionSize basis H x n g ħ
    |(∫ Q in qMin..cutoff, betheTransverseBornFactor prefactor mass speed c E Q *
        ∫ p, betheFrameCurrentSq basis H x n g ħ p (Real.sqrt (2 * mass * Q) / ħ) ∂μ) -
      prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t)| ≤
      (prefactor / 2 * E * (speed ^ 2 / c ^ 4) *
        (2 * R * W ^ 2 * (Real.sqrt (2 * mass) / ħ) / (Fintype.card κ : ℝ)) /
        (1 - b) ^ 2) * (2 * ((Real.sqrt qMin)⁻¹ - (Real.sqrt cutoff)⁻¹)) := by
  intro E qMin b weight W
  let K := betheTransverseBornFactor prefactor mass speed c E
  let mean := fun s => ∫ p, betheFrameCurrentSq basis H x n g ħ p s ∂μ
  let response := fun Q => mean (Real.sqrt (2 * mass * Q) / ħ)
  let currentSq := E / (2 * mass) * weight
  let B := prefactor / 2 * E * (speed ^ 2 / c ^ 4) / (1 - b) ^ 2
  let L := 2 * R * W ^ 2 / (Fintype.card κ : ℝ)
  let S := Real.sqrt (2 * mass) / ħ
  let C := B * L * S
  have hE : 0 < E := sub_pos.mpr hGap
  have hC : 0 < c := hSpeed.trans hLight
  have hMin : 0 < qMin := by unfold qMin; positivity
  have hPos (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) : 0 < Q := by
    rw [Set.uIcc_of_le hRange] at hQ
    exact hMin.trans_le hQ.1
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hb : b < 1 := by
    unfold b
    have hRatio : speed / c < 1 := (div_lt_one hC).mpr hLight
    have hRatioPos : 0 < speed / c := div_pos hSpeed hC
    nlinarith [mul_pos (sub_pos.mpr hRatio) (by linarith : 0 < 1 + speed / c)]
  have hLightFactor : 0 < 1 - b := sub_pos.mpr hb
  have hDenom (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) :
      (1 - b) * Q ≤ Q - E ^ 2 / (2 * mass * c ^ 2) := by
    have hEq : Q - E ^ 2 / (2 * mass * c ^ 2) = Q - b * qMin := by
      unfold b qMin
      field_simp [hMass.ne', hSpeed.ne', hC.ne'] <;> ring
    rw [hEq]
    rw [Set.uIcc_of_le hRange] at hQ
    have := mul_le_mul_of_nonneg_left hQ.1 hb₀
    linarith
  have hDenomPos (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) :
      0 < Q - E ^ 2 / (2 * mass * c ^ 2) :=
    (mul_pos hLightFactor (hPos Q hQ)).trans_le (hDenom Q hQ)
  have hK (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) : 0 ≤ K Q ∧ K Q ≤ B / Q ^ 2 := by
    have hQpos := hPos Q hQ
    have hq : qMin ≤ Q := by
      rw [Set.uIcc_of_le hRange] at hQ
      exact hQ.1
    have hKinem : 0 ≤ speed ^ 2 - E ^ 2 / (2 * mass * Q) := by
      have hEq : E ^ 2 / (2 * mass * Q) = speed ^ 2 * (qMin / Q) := by
        unfold qMin
        field_simp [hMass.ne', hQpos.ne', hSpeed.ne'] <;> ring
      rw [hEq]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hQpos).mpr hq))
    have hNum : 0 ≤ prefactor / 2 * E * (speed ^ 2 / c ^ 4) := by positivity
    unfold K betheTransverseBornFactor
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (prefactor / 2 * E * (speed ^ 2 / c ^ 4)) /
          (Q - E ^ 2 / (2 * mass * c ^ 2)) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sub_le_self _ (by positivity)
      _ ≤ (prefactor / 2 * E * (speed ^ 2 / c ^ 4)) / ((1 - b) * Q) ^ 2 :=
        div_le_div_of_nonneg_left hNum (by positivity)
          (pow_le_pow_left₀ (by positivity) (hDenom Q hQ) 2)
      _ = _ := by unfold B; rw [mul_pow, div_div]
  have hContinuous : Continuous mean :=
    bethe_frame_continuous_mean _ μ (bethe_frame_current_sq_joint_continuous basis H x n g ħ)
  have hResp : Continuous response := by
    unfold response
    apply hContinuous.comp
    fun_prop
  have hKC : ContinuousOn K (Set.uIcc qMin cutoff) := by
    have hFraction : ContinuousOn (fun Q : ℝ => E ^ 2 / (2 * mass * Q)) (Set.uIcc qMin cutoff) :=
      continuousOn_const.div (continuous_const.mul continuous_id).continuousOn (fun Q hQ =>
        (mul_pos (by positivity : 0 < 2 * mass) (hPos Q hQ)).ne')
    have hNum : ContinuousOn (fun Q : ℝ => prefactor / 2 * E *
        ((speed ^ 2 - E ^ 2 / (2 * mass * Q)) / c ^ 4)) (Set.uIcc qMin cutoff) :=
      ((continuousOn_const.sub hFraction).div_const (c ^ 4)).const_mul (prefactor / 2 * E)
    have hDen : Continuous (fun Q : ℝ => (Q - E ^ 2 / (2 * mass * c ^ 2)) ^ 2) :=
      (continuous_id.sub continuous_const).pow 2
    exact hNum.div hDen.continuousOn (fun Q hQ => pow_ne_zero 2 (hDenomPos Q hQ).ne')
  have hIntExact : IntervalIntegrable (fun Q => K Q * response Q) volume qMin cutoff :=
    (hKC.mul hResp.continuousOn).intervalIntegrable
  have hIntDipole : IntervalIntegrable (fun Q => K Q * currentSq) volume qMin cutoff :=
    (hKC.mul continuousOn_const).intervalIntegrable
  have hIntBound : IntervalIntegrable (fun Q => C / (Q * Real.sqrt Q)) volume qMin cutoff := by
    have hDen : Continuous (fun Q : ℝ => Q * Real.sqrt Q) :=
      continuous_id.mul Real.continuous_sqrt
    exact (continuousOn_const.div hDen.continuousOn
      (fun Q hQ => mul_ne_zero (hPos Q hQ).ne' (Real.sqrt_pos.2 (hPos Q hQ)).ne')).intervalIntegrable
  have hMajor (Q : ℝ) (hQ : Q ∈ Set.Ioc qMin cutoff) :
      ‖K Q * response Q - K Q * currentSq‖ ≤ C / (Q * Real.sqrt Q) := by
    have hQU : Q ∈ Set.uIcc qMin cutoff := by
      rw [Set.uIcc_of_le hRange]
      exact ⟨hQ.1.le, hQ.2⟩
    have hQpos := hPos Q hQU
    have hSqrt := Real.sqrt_pos.2 hQpos
    have hPhase : |Real.sqrt (2 * mass * Q) / ħ| = S * Real.sqrt Q := by
      unfold S
      rw [abs_of_nonneg (by positivity), Real.sqrt_mul (by positivity : 0 ≤ 2 * mass)]
      ring
    have hDiff := bethe_frame_mean_current_sq_sub_dipole_bound basis H x e n g mass ħ R
      (Real.sqrt (2 * mass * Q) / ħ) μ hPolarization hMass.ne' hH hEigen hR hRadius
    change |response Q - currentSq| ≤ _ at hDiff
    rw [hPhase] at hDiff
    have hDiff' : |response Q - currentSq| ≤ L * S * Real.sqrt Q := by
      refine hDiff.trans_eq ?_
      unfold L W
      ring
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hK Q hQU).1]
    refine (mul_le_mul (hK Q hQU).2 hDiff' (abs_nonneg _) ((hK Q hQU).1.trans (hK Q hQU).2)).trans_eq ?_
    unfold C
    have hPow : Q ^ 2 = Q * (Real.sqrt Q) ^ 2 := by rw [Real.sq_sqrt hQpos.le, pow_two]
    rw [hPow]
    field_simp [hQpos.ne', hSqrt.ne'] <;> ring
  have hBoundIntegral : (∫ Q in qMin..cutoff, C / (Q * Real.sqrt Q)) =
      C * (2 * ((Real.sqrt qMin)⁻¹ - (Real.sqrt cutoff)⁻¹)) := by
    have hd (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) :
        HasDerivAt (fun t : ℝ => (-2 * C) * (Real.sqrt t)⁻¹) (C / (Q * Real.sqrt Q)) Q := by
      have hQpos := hPos Q hQ
      have hSqrt := Real.sqrt_pos.2 hQpos
      convert ((Real.hasDerivAt_sqrt hQpos.ne').inv hSqrt.ne').const_mul (-2 * C) using 1
      have hProduct : Q * Real.sqrt Q = (Real.sqrt Q) ^ 2 * Real.sqrt Q := by
        rw [Real.sq_sqrt hQpos.le]
      rw [hProduct]
      field_simp [hSqrt.ne'] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hIntBound]
    ring
  have hDipole := bethe_transverse_current_integral_eq prefactor mass speed c E cutoff
    weight currentSq hMass hSpeed hLight hE hRange rfl
  change (∫ Q in qMin..cutoff, _) =
    prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t) at hDipole
  have hReference : (∫ Q in qMin..cutoff, K Q * currentSq) =
      prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t) := by
    rw [← hDipole]
    apply intervalIntegral.integral_congr
    intro Q _
    unfold K betheTransverseBornFactor
    ring
  change |(∫ Q in qMin..cutoff, K Q * response Q) -
    prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t)| ≤ _
  rw [← hReference, ← intervalIntegral.integral_sub hIntExact hIntDipole, ← Real.norm_eq_abs]
  have hErr := intervalIntegral.norm_integral_le_of_norm_le hRange
    (Eventually.of_forall hMajor) hIntBound
  rw [hBoundIntegral] at hErr
  convert hErr using 1
  unfold C B L S
  ring

end Coelestis.NuclearPhysics
