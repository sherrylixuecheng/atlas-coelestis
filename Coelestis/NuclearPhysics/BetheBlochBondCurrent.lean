import Coelestis.NuclearPhysics.BetheBlochOrientationAverage
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# NP-20 · Microscopic finite-coordinate current and transverse dipole response

In a finite configuration basis the Hamiltonian matrix element `H a b` couples two
configurations. Each electron contributes its displacement along a straight bond from
configuration `a` to `b`, with the Fourier phase integrated along that bond. `X` denotes
position projected onto the momentum direction, `Y` onto the current probe direction.
The Fourier convention is `exp(+i s X)` with `s = |q|/ħ`. Thus `i s J_parallel`
is the positive-frequency Heisenberg derivative of the number density. Charge factors
are external to this number current. A Hermitian `H` and its eigenvector equation link
the configuration matrices to the same energy-state basis as the longitudinal response.

At zero wave number the component current is `i[H,D]/ħ`. Its transition matrix element
uses the same Cartesian dipole `D` and the excitation gap. In an isotropic ensemble
a single polarization, selected by the transverse projectile velocity, gives the
orientation-averaged strength; the squared norm of the full two-component transverse
current would have a different factor. In the leading small-recoil Coulomb-gauge Born
model the squared propagator and `|v_perp|²/c⁴` combine with this strength to give the
existing transverse kernel after `t = Qmin/Q`. The supplied Born prefactor and neglect
of recoil corrections are the conventions of Ahlen, Sec. III.C, Eqs. III.12–14
(<https://escholarship.org/uc/item/88j8m6qz>). The choice of straight bonds is explicit.
No claim is made here about a continuum current, magnetic spin terms, finite-momentum
accuracy of the transverse dipole approximation, or hard-transfer matching.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Filter
open scoped BigOperators Interval Topology RealInnerProductSpace

/-- Fourier phase averaged along the straight bond between the projected coordinates. -/
noncomputable def betheBondPhase (s a b : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * ((s * (a + t * (b - a)) : ℝ) : ℂ))

/-- Number-current matrix. The wave vector probes `X`; the component measured is along `Y`. -/
noncomputable def betheBondCurrent {κ σ : Type*} [Fintype κ]
    (H : Matrix σ σ ℂ) (X Y : κ → σ → ℝ) (ħ s : ℝ) : Matrix σ σ ℂ :=
  fun a b => Complex.I / (ħ : ℂ) * H a b *
    ∑ k, ((Y k b - Y k a : ℝ) : ℂ) * betheBondPhase s (X k a) (X k b)

/-- A configuration-basis observable between supplied energy eigenvectors. -/
noncomputable def betheCoordinateTransition {ι σ : Type*} [Fintype σ]
    (basis : Matrix σ ι ℂ) (O : Matrix σ σ ℂ) : Matrix ι ι ℂ :=
  basisᴴ * O * basis

private theorem bethe_bond_phase_endpoints (s a b : ℝ) :
    Complex.I * (s : ℂ) * ((b - a : ℝ) : ℂ) * betheBondPhase s a b =
      Complex.exp (Complex.I * ((s * b : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((s * a : ℝ) : ℂ)) := by
  let c := Complex.I * (s : ℂ) * ((b - a : ℝ) : ℂ)
  let f := fun t : ℝ => Complex.exp (Complex.I * ((s * (a + t * (b - a)) : ℝ) : ℂ))
  have hDeriv (t : ℝ) : HasDerivAt f (c * f t) t := by
    have hLine : HasDerivAt (fun u : ℝ => a + u * (b - a)) (b - a) t := by
      simpa only [id, one_mul] using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    have hCast : HasDerivAt (fun u : ℝ => ((a + u * (b - a) : ℝ) : ℂ)) ((b - a : ℝ) : ℂ) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.real_smul, mul_one,
        Function.comp_def] using
        (Complex.ofRealCLM.hasDerivAt (x := a + t * (b - a))).scomp t hLine
    simpa only [f, c, Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm] using
      (hCast.const_mul (Complex.I * (s : ℂ))).cexp
  have hInt : IntervalIntegrable (fun t => c * f t) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t) hInt
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hEnd : a + 1 * (b - a) = b := by ring
  simpa only [betheBondPhase, f, c, hEnd, zero_mul, add_zero] using hFTC

private theorem bethe_transition_diagonal {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (d : σ → ℂ) (n g : ι) :
    betheCoordinateTransition basis (diagonal d) n g =
      ∑ a, (star (basis a n) * basis a g) * d a := by
  unfold betheCoordinateTransition
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

private theorem bethe_transition_commutator {ι σ : Type*}
    [Fintype ι] [Fintype σ] [DecidableEq ι]
    (basis : Matrix σ ι ℂ) (H O : Matrix σ σ ℂ) (e : ι → ℝ) (n g : ι) (c : ℂ)
    (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    betheCoordinateTransition basis (c • (H * O - O * H)) n g =
      c * ((e n : ℂ) - (e g : ℂ)) * betheCoordinateTransition basis O n g := by
  let E := diagonal (fun j => (e j : ℂ))
  change H * basis = basis * E at hEigen
  have hE : Eᴴ = E := by
    simp [E, diagonal_conjTranspose, Complex.star_def]
  have hLeft : basisᴴ * H = E * basisᴴ := by
    simpa only [Matrix.conjTranspose_mul, hH.eq, hE] using
      congrArg Matrix.conjTranspose hEigen
  have hL : basisᴴ * (H * O) * basis = E * (basisᴴ * O * basis) := by
    rw [← Matrix.mul_assoc basisᴴ H, hLeft]
    simp only [Matrix.mul_assoc]
  have hR : basisᴴ * (O * H) * basis = (basisᴴ * O * basis) * E := by
    simp only [Matrix.mul_assoc, hEigen]
  unfold betheCoordinateTransition
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hL, hR,
    Matrix.smul_apply, Matrix.sub_apply]
  change c * ((E * (basisᴴ * O * basis)) n g - ((basisᴴ * O * basis) * E) n g) = _
  unfold E
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The longitudinal straight-bond current obeys exact transition continuity with the
plane-wave density, for every wave number including zero. -/
theorem bethe_bond_current_continuity {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X : κ → σ → ℝ) (e : ι → ℝ)
    (n g : ι) (ħ s : ℝ) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    Complex.I * (s : ℂ) * betheCoordinateTransition basis (betheBondCurrent H X X ħ s) n g =
      (Complex.I / (ħ : ℂ)) * ((e n : ℂ) - (e g : ℂ)) * betheCoordinateDensity basis X n g s := by
  let ρ : Matrix σ σ ℂ := diagonal (fun a =>
    ∑ k, Complex.exp (Complex.I * ((s * X k a : ℝ) : ℂ)))
  have hDensity : betheCoordinateTransition basis ρ n g = betheCoordinateDensity basis X n g s := by
    unfold ρ
    rw [bethe_transition_diagonal]
    simp only [betheCoordinateDensity, Finset.mul_sum]
    exact Finset.sum_comm
  have hMatrix :
      (Complex.I * (s : ℂ)) • betheBondCurrent H X X ħ s =
        (Complex.I / (ħ : ℂ)) • (H * ρ - ρ * H) := by
    ext a b
    simp only [betheBondCurrent, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      ρ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc
      _ = ∑ k, (Complex.I / (ħ : ℂ) * H a b) *
          (Complex.I * (s : ℂ) * ((X k b - X k a : ℝ) : ℂ) * betheBondPhase s (X k a) (X k b)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      _ = _ := by
        simp_rw [bethe_bond_phase_endpoints]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        ring
  have h := bethe_transition_commutator basis H ρ e n g (Complex.I / (ħ : ℂ)) hH hEigen
  rw [← hMatrix, hDensity] at h
  simpa only [betheCoordinateTransition, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul] using h

/-- At zero wave number the bond current is the Heisenberg position derivative. -/
theorem bethe_bond_current_zero_eq_commutator {κ σ : Type*}
    [Fintype κ] [Fintype σ] [DecidableEq σ]
    (H : Matrix σ σ ℂ) (X Y : κ → σ → ℝ) (ħ : ℝ) :
    let D := diagonal (fun a => ∑ k, (Y k a : ℂ))
    betheBondCurrent H X Y ħ 0 = (Complex.I / (ħ : ℂ)) • (H * D - D * H) := by
  intro D
  have hPhase (a b : ℝ) : betheBondPhase 0 a b = 1 := by
    simp [betheBondPhase, intervalIntegral.integral_const, Complex.real_smul]
  ext a b
  simp only [betheBondCurrent, hPhase, mul_one, D, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_sub,
    Finset.sum_sub_distrib]
  ring

/-- The zero-wave-number transition current is the excitation frequency times the
same projected dipole element, with the factor i from the Fourier convention. -/
theorem bethe_bond_current_zero_transition {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X Y : κ → σ → ℝ) (e : ι → ℝ)
    (n g : ι) (ħ : ℝ) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    betheCoordinateTransition basis (betheBondCurrent H X Y ħ 0) n g =
      (Complex.I / (ħ : ℂ)) * ((e n : ℂ) - (e g : ℂ)) *
        (∑ k, betheCoordinatePosition basis (Y k)) n g := by
  rw [bethe_bond_current_zero_eq_commutator]
  rw [bethe_transition_commutator basis H _ e n g _ hH hEigen]
  have hPos : betheCoordinateTransition basis (diagonal (fun a => ∑ k, (Y k a : ℂ))) n g =
      (∑ k, betheCoordinatePosition basis (Y k)) n g := by
    rw [bethe_transition_diagonal]
    simp only [Matrix.sum_apply, betheCoordinatePosition, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hPos]

/-- The isotropic square of one current component per electron is ΔE/(2m) times
the same per-electron oscillator strength used in the orientation-averaged dipole model. -/
theorem bethe_isotropic_dipole_current_strength {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X : κ → σ → ℝ)
    (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (n g : ι) (mass ħ : ℝ)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    let Y := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
    betheSphereMean (fun u =>
      Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ 0) n g) /
        (Fintype.card κ : ℝ)) =
      (e n - e g) / (2 * mass) *
        ((∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
          (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) /
          3 / (Fintype.card κ : ℝ)) := by
  intro Y
  let strength := fun u : BetheDirection =>
    Coelestis.Spectroscopy.oscillatorStrength mass ħ e
      (∑ k, betheCoordinatePosition basis (Y u k)) g n
  have hSq (u : BetheDirection) :
      Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ 0) n g) =
        (e n - e g) / (2 * mass) * strength u := by
    rw [bethe_bond_current_zero_transition basis H X (Y u) e n g ħ hH hEigen,
      Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_I,
      Complex.normSq_ofReal, ← Complex.ofReal_sub, Complex.normSq_ofReal]
    unfold strength Coelestis.Spectroscopy.oscillatorStrength
    by_cases hPlanck : ħ = 0
    · simp [hPlanck]
    · field_simp [hMass, hPlanck] <;> ring
  simp_rw [hSq]
  have hIntegral (a : ℝ) :
      betheSphereMean (fun u => a * strength u / (Fintype.card κ : ℝ)) =
        a * (betheSphereMean strength / (Fintype.card κ : ℝ)) := by
    simp only [betheSphereMean, integral_div, integral_const_mul]
    ring
  rw [hIntegral]
  have hStrength : betheSphereMean strength =
      (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 :=
    bethe_orientation_averaged_oscillator_strength basis x e g n mass ħ
  rw [hStrength]

private theorem bethe_sphere_mean_tendsto_zero (F : ℝ → BetheDirection → ℝ)
    (hJoint : Continuous (Function.uncurry F)) :
    Tendsto (fun s => betheSphereMean (F s)) (𝓝 (0 : ℝ)) (𝓝 (betheSphereMean (F 0))) := by
  have hSlice (s : ℝ) : Continuous (F s) := by
    have hMap : Continuous (fun u : BetheDirection => (s, u)) :=
      continuous_const.prodMk continuous_id
    exact hJoint.comp hMap
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hCompact : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set BetheDirection)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image hJoint.norm.continuousOn
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  have hInt : Tendsto (fun s => ∫ u, F s u ∂μ) (𝓝 (0 : ℝ)) (𝓝 (∫ u, F 0 u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun s => (hSlice s).aestronglyMeasurable) ?_ (integrable_const C) ?_
    · have hNhd : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        Icc_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hNhd] with s hs
      exact Eventually.of_forall fun u =>
        hC ⟨(s, u), ⟨hs, Set.mem_univ u⟩, rfl⟩
    · refine Eventually.of_forall (fun u => ?_)
      have hMap : Continuous (fun s : ℝ => (s, u)) := continuous_id.prodMk continuous_const
      have hc : Continuous (fun s => F s u) := hJoint.comp hMap
      exact hc.continuousAt
  exact hInt.div_const (4 * Real.pi)

set_option maxHeartbeats 600000 in
/-- The isotropic finite-wave-number current response tends to the same one-polarization
dipole strength. The sphere integral passes to the limit on a compact wave-number interval. -/
theorem bethe_isotropic_current_tendsto_dipole {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X : κ → σ → ℝ)
    (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (n g : ι) (mass ħ : ℝ)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    let Y := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
    Tendsto (fun s => betheSphereMean (fun u =>
      Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ s) n g) /
        (Fintype.card κ : ℝ))) (𝓝 (0 : ℝ))
      (𝓝 ((e n - e g) / (2 * mass) *
        ((∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
          (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) /
          3 / (Fintype.card κ : ℝ)))) := by
  intro Y
  let F := fun (s : ℝ) (u : BetheDirection) =>
    Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ s) n g) /
      (Fintype.card κ : ℝ)
  have hPhase (a b : ℝ) : Continuous (fun s => betheBondPhase s a b) := by
    unfold betheBondPhase
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  have hY (k : κ) (a : σ) : Continuous (fun p : ℝ × BetheDirection => Y p.2 k a) := by
    unfold Y betheProjectedPosition
    exact (continuous_subtypeVal.comp continuous_snd).inner continuous_const
  have hJoint : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    apply Continuous.div_const
    apply Complex.continuous_normSq.comp
    simp only [betheCoordinateTransition, Matrix.mul_apply, betheBondCurrent]
    apply continuous_finsetSum _
    intro a _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetSum _
    intro d _
    apply Continuous.mul continuous_const
    apply Continuous.mul continuous_const
    apply continuous_finsetSum _
    intro k _
    have hPhase' := (hPhase (X k d) (X k a)).comp
      (continuous_fst : Continuous (Prod.fst : ℝ × BetheDirection → ℝ))
    exact (Complex.continuous_ofReal.comp ((hY k a).sub (hY k d))).mul hPhase'
  have hMean := bethe_sphere_mean_tendsto_zero F hJoint
  change Tendsto (fun s => betheSphereMean (F s)) _ _
  have hZero := bethe_isotropic_dipole_current_strength basis H X x e n g mass ħ hMass hH hEigen
  change betheSphereMean (F 0) = _ at hZero
  rw [hZero] at hMean
  exact hMean

/-- The supplied small-recoil Coulomb-gauge Born factor, with the dipole current square,
equals the scalar transverse kernel times the absolute Jacobian of t = Qmin/Q. -/
theorem bethe_transverse_current_recoil_eq (prefactor mass speed c E Q weight currentSq : ℝ)
    (hMass : 0 < mass) (hSpeed : 0 < speed) (hLight : speed < c) (hE : 0 < E)
    (hRecoil : E ^ 2 / (2 * mass * speed ^ 2) ≤ Q)
    (hCurrent : currentSq = E / (2 * mass) * weight) :
    let qMin := E ^ 2 / (2 * mass * speed ^ 2)
    let b := (speed / c) ^ 2
    let vPerpSq := speed ^ 2 - E ^ 2 / (2 * mass * Q)
    let photonDenom := Q - E ^ 2 / (2 * mass * c ^ 2)
    prefactor / 2 * E * (vPerpSq / c ^ 4) * currentSq / photonDenom ^ 2 =
      prefactor / 2 * weight * betheTransverseDipoleKernel b (qMin / Q) * (qMin / Q ^ 2) := by
  intro qMin b vPerpSq photonDenom
  have hC : 0 < c := hSpeed.trans hLight
  have hMin : 0 < qMin := by unfold qMin; positivity
  have hQ : 0 < Q := hMin.trans_le hRecoil
  have hb : b < 1 := by
    unfold b
    have hRatio : speed / c < 1 := (div_lt_one hC).mpr hLight
    have hRatioPos : 0 < speed / c := div_pos hSpeed hC
    nlinarith [mul_pos (sub_pos.mpr hRatio) (by linarith : 0 < 1 + speed / c)]
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have ht : qMin / Q ≤ 1 := div_le_one hQ |>.mpr hRecoil
  have hFactor : 0 < 1 - b * (qMin / Q) :=
    sub_pos.mpr ((mul_le_of_le_one_right hb₀ ht).trans_lt hb)
  have hDenom : photonDenom = Q * (1 - b * (qMin / Q)) := by
    unfold photonDenom b qMin
    field_simp [hMass.ne', hSpeed.ne', hC.ne', hQ.ne'] <;> ring
  have hPerp : vPerpSq = speed ^ 2 * (1 - qMin / Q) := by
    unfold vPerpSq qMin
    field_simp [hMass.ne', hSpeed.ne', hQ.ne'] <;> ring
  have hScale : E ^ 2 / (2 * mass) * (speed ^ 2 / c ^ 4) = b ^ 2 * qMin := by
    unfold b qMin
    field_simp [hMass.ne', hSpeed.ne', hC.ne'] <;> ring
  rw [hCurrent, hDenom, hPerp, betheTransverseDipoleKernel]
  calc
    _ = (prefactor / 2 * weight * (E ^ 2 / (2 * mass) * (speed ^ 2 / c ^ 4)) *
        (1 - qMin / Q)) / (Q * (1 - b * (qMin / Q))) ^ 2 := by ring
    _ = _ := by
      rw [hScale, mul_pow]
      field_simp [hFactor.ne', hQ.ne'] <;> ring

/-- Changing variables in the finite recoil interval gives the same weighted integral
as the transverse endpoint estimate, without extending the upper recoil cutoff. -/
theorem bethe_transverse_current_integral_eq (prefactor mass speed c E cutoff weight currentSq : ℝ)
    (hMass : 0 < mass) (hSpeed : 0 < speed) (hLight : speed < c) (hE : 0 < E)
    (hRange : E ^ 2 / (2 * mass * speed ^ 2) ≤ cutoff)
    (hCurrent : currentSq = E / (2 * mass) * weight) :
    let qMin := E ^ 2 / (2 * mass * speed ^ 2)
    let b := (speed / c) ^ 2
    (∫ Q in qMin..cutoff,
      prefactor / 2 * E * ((speed ^ 2 - E ^ 2 / (2 * mass * Q)) / c ^ 4) * currentSq /
        (Q - E ^ 2 / (2 * mass * c ^ 2)) ^ 2) =
      prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t) := by
  intro qMin b
  let kernel := betheTransverseDipoleKernel b
  have hMin : 0 < qMin := by unfold qMin; positivity
  have hPos (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) : 0 < Q := by
    rw [Set.uIcc_of_le hRange] at hQ
    exact hMin.trans_le hQ.1
  have hC := hSpeed.trans hLight
  have hb : b < 1 := by
    unfold b
    have hRatio : speed / c < 1 := (div_lt_one hC).mpr hLight
    have hRatioPos : 0 < speed / c := div_pos hSpeed hC
    nlinarith [mul_pos (sub_pos.mpr hRatio) (by linarith : 0 < 1 + speed / c)]
  have hDeriv (Q : ℝ) (hQ : Q ∈ Set.uIcc qMin cutoff) :
      HasDerivAt (fun u : ℝ => qMin / u) (-(qMin / Q ^ 2)) Q := by
    convert (hasDerivAt_inv (hPos Q hQ).ne').const_mul qMin using 1 <;>
      simp [div_eq_mul_inv, neg_mul, mul_neg]
  have hContDeriv : ContinuousOn (fun Q => -(qMin / Q ^ 2)) (Set.uIcc qMin cutoff) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun Q hQ => pow_ne_zero 2 (hPos Q hQ).ne')).neg
  have hContKernel : ContinuousOn kernel ((fun Q => qMin / Q) '' Set.uIcc qMin cutoff) := by
    have hNum : Continuous (fun t : ℝ => b ^ 2 * (1 - t)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hDen : Continuous (fun t : ℝ => (1 - b * t) ^ 2) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).pow 2
    refine hNum.continuousOn.div hDen.continuousOn ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQle : qMin ≤ Q := by
      rw [Set.uIcc_of_le hRange] at hQ
      exact hQ.1
    have ht : qMin / Q ≤ 1 := (div_le_one (hPos Q hQ)).mpr hQle
    exact pow_ne_zero 2 (sub_pos.mpr
      ((mul_le_of_le_one_right (show 0 ≤ b by unfold b; positivity) ht).trans_lt hb)).ne'
  have hSub := intervalIntegral.integral_comp_mul_deriv' hDeriv hContDeriv hContKernel
  have hFlip : (∫ Q in qMin..cutoff, kernel (qMin / Q) * (qMin / Q ^ 2)) =
      ∫ t in qMin / cutoff..1, kernel t := by
    simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, div_self hMin.ne',
      intervalIntegral.integral_symm (qMin / cutoff) 1] at hSub
    exact neg_injective hSub
  change _ = prefactor / 2 * weight * (∫ t in qMin / cutoff..1, kernel t)
  rw [← hFlip, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro Q hQ
  rw [Set.uIcc_of_le hRange] at hQ
  simpa only [kernel, qMin, b, mul_assoc] using
    bethe_transverse_current_recoil_eq prefactor mass speed c E Q weight currentSq
      hMass hSpeed hLight hE hQ.1 hCurrent

end Coelestis.NuclearPhysics
