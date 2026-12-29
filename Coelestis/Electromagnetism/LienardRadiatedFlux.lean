import Coelestis.Electromagnetism.LienardWiechertFields
import Coelestis.Electromagnetism.LienardPower
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Conjectures.PerdewSunFx.N2Bridge.SphereProjection
import LiebThirring.Electrostatics.Sphere

/-!
# Liénard power from the retarded radiation flux (EL-79)

In vacuum SI units, sample the fields of a uniformly subluminal point charge at radius
`R` and reception time `s + R/c` for fixed source time `s` and unit direction `n`.
The limit of `R² S·n` gives the received power per solid angle. The derivative of
arrival time with respect to emission time at the fixed detector is
`κ = 1 − n·v/c`, giving the emitted angular power by multiplication by `κ`.
The exact sphere integral of the resulting radiation term equals `lienardPower`
for arbitrary directions of velocity and acceleration, including zero velocity.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology Matrix Pointwise

namespace Coelestis.Electromagnetism

/-- The light-cone arrival-time factor at an observation direction. -/
noncomputable def lienardAngularKappa (c : ℝ) (n v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - ⟪n, v⟫_ℝ / c

/-- The coefficient of the inverse-distance electric acceleration field. -/
noncomputable def lienardRadiationAmplitude (q ε₀ c : ℝ)
    (n v a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (q / (4 * Real.pi * ε₀ * c ^ 2 * lienardAngularKappa c n v ^ 3)) •
    lwCross n (lwCross (n - c⁻¹ • v) a)

/-- Angular radiation power per unit reception time at the detector. -/
noncomputable def lienardObservedAngularFlux (q ε₀ c : ℝ)
    (n v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε₀ * c * ‖lienardRadiationAmplitude q ε₀ c n v a‖ ^ 2

/-- Angular radiation power per unit emission time, with a fifth power of the
light-cone factor in the denominator. -/
noncomputable def lienardEmittedAngularFlux (q ε₀ c : ℝ)
    (n v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q ^ 2 / (16 * Real.pi ^ 2 * ε₀ * c ^ 3)) *
    (‖lwCross n (lwCross (n - c⁻¹ • v) a)‖ ^ 2 / lienardAngularKappa c n v ^ 5)

private abbrev FluxVector := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev FluxSphere := Metric.sphere (0 : FluxVector) 1

private theorem flux_inner_eq_dot (u v : FluxVector) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem flux_cross_triple (n d a : FluxVector) :
    lwCross n (lwCross d a) = ⟪n, a⟫_ℝ • d - ⟪n, d⟫_ℝ • a := by
  rw [flux_inner_eq_dot, flux_inner_eq_dot, dotProduct_comm n.ofLp d.ofLp]
  change WithLp.toLp 2 (n.ofLp ⨯₃ (d.ofLp ⨯₃ a.ofLp)) = _
  rw [cross_cross_eq_smul_sub_smul']
  rfl

private theorem flux_cross_smul_right (n a : FluxVector) (r : ℝ) :
    lwCross n (r • a) = r • lwCross n a := by
  change WithLp.toLp 2 (crossProduct n.ofLp (r • a.ofLp)) = _
  rw [map_smul]
  rfl

private noncomputable def transverseFluxField (n E : FluxVector) : FluxVector :=
  E - ⟪n, E⟫_ℝ • n

private theorem transverseFluxField_add (n E F : FluxVector) :
    transverseFluxField n (E + F) = transverseFluxField n E + transverseFluxField n F := by
  simp only [transverseFluxField, inner_add_right, add_smul]
  abel

private theorem transverseFluxField_smul (n E : FluxVector) (r : ℝ) :
    transverseFluxField n (r • E) = r • transverseFluxField n E := by
  simp only [transverseFluxField, real_inner_smul_right, smul_sub, smul_smul]

private theorem flux_radial_poynting (ε₀ c : ℝ) (hc : c ≠ 0) (n E : FluxVector)
    (hn : ‖n‖ = 1) :
    ⟪poyntingVector ε₀ c E (c⁻¹ • lwCross n E), n⟫_ℝ =
      ε₀ * c * ‖transverseFluxField n E‖ ^ 2 := by
  have hNN : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  change ⟪(ε₀ * c ^ 2) • lwCross E (c⁻¹ • lwCross n E), n⟫_ℝ = _
  rw [flux_cross_smul_right, flux_cross_triple, smul_smul, real_inner_smul_left]
  have hCoeff : ε₀ * c ^ 2 * c⁻¹ = ε₀ * c := by field_simp [hc] <;> ring
  rw [hCoeff]
  simp only [transverseFluxField, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hNN, real_inner_comm E n]
  ring

private theorem flux_acceleration_transverse (q ε₀ c : ℝ) (n v a : FluxVector) :
    ⟪n, lienardRadiationAmplitude q ε₀ c n v a⟫_ℝ = 0 := by
  rw [lienardRadiationAmplitude, flux_cross_triple, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private theorem flux_kappa_positive {c : ℝ} (hc : 0 < c) {n v : FluxVector}
    (hn : ‖n‖ = 1) (hv : ‖v‖ < c) : 0 < lienardAngularKappa c n v := by
  have hInner : ⟪n, v⟫_ℝ ≤ ‖v‖ := by simpa [hn] using real_inner_le_norm n v
  exact sub_pos.mpr ((div_lt_one hc).mpr (hInner.trans_lt hv))

/-- The received far-field flux, the fixed-detector arrival-time Jacobian,
and the resulting conversion to emitted angular power. -/
theorem lienard_radial_flux_and_arrival (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (s q : ℝ)
    {c ε₀ : ℝ} {k : ℝ≥0} (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) s) :
    let v := deriv z s
    let a := deriv (deriv z) s
    let xR := fun R : ℝ => z s + R • n
    let tR := fun R : ℝ => s + R / c
    Tendsto (fun R : ℝ => R ^ 2 *
      ⟪poyntingVector ε₀ c (lwElectricField z (xR R) c ε₀ q (tR R))
          (lwMagneticField z (xR R) c ε₀ q (tR R)), n⟫_ℝ)
      atTop (𝓝 (lienardObservedAngularFlux q ε₀ c n v a)) ∧
      (∀ R > 0, lwRetardedTime z (xR R) c (tR R) = s ∧
        HasDerivAt (lwArrivalTime z (xR R) c) (lienardAngularKappa c n v) s) ∧
      lienardAngularKappa c n v * lienardObservedAngularFlux q ε₀ c n v a =
        lienardEmittedAngularFlux q ε₀ c n v a := by
  let v := deriv z s
  let a := deriv (deriv z) s
  let xR (R : ℝ) := z s + R • n
  let tR (R : ℝ) := s + R / c
  let κ := lienardAngularKappa c n v
  let C := q / (4 * Real.pi * ε₀)
  let V := (C * (1 - ‖v‖ ^ 2 / c ^ 2) / κ ^ 3) • (n - c⁻¹ • v)
  let A := lienardRadiationAmplitude q ε₀ c n v a
  let E (R : ℝ) := lwElectricField z (xR R) c ε₀ q (tR R)
  let B (R : ℝ) := lwMagneticField z (xR R) c ε₀ q (tR R)
  have hv : ‖v‖ < c := (norm_deriv_le_of_lipschitz hz).trans_lt hk
  have hκ : 0 < κ := flux_kappa_positive hc hn hv
  have hDisplacement (R : ℝ) : xR R - z s = R • n := by
    simp [xR, add_comm]
  have hDistance (R : ℝ) (hR : 0 < R) : ‖xR R - z s‖ = R := by
    rw [hDisplacement, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn, mul_one]
  have hRet (R : ℝ) (hR : 0 < R) : lwRetardedTime z (xR R) c (tR R) = s := by
    have ht : tR R = lwArrivalTime z (xR R) c s := by
      change s + R / c = s + ‖xR R - z s‖ / c
      rw [hDistance R hR]
    rw [ht]
    exact lwRetardedTime_lwArrivalTime z (xR R) hc hk hz s
  have hOff (R : ℝ) (hR : 0 < R) : xR R ≠ z s := by
    intro h
    have hDist := hDistance R hR
    rw [h, sub_self, norm_zero] at hDist
    exact hR.ne' hDist.symm
  have hJacobian (R : ℝ) (hR : 0 < R) :
      HasDerivAt (lwArrivalTime z (xR R) c) κ s := by
    have hArrival := (lw_arrival_time_derivative z (xR R) hc hk hz (hd s) (hOff R hR)).1
    refine hArrival.congr_deriv ?_
    rw [hDistance R hR, hDisplacement, real_inner_smul_left]
    change 1 - R * ⟪n, v⟫_ℝ / (c * R) = 1 - ⟪n, v⟫_ℝ / c
    field_simp [hc.ne', hR.ne'] <;> ring

  have hAmplitude : A = (C / (c ^ 2 * κ ^ 3)) • lwCross n (lwCross (n - c⁻¹ • v) a) := by
    unfold A lienardRadiationAmplitude
    change (q / (4 * Real.pi * ε₀ * c ^ 2 * κ ^ 3)) • _ = _
    congr 1
    unfold C
    field_simp [Real.pi_ne_zero, hε₀.ne', hc.ne', hκ.ne'] <;> ring
  have hFields (R : ℝ) (hR : 0 < R) :
      E R = R⁻¹ ^ 2 • V + R⁻¹ • A ∧ B R = c⁻¹ • lwCross n (E R) := by
    have hAccel : DifferentiableAt ℝ (deriv z) (lwRetardedTime z (xR R) c (tR R)) := by
      rw [hRet R hR]
      exact hd2
    have hOutside : xR R ≠ z (lwRetardedTime z (xR R) c (tR R)) := by
      rw [hRet R hR]
      exact hOff R hR
    have h := lw_electric_magnetic_fields z (xR R) q hc hε₀ hk hz hd hAccel hOutside
    have hN : ‖xR R - z s‖⁻¹ • (xR R - z s) = n := by
      rw [hDistance R hR, hDisplacement, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    dsimp only at h
    rw [hRet R hR, hN, hDistance R hR] at h
    change E R = (C * (1 - ‖v‖ ^ 2 / c ^ 2) / (κ ^ 3 * R ^ 2)) • (n - c⁻¹ • v) +
      (C / (c ^ 2 * κ ^ 3 * R)) • lwCross n (lwCross (n - c⁻¹ • v) a) ∧
      B R = c⁻¹ • lwCross n (E R) at h
    refine ⟨h.1.trans ?_, h.2⟩
    rw [hAmplitude]
    unfold V
    change _ = R⁻¹ ^ 2 • ((C * (1 - ‖v‖ ^ 2 / c ^ 2) / κ ^ 3) • (n - c⁻¹ • v)) +
      R⁻¹ • ((C / (c ^ 2 * κ ^ 3)) • lwCross n (lwCross (n - c⁻¹ • v) a))
    rw [smul_smul, smul_smul]
    have hV : C * (1 - ‖v‖ ^ 2 / c ^ 2) / (κ ^ 3 * R ^ 2) =
        R⁻¹ ^ 2 * (C * (1 - ‖v‖ ^ 2 / c ^ 2) / κ ^ 3) := by
      field_simp [hκ.ne', hR.ne', hc.ne'] <;> ring
    have hA : C / (c ^ 2 * κ ^ 3 * R) = R⁻¹ * (C / (c ^ 2 * κ ^ 3)) := by
      field_simp [hκ.ne', hR.ne', hc.ne'] <;> ring
    rw [hV, hA]
  have hAperp : transverseFluxField n A = A := by
    rw [transverseFluxField, flux_acceleration_transverse, zero_smul, sub_zero]
  have hScaled (R : ℝ) (hR : 0 < R) :
      R • transverseFluxField n (E R) = A + R⁻¹ • transverseFluxField n V := by
    rw [(hFields R hR).1, transverseFluxField_add, transverseFluxField_smul n V (R⁻¹ ^ 2),
      transverseFluxField_smul n A R⁻¹, hAperp, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul]
    have hSq : R * R⁻¹ ^ 2 = R⁻¹ := by field_simp [hR.ne']
    rw [hSq, add_comm]
  have hReceived :
      Tendsto (fun R : ℝ => R ^ 2 * ⟪poyntingVector ε₀ c (E R) (B R), n⟫_ℝ)
        atTop (𝓝 (lienardObservedAngularFlux q ε₀ c n v a)) := by
    have hInv : Tendsto (fun R : ℝ => R⁻¹ • transverseFluxField n V) atTop
        (𝓝 (0 : FluxVector)) := by
      have hRec : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
      simpa only [zero_smul] using
        hRec.smul (tendsto_const_nhds (x := transverseFluxField n V))
    have hSum : Tendsto (fun R : ℝ => A + R⁻¹ • transverseFluxField n V) atTop (𝓝 A) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := A)).add hInv
    have hLimit : Tendsto (fun R : ℝ => ε₀ * c * ‖A + R⁻¹ • transverseFluxField n V‖ ^ 2)
        atTop (𝓝 (ε₀ * c * ‖A‖ ^ 2)) :=
      (tendsto_const_nhds (x := ε₀ * c)).mul (hSum.norm.pow 2)
    apply hLimit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change ε₀ * c * ‖A + R⁻¹ • transverseFluxField n V‖ ^ 2 =
      R ^ 2 * ⟪poyntingVector ε₀ c (E R) (B R), n⟫_ℝ
    rw [← hScaled R hR, (hFields R hR).2, flux_radial_poynting ε₀ c hc.ne' n (E R) hn,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
    ring
  refine ⟨hReceived, fun R hR => ⟨hRet R hR, hJacobian R hR⟩, ?_⟩
  change κ * (ε₀ * c * ‖A‖ ^ 2) =
    (q ^ 2 / (16 * Real.pi ^ 2 * ε₀ * c ^ 3)) *
      (‖lwCross n (lwCross (n - c⁻¹ • v) a)‖ ^ 2 / κ ^ 5)
  rw [hAmplitude, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp only [C]
  field_simp [Real.pi_ne_zero, hε₀.ne', hc.ne', hκ.ne'] <;> ring

private theorem flux_polar_den_pos {b u : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 - b * u := by
  have := mul_le_mul_of_nonneg_left hu.2 hb
  linarith

private theorem flux_polar_integrals (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) :
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) / (1 - b * u) ^ 5) = 4 / (3 * (1 - b ^ 2) ^ 3) ∧
      (∫ u in (-1 : ℝ)..1, 1 / (1 - b * u) ^ 3) = 2 / (1 - b ^ 2) ^ 2 := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hPos (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) : 0 < 1 - b * u :=
    flux_polar_den_pos hb hb₁ (by simpa only [Set.uIcc_of_le hab] using hu)
  have hCont : Continuous (fun u : ℝ => 1 - b * u) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hNumer : Continuous (fun u : ℝ => 1 - u ^ 2) :=
    continuous_const.sub (continuous_id.pow 2)
  have hP : ContinuousOn (fun u : ℝ => (1 - u ^ 2) / (1 - b * u) ^ 5) (Set.uIcc (-1 : ℝ) 1) :=
    hNumer.continuousOn.div (hCont.pow 5).continuousOn (fun u hu => pow_ne_zero 5 (hPos u hu).ne')
  have hQ : ContinuousOn (fun u : ℝ => 1 / (1 - b * u) ^ 3) (Set.uIcc (-1 : ℝ) 1) :=
    continuousOn_const.div (hCont.pow 3).continuousOn (fun u hu => pow_ne_zero 3 (hPos u hu).ne')
  obtain rfl | hb₀ := eq_or_lt_of_le hb
  · constructor
    · have hPrimitive (u : ℝ) :
          HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - u ^ 2) u := by
        convert (hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 3).div_const 3) using 1
        ring
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (-1 : ℝ)) (b := 1) (fun u _ => hPrimitive u)
        ((continuous_const.sub (continuous_id.pow _)).intervalIntegrable _ _)
      norm_num at hi ⊢
    · norm_num
  · let K (u : ℝ) := 1 - b * u
    let P (u : ℝ) := ((b ^ 2 - 1) / (4 * K u ^ 4) + 2 / (3 * K u ^ 3) -
      1 / (2 * K u ^ 2)) / b ^ 3
    let Q (u : ℝ) := 1 / (2 * b * K u ^ 2)
    have hK (u : ℝ) : HasDerivAt K (-b) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_const_mul b) using 1
      ring
    have hPD (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
        HasDerivAt P ((1 - u ^ 2) / K u ^ 5) u := by
      have hne : K u ≠ 0 := (hPos u hu).ne'
      have hp (m : ℕ) (r : ℝ) (hr : r ≠ 0) (A : ℝ) :
          HasDerivAt (fun x => A / (r * K x ^ m))
            (-(A * (r * ((m : ℝ) * K u ^ (m - 1) * (-b)))) / (r * K u ^ m) ^ 2) u := by
        have hd := HasDerivAt.fun_div (hasDerivAt_const u A) (((hK u).pow m).const_mul r)
          (mul_ne_zero hr (pow_ne_zero m hne))
        convert hd using 1
        simp only [Pi.pow_apply]
        ring
      have h := (((hp 4 4 (by norm_num) (b ^ 2 - 1)).add
        (hp 3 3 (by norm_num) 2)).sub (hp 2 2 (by norm_num) 1)).div_const (b ^ 3)
      convert h using 1
      norm_num
      field_simp [hb₀.ne', hne]
      dsimp only [K]
      ring
    have hQD (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) : HasDerivAt Q (1 / K u ^ 3) u := by
      have hne : K u ≠ 0 := (hPos u hu).ne'
      have h := HasDerivAt.fun_div (hasDerivAt_const u (1 : ℝ))
        (((hK u).pow 2).const_mul (2 * b)) (mul_ne_zero (by positivity : 2 * b ≠ 0)
          (pow_ne_zero 2 hne))
      convert h using 1
      simp only [Pi.pow_apply]
      field_simp [hb₀.ne', hne] <;> ring
    have hMinus : 1 - b ≠ 0 := (sub_pos.mpr hb₁).ne'
    have hPlus : 1 + b ≠ 0 := by positivity
    have hSquare : 1 - b ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hb₁) (by positivity : 0 < 1 + b)]
    have hIntP := intervalIntegral.integral_eq_sub_of_hasDerivAt hPD hP.intervalIntegrable
    have hIntQ := intervalIntegral.integral_eq_sub_of_hasDerivAt hQD hQ.intervalIntegrable
    constructor
    · refine hIntP.trans ?_
      have hAt₁ : K 1 = 1 - b := by simp [K]
      have hAtNeg : K (-1) = 1 + b := by simp [K]
      dsimp only [P]
      rw [hAt₁, hAtNeg]
      field_simp [hb₀.ne', hMinus, hPlus, hSquare] <;> ring
    · refine hIntQ.trans ?_
      have hAt₁ : K 1 = 1 - b := by simp [K]
      have hAtNeg : K (-1) = 1 + b := by simp [K]
      dsimp only [Q]
      rw [hAt₁, hAtNeg]
      field_simp [hb₀.ne', hMinus, hPlus, hSquare] <;> ring

private noncomputable def fluxMeasure : Measure FluxSphere :=
  (volume : Measure FluxVector).toSphere

private theorem flux_coord_mem (n : FluxSphere) (i : Fin 3) :
    n.val i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  exact abs_le.mp (by simpa [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n.val i)

private theorem flux_axis_integral (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    (∫ n : FluxSphere, f (n.val 0) ∂fluxMeasure) = 2 * Real.pi * ∫ u in (-1 : ℝ)..1, f u := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  let e : FluxSphere := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  have hPi (n : FluxSphere) : ⟪n.val, e.val⟫_ℝ = n.val 0 := by
    simp [e, EuclideanSpace.inner_single_right]
  let f' : ℝ → ℝ := Set.IccExtend hab (fun t => f t.val)
  have hf' : Continuous f' :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hf)
  have hMap : fluxMeasure.map (fun n : FluxSphere => ⟪n.val, e.val⟫_ℝ) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
    PerdewSunFx.N2.sphereArea_map_inner e
  have hMeas : Measurable (fun n : FluxSphere => ⟪n.val, e.val⟫_ℝ) := by fun_prop
  have hf'eq (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : f' u = f u :=
    Set.IccExtend_of_mem hab _ hu
  calc
    _ = ∫ n : FluxSphere, f' ⟪n.val, e.val⟫_ℝ ∂fluxMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun n => by
        change f (n.val 0) = f' ⟪n.val, e.val⟫_ℝ
        rw [hPi, hf'eq _ (flux_coord_mem n 0)]
    _ = ∫ u, f' u ∂(fluxMeasure.map (fun n : FluxSphere => ⟪n.val, e.val⟫_ℝ)) :=
      (integral_map hMeas.aemeasurable hf'.aestronglyMeasurable).symm
    _ = _ := by
      rw [hMap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        ← intervalIntegral.integral_of_le hab]
      congr 1
      exact intervalIntegral.integral_congr
        (by rw [Set.uIcc_of_le hab]; exact fun u hu => hf'eq u hu)

private theorem flux_sphere_integrable (f : FluxSphere → ℝ) (hf : Continuous f) :
    Integrable f fluxMeasure := by
  change Integrable f (volume : Measure FluxVector).toSphere
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem flux_integral_add {f g : FluxSphere → ℝ}
    (hf : Integrable f fluxMeasure) (hg : Integrable g fluxMeasure) :
    (∫ n, f n + g n ∂fluxMeasure) = (∫ n, f n ∂fluxMeasure) + ∫ n, g n ∂fluxMeasure :=
  integral_add hf hg

private theorem flux_integral_sum3 {f g h : FluxSphere → ℝ}
    (hf : Integrable f fluxMeasure) (hg : Integrable g fluxMeasure) (hh : Integrable h fluxMeasure) :
    (∫ n, f n + g n + h n ∂fluxMeasure) =
      (∫ n, f n ∂fluxMeasure) + (∫ n, g n ∂fluxMeasure) + ∫ n, h n ∂fluxMeasure := by
  calc
    _ = (∫ n, f n + g n ∂fluxMeasure) + ∫ n, h n ∂fluxMeasure := integral_add (hf.add hg) hh
    _ = _ := by rw [flux_integral_add hf hg]

private theorem flux_integral_combination {f g h : FluxSphere → ℝ}
    (hf : Integrable f fluxMeasure) (hg : Integrable g fluxMeasure) (hh : Integrable h fluxMeasure)
    (a b c : ℝ) :
    (∫ n, a * f n + b * g n - c * h n ∂fluxMeasure) =
      a * (∫ n, f n ∂fluxMeasure) + b * (∫ n, g n ∂fluxMeasure) -
        c * ∫ n, h n ∂fluxMeasure := by
  calc
    _ = (∫ n, a * f n + b * g n ∂fluxMeasure) - ∫ n, c * h n ∂fluxMeasure :=
      integral_sub ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c)
    _ = _ := by
      rw [flux_integral_add (hf.const_mul a) (hg.const_mul b)]
      simp only [integral_const_mul]

private theorem flux_sphere_rotation (O : FluxVector ≃ₗᵢ[ℝ] FluxVector)
    (f : FluxSphere → ℝ) (hf : Continuous f) :
    (∫ n : FluxSphere, f (LiebThirring.unitSphereRotation O n) ∂fluxMeasure) =
      ∫ n : FluxSphere, f n ∂fluxMeasure := by
  unfold fluxMeasure
  rw [← integral_map (LiebThirring.measurable_unitSphereRotation O).aemeasurable
      hf.aestronglyMeasurable, LiebThirring.map_toSphere_unitSphereRotation O]

private noncomputable def flux_flip (i : Fin 3) : FluxVector ≃ₗᵢ[ℝ] FluxVector :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j : Fin 3 => if j = i then LinearIsometryEquiv.neg (E := ℝ) ℝ else .refl ℝ ℝ)

private theorem flux_flip_apply (i j : Fin 3) (x : FluxVector) :
    (flux_flip i x) j = if j = i then -(x j) else x j := by
  by_cases h : j = i <;> simp [flux_flip, h]

private noncomputable def flux_swap : FluxVector ≃ₗᵢ[ℝ] FluxVector :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

private theorem flux_swap_apply (j : Fin 3) (x : FluxVector) :
    (flux_swap x) j = x (Equiv.swap (1 : Fin 3) 2 j) := by
  change x ((Equiv.swap (1 : Fin 3) 2).symm j) = _
  rw [Equiv.symm_swap]

private theorem flux_odd_axis_integral
    (f : FluxSphere → ℝ) (hf : Continuous f) (i : Fin 3)
    (hOdd : ∀ n, f (LiebThirring.unitSphereRotation (flux_flip i) n) = -f n) :
    (∫ n : FluxSphere, f n ∂fluxMeasure) = 0 := by
  have h := flux_sphere_rotation (flux_flip i) f hf
  simp_rw [hOdd, integral_neg] at h
  linarith

private theorem flux_axis_weight_continuous (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) :
    Continuous (fun n : FluxSphere => w (n.val 0)) :=
  hw.comp_continuous (by fun_prop) (fun n => flux_coord_mem n 0)

private theorem flux_axis_mixed_zero (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) (i j : Fin 3)
    (hj : j ≠ 0) (hij : i ≠ j) :
    (∫ n : FluxSphere, w (n.val 0) * n.val i * n.val j ∂fluxMeasure) = 0 := by
  apply flux_odd_axis_integral _ (((flux_axis_weight_continuous w hw).mul (by fun_prop)).mul
    (by fun_prop)) j
  intro n
  change w ((flux_flip j n.val) 0) * (flux_flip j n.val) i * (flux_flip j n.val) j =
    -(w (n.val 0) * n.val i * n.val j)
  rw [flux_flip_apply, flux_flip_apply, flux_flip_apply]
  simp [hj.symm, hij]

private theorem flux_axis_linear_zero (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) (i : Fin 3) (hi : i ≠ 0) :
    (∫ n : FluxSphere, w (n.val 0) * n.val i ∂fluxMeasure) = 0 := by
  apply flux_odd_axis_integral _ ((flux_axis_weight_continuous w hw).mul (by fun_prop)) i
  intro n
  change w ((flux_flip i n.val) 0) * (flux_flip i n.val) i = -(w (n.val 0) * n.val i)
  rw [flux_flip_apply, flux_flip_apply]
  simp [hi.symm]

private theorem flux_axis_square_pair (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) :
    (∫ n : FluxSphere, w (n.val 0) * n.val 1 ^ 2 ∂fluxMeasure) =
      (1 / 2 : ℝ) * ∫ n : FluxSphere, w (n.val 0) * (1 - n.val 0 ^ 2) ∂fluxMeasure := by
  let f (i : Fin 3) (n : FluxSphere) := w (n.val 0) * n.val i ^ 2
  have hFc (i : Fin 3) : Continuous (f i) :=
    (flux_axis_weight_continuous w hw).mul ((by fun_prop : Continuous fun n : FluxSphere => n.val i).pow 2)
  have hSwap := flux_sphere_rotation flux_swap (f 1) (hFc 1)
  have hApply (n : FluxSphere) : f 1 (LiebThirring.unitSphereRotation flux_swap n) = f 2 n := by
    change w ((flux_swap n.val) 0) * (flux_swap n.val) 1 ^ 2 = f 2 n
    rw [flux_swap_apply, flux_swap_apply]
    have hZero : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hOne : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    rw [hZero, hOne]
  simp_rw [hApply] at hSwap
  have hSum (n : FluxSphere) : f 1 n + f 2 n = w (n.val 0) * (1 - n.val 0 ^ 2) := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hN := EuclideanSpace.real_norm_sq_eq n.val
    rw [hn, Fin.sum_univ_three, one_pow] at hN
    dsimp [f]
    rw [← mul_add]
    congr 1
    linarith
  have hSumInt : (∫ n : FluxSphere, f 1 n + f 2 n ∂fluxMeasure) =
      ∫ n : FluxSphere, w (n.val 0) * (1 - n.val 0 ^ 2) ∂fluxMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall hSum)
  rw [← hSumInt, integral_add (flux_sphere_integrable _ (hFc 1))
    (flux_sphere_integrable _ (hFc 2)), hSwap]
  ring

private theorem flux_inner_coords (u v : FluxVector) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem flux_axis_first_moment (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) (a : FluxVector) :
    (∫ n : FluxSphere, w (n.val 0) * ⟪n.val, a⟫_ℝ ∂fluxMeasure) =
      a 0 * ∫ n : FluxSphere, w (n.val 0) * n.val 0 ∂fluxMeasure := by
  let X (i : Fin 3) (n : FluxSphere) := a i * (w (n.val 0) * n.val i)
  have hX (i : Fin 3) : Integrable (X i) fluxMeasure :=
    flux_sphere_integrable _ (continuous_const.mul ((flux_axis_weight_continuous w hw).mul
      (by fun_prop : Continuous fun n : FluxSphere => n.val i)))
  have hEq : (∫ n : FluxSphere, w (n.val 0) * ⟪n.val, a⟫_ℝ ∂fluxMeasure) =
      ∫ n : FluxSphere, X 0 n + X 1 n + X 2 n ∂fluxMeasure := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun n => by
      change w (n.val 0) * ⟪n.val, a⟫_ℝ = X 0 n + X 1 n + X 2 n
      rw [flux_inner_coords]
      dsimp [X]
      ring
  rw [hEq, flux_integral_sum3 (hX 0) (hX 1) (hX 2)]
  simp only [X, integral_const_mul, flux_axis_linear_zero w hw 1 (by decide),
    flux_axis_linear_zero w hw 2 (by decide), mul_zero, add_zero]

private theorem flux_axis_second_moment (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1)) (a : FluxVector) :
    (∫ n : FluxSphere, w (n.val 0) * ⟪n.val, a⟫_ℝ ^ 2 ∂fluxMeasure) =
      a 0 ^ 2 * (∫ n : FluxSphere, w (n.val 0) * n.val 0 ^ 2 ∂fluxMeasure) +
        ((‖a‖ ^ 2 - a 0 ^ 2) / 2) *
          ∫ n : FluxSphere, w (n.val 0) * (1 - n.val 0 ^ 2) ∂fluxMeasure := by
  let X (i : Fin 3) (n : FluxSphere) := a i ^ 2 * (w (n.val 0) * n.val i ^ 2)
  let Y (i j : Fin 3) (n : FluxSphere) := (2 * a i * a j) * (w (n.val 0) * n.val i * n.val j)
  have hCoord (i : Fin 3) : Continuous fun n : FluxSphere => n.val i := by fun_prop
  have hW := flux_axis_weight_continuous w hw
  have hX (i : Fin 3) : Integrable (X i) fluxMeasure :=
    flux_sphere_integrable _ (continuous_const.mul (hW.mul ((hCoord i).pow 2)))
  have hY (i j : Fin 3) : Integrable (Y i j) fluxMeasure :=
    flux_sphere_integrable _ (continuous_const.mul ((hW.mul (hCoord i)).mul (hCoord j)))
  have hEq : (∫ n : FluxSphere, w (n.val 0) * ⟪n.val, a⟫_ℝ ^ 2 ∂fluxMeasure) =
      ∫ n : FluxSphere, (X 0 n + X 1 n + X 2 n) + (Y 0 1 n + Y 0 2 n + Y 1 2 n) ∂fluxMeasure := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun n => by
      change w (n.val 0) * ⟪n.val, a⟫_ℝ ^ 2 =
        (X 0 n + X 1 n + X 2 n) + (Y 0 1 n + Y 0 2 n + Y 1 2 n)
      rw [flux_inner_coords]
      dsimp [X, Y]
      ring
  rw [hEq, flux_integral_add
      (show Integrable (fun n => X 0 n + X 1 n + X 2 n) fluxMeasure from
        ((hX 0).add (hX 1)).add (hX 2))
      (show Integrable (fun n => Y 0 1 n + Y 0 2 n + Y 1 2 n) fluxMeasure from
        ((hY 0 1).add (hY 0 2)).add (hY 1 2)),
    flux_integral_sum3 (hX 0) (hX 1) (hX 2), flux_integral_sum3 (hY 0 1) (hY 0 2) (hY 1 2)]
  simp only [X, Y, integral_const_mul,
    flux_axis_mixed_zero w hw 0 1 (by decide) (by decide),
    flux_axis_mixed_zero w hw 0 2 (by decide) (by decide),
    flux_axis_mixed_zero w hw 1 2 (by decide) (by decide),
    mul_zero, add_zero]
  have hPair := flux_axis_square_pair w hw
  have hSwap := flux_sphere_rotation flux_swap
    (fun n : FluxSphere => w (n.val 0) * n.val 1 ^ 2) (hW.mul ((hCoord 1).pow 2))
  have hApply (n : FluxSphere) : w ((LiebThirring.unitSphereRotation flux_swap n).val 0) *
      (LiebThirring.unitSphereRotation flux_swap n).val 1 ^ 2 = w (n.val 0) * n.val 2 ^ 2 := by
    change w ((flux_swap n.val) 0) * (flux_swap n.val) 1 ^ 2 = w (n.val 0) * n.val 2 ^ 2
    rw [flux_swap_apply, flux_swap_apply]
    have hZero : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hOne : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    rw [hZero, hOne]
  simp_rw [hApply] at hSwap
  rw [hSwap, hPair, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

private noncomputable def fluxAngularKernel (β a n : FluxVector) : ℝ :=
  let κ := 1 - ⟪n, β⟫_ℝ
  (κ ^ 2 * ‖a‖ ^ 2 + 2 * κ * ⟪n, a⟫_ℝ * ⟪β, a⟫_ℝ -
    (1 - ‖β‖ ^ 2) * ⟪n, a⟫_ℝ ^ 2) / κ ^ 5

private theorem flux_norm_kernel (β a n : FluxVector) (hn : ‖n‖ = 1) :
    ‖lwCross n (lwCross (n - β) a)‖ ^ 2 / (1 - ⟪n, β⟫_ℝ) ^ 5 =
      fluxAngularKernel β a n := by
  have hn' : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hDiffNorm : ‖n - β‖ ^ 2 = 1 - 2 * ⟪n, β⟫_ℝ + ‖β‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, hn', real_inner_self_eq_norm_sq,
      real_inner_comm β n]
    ring
  rw [flux_cross_triple, ← real_inner_self_eq_norm_sq]
  unfold fluxAngularKernel
  congr 1
  simp only [real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hn', real_inner_comm a n, real_inner_comm β n, real_inner_comm a β,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hDiffNorm]
  ring

private theorem flux_axis_polar_values (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) :
    (∫ n : FluxSphere, 1 / (1 - b * n.val 0) ^ 3 ∂fluxMeasure) =
      2 * Real.pi * (2 / (1 - b ^ 2) ^ 2) ∧
    (∫ n : FluxSphere, (1 / (1 - b * n.val 0) ^ 5) * (1 - n.val 0 ^ 2) ∂fluxMeasure) =
      2 * Real.pi * (4 / (3 * (1 - b ^ 2) ^ 3)) := by
  obtain ⟨hp, hq⟩ := flux_polar_integrals b hb hb₁
  have hNumerator : Continuous (fun x : ℝ => 1 - x ^ 2) := by fun_prop
  have hDen : Continuous (fun x : ℝ => 1 - b * x) := by fun_prop
  have hCont (j : ℕ) : ContinuousOn (fun t : ℝ => 1 / (1 - b * t) ^ j) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.div (hDen.pow j).continuousOn (fun t ht =>
      pow_ne_zero j (flux_polar_den_pos hb hb₁ ht).ne')
  constructor
  · calc
      _ = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, 1 / (1 - b * t) ^ 3 :=
        flux_axis_integral _ (hCont 3)
      _ = _ := congrArg (fun w : ℝ => 2 * Real.pi * w) hq
  · let polar (t : ℝ) := (1 - t ^ 2) / (1 - b * t) ^ 5
    have hPolar : ContinuousOn polar (Icc (-1 : ℝ) 1) :=
      hNumerator.continuousOn.div (hDen.pow 5).continuousOn (fun t ht =>
        pow_ne_zero 5 (flux_polar_den_pos hb hb₁ ht).ne')
    have hReplace : (∫ n : FluxSphere, (1 / (1 - b * n.val 0) ^ 5) *
        (1 - n.val 0 ^ 2) ∂fluxMeasure) = ∫ n : FluxSphere, polar (n.val 0) ∂fluxMeasure := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun n => ?_
      change (1 / (1 - b * n.val 0) ^ 5) * (1 - n.val 0 ^ 2) = polar (n.val 0)
      unfold polar
      ring
    calc
      _ = ∫ n : FluxSphere, polar (n.val 0) ∂fluxMeasure := hReplace
      _ = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, polar t := flux_axis_integral polar hPolar
      _ = _ := congrArg (fun w : ℝ => 2 * Real.pi * w) hp

private theorem flux_axis_kernel_integral (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1)
    (a : FluxVector) :
    (∫ n : FluxSphere, fluxAngularKernel (b • EuclideanSpace.single 0 1) a n.val ∂fluxMeasure) =
      (8 * Real.pi / 3) *
        ((1 - b ^ 2) * ‖a‖ ^ 2 + (b * a 0) ^ 2) / (1 - b ^ 2) ^ 3 := by
  let e : FluxVector := EuclideanSpace.single 0 1
  let K (u : ℝ) := 1 - b * u
  let weight (j : ℕ) (u : ℝ) := 1 / K u ^ j
  let u (n : FluxSphere) := n.val 0
  have hK (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < K x := flux_polar_den_pos hb hb₁ hx
  have hW (j : ℕ) : ContinuousOn (weight j) (Set.Icc (-1 : ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow _).continuousOn
    exact fun t ht => pow_ne_zero j (hK t ht).ne'
  have hA : Continuous (fun n : FluxSphere => ⟪n.val, a⟫_ℝ) := by fun_prop
  have hU : Continuous u := by fun_prop
  have hI0 : Integrable (fun n => weight 3 (u n)) fluxMeasure :=
    flux_sphere_integrable _ (flux_axis_weight_continuous _ (hW 3))
  have hI1 : Integrable (fun n => weight 4 (u n) * ⟪n.val, a⟫_ℝ) fluxMeasure :=
    flux_sphere_integrable _ ((flux_axis_weight_continuous _ (hW 4)).mul hA)
  have hI2 : Integrable (fun n => weight 5 (u n) * ⟪n.val, a⟫_ℝ ^ 2) fluxMeasure :=
    flux_sphere_integrable _ ((flux_axis_weight_continuous _ (hW 5)).mul (hA.pow 2))
  let I₀ := ∫ n : FluxSphere, weight 3 (u n) ∂fluxMeasure
  let I₁ := ∫ n : FluxSphere, weight 4 (u n) * u n ∂fluxMeasure
  let I₂ := ∫ n : FluxSphere, weight 5 (u n) * u n ^ 2 ∂fluxMeasure
  let Iₚ := ∫ n : FluxSphere, weight 5 (u n) * (1 - u n ^ 2) ∂fluxMeasure
  let β := b • e
  have hNormβ : ‖β‖ = b := by
    simp [β, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, PiLp.norm_single]
  have hβ₁ (n : FluxSphere) : ⟪n.val, β⟫_ℝ = b * u n := by
    simp [β, e, u, real_inner_smul_right, EuclideanSpace.inner_single_right]
  have hβ₂ : ⟪β, a⟫_ℝ = b * a 0 := by
    simp [β, e, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hExpand (n : FluxSphere) : fluxAngularKernel β a n.val =
      ‖a‖ ^ 2 * weight 3 (u n) +
        (2 * b * a 0) * (weight 4 (u n) * ⟪n.val, a⟫_ℝ) -
        (1 - b ^ 2) * (weight 5 (u n) * ⟪n.val, a⟫_ℝ ^ 2) := by
    unfold fluxAngularKernel
    rw [hβ₁, hβ₂, hNormβ]
    change ((K (u n)) ^ 2 * ‖a‖ ^ 2 + 2 * K (u n) * ⟪n.val, a⟫_ℝ * (b * a 0) -
      (1 - b ^ 2) * ⟪n.val, a⟫_ℝ ^ 2) / K (u n) ^ 5 = _
    dsimp only [weight]
    field_simp [(hK (u n) (flux_coord_mem n 0)).ne'] <;> ring
  have hRaw :
      (∫ n : FluxSphere, fluxAngularKernel β a n.val ∂fluxMeasure) =
        ‖a‖ ^ 2 * I₀ + (2 * b * a 0) * (a 0 * I₁) -
          (1 - b ^ 2) * (a 0 ^ 2 * I₂ + ((‖a‖ ^ 2 - a 0 ^ 2) / 2) * Iₚ) := by
    simp_rw [hExpand]
    rw [flux_integral_combination hI0 hI1 hI2,
      flux_axis_first_moment _ (hW 4) a, flux_axis_second_moment _ (hW 5) a]
  have hParallel : I₀ + (2 * b) * I₁ - (1 - b ^ 2) * I₂ = Iₚ := by
    have hI₁ : Integrable (fun n => weight 4 (u n) * u n) fluxMeasure :=
      flux_sphere_integrable _ ((flux_axis_weight_continuous _ (hW 4)).mul hU)
    have hI₂ : Integrable (fun n => weight 5 (u n) * u n ^ 2) fluxMeasure :=
      flux_sphere_integrable _ ((flux_axis_weight_continuous _ (hW 5)).mul (hU.pow 2))
    calc
      _ = ∫ n : FluxSphere, 1 * weight 3 (u n) + (2 * b) * (weight 4 (u n) * u n) -
          (1 - b ^ 2) * (weight 5 (u n) * u n ^ 2) ∂fluxMeasure := by
        simpa only [one_mul, I₀, I₁, I₂] using
          (flux_integral_combination hI0 hI₁ hI₂ 1 (2 * b) (1 - b ^ 2)).symm
      _ = Iₚ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun n => ?_
        dsimp only [weight]
        field_simp [(hK (u n) (flux_coord_mem n 0)).ne']
        dsimp only [K]
        ring
  have hI₀val : I₀ = 2 * Real.pi * (2 / (1 - b ^ 2) ^ 2) :=
    (flux_axis_polar_values b hb hb₁).1
  have hIₚval : Iₚ = 2 * Real.pi * (4 / (3 * (1 - b ^ 2) ^ 3)) :=
    (flux_axis_polar_values b hb hb₁).2
  have hGap : 1 - b ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hb₁) (by positivity : 0 < 1 + b)]
  change (∫ n : FluxSphere, fluxAngularKernel β a n.val ∂fluxMeasure) = _
  rw [hRaw]
  calc
    _ = a 0 ^ 2 * (I₀ + (2 * b) * I₁ - (1 - b ^ 2) * I₂) +
        (‖a‖ ^ 2 - a 0 ^ 2) * (I₀ - (1 - b ^ 2) / 2 * Iₚ) := by ring
    _ = _ := by
      rw [hParallel, hI₀val, hIₚval]
      field_simp [hGap] <;> ring

private theorem flux_integral_kernel (β a : FluxVector) (hb : ‖β‖ < 1) :
    (∫ n : FluxSphere, fluxAngularKernel β a n.val ∂fluxMeasure) =
      (8 * Real.pi / 3) * ((1 - ‖β‖ ^ 2) * ‖a‖ ^ 2 + ⟪β, a⟫_ℝ ^ 2) /
        (1 - ‖β‖ ^ 2) ^ 3 := by
  let e : FluxVector := EuclideanSpace.single 0 1
  let b := ‖β‖
  let O := ((ℝ ∙ (β - b • e))ᗮ).reflection
  have hOβ : O β = b • e := by
    apply Submodule.reflection_sub
    simp [b, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg β), e, PiLp.norm_single]
  have hKPos (η : FluxSphere) : 0 < 1 - ⟪η.val, O β⟫_ℝ := by
    have h := real_inner_le_norm η.val (O β)
    rw [mem_sphere_zero_iff_norm.mp η.property, O.norm_map, one_mul] at h
    linarith
  have hCont : Continuous (fun η : FluxSphere => fluxAngularKernel (O β) (O a) η.val) := by
    let den (η : FluxSphere) := 1 - ⟪η.val, O β⟫_ℝ
    have hVβ : Continuous (fun η : FluxSphere => ⟪η.val, O β⟫_ℝ) :=
      continuous_subtypeVal.inner continuous_const
    have hDen : Continuous den := continuous_const.sub hVβ
    have hVa : Continuous (fun η : FluxSphere => ⟪η.val, O a⟫_ℝ) :=
      continuous_subtypeVal.inner continuous_const
    change Continuous (fun η : FluxSphere =>
      (den η ^ 2 * ‖O a‖ ^ 2 + 2 * den η * ⟪η.val, O a⟫_ℝ * ⟪O β, O a⟫_ℝ -
        (1 - ‖O β‖ ^ 2) * ⟪η.val, O a⟫_ℝ ^ 2) / den η ^ 5)
    exact (((hDen.pow 2).mul continuous_const).add
      (((continuous_const.mul hDen).mul hVa).mul continuous_const)).sub
      (continuous_const.mul (hVa.pow 2)) |>.div (hDen.pow 5)
        (fun η => pow_ne_zero 5 (hKPos η).ne')
  have hRotatePoint (n : FluxSphere) :
      fluxAngularKernel (O β) (O a) (LiebThirring.unitSphereRotation O n).val =
        fluxAngularKernel β a n.val := by
    change fluxAngularKernel (O β) (O a) (O n.val) = _
    simp [fluxAngularKernel, O.inner_map_map, O.norm_map]
  have hRotation := flux_sphere_rotation O _ hCont
  simp_rw [hRotatePoint] at hRotation
  rw [hRotation, hOβ]
  have hI := flux_axis_kernel_integral b (norm_nonneg _) hb (O a)
  change (∫ n : FluxSphere, fluxAngularKernel (b • e) (O a) n.val ∂fluxMeasure) = _
  rw [show _ = _ from hI, O.norm_map]
  have hDot : b * (O a) 0 = ⟪β, a⟫_ℝ := by
    rw [← O.inner_map_map, hOβ]
    simp [e, real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [hDot]

/-- Exact solid-angle integration of the emitted angular flux gives Liénard's
radiated power for every subluminal velocity and every acceleration. -/
theorem lienard_emission_solid_angle (q : ℝ) {ε₀ c : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (v a : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ < c) :
    (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, lienardEmittedAngularFlux q ε₀ c n.val v a
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = lienardPower q ε₀ c v a := by
  let β := c⁻¹ • v
  have hβ : ‖β‖ = ‖v‖ / c := by
    simp [β, norm_smul, Real.norm_eq_abs, abs_of_pos hc, inv_mul_eq_div]
  have hb : ‖β‖ < 1 := by rw [hβ]; exact (div_lt_one hc).mpr hv
  let Q := q ^ 2 / (16 * Real.pi ^ 2 * ε₀ * c ^ 3)
  have hEq (n : FluxSphere) : lienardEmittedAngularFlux q ε₀ c n.val v a =
      Q * fluxAngularKernel β a n.val := by
    have hκ : lienardAngularKappa c n.val v = 1 - ⟪n.val, β⟫_ℝ := by
      unfold lienardAngularKappa
      rw [show ⟪n.val, β⟫_ℝ = ⟪n.val, v⟫_ℝ / c by
        change ⟪n.val, c⁻¹ • v⟫_ℝ = _
        rw [real_inner_smul_right, inv_mul_eq_div]]
    unfold lienardEmittedAngularFlux
    rw [hκ, flux_norm_kernel β a n.val (mem_sphere_zero_iff_norm.mp n.property)]
  have hGap : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    have hDiff := mul_pos (sub_pos.mpr hv) (show 0 < c + ‖v‖ by positivity)
    have hSq : ‖v‖ ^ 2 < c ^ 2 := by nlinarith only [hDiff]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hSq)
  have hGapBeta : 1 - ‖β‖ ^ 2 = 1 - ‖v‖ ^ 2 / c ^ 2 := by rw [hβ, div_pow]
  have hNum : (1 - ‖β‖ ^ 2) * ‖a‖ ^ 2 + ⟪β, a⟫_ℝ ^ 2 =
      ‖a‖ ^ 2 - ‖lwCross v a‖ ^ 2 / c ^ 2 := by
    have hCross : ‖lwCross v a‖ ^ 2 = ‖v‖ ^ 2 * ‖a‖ ^ 2 - ⟪v, a⟫_ℝ ^ 2 :=
      norm_cross_sq v a
    rw [hCross, hGapBeta]
    change (1 - ‖v‖ ^ 2 / c ^ 2) * ‖a‖ ^ 2 + ⟪c⁻¹ • v, a⟫_ℝ ^ 2 = _
    rw [real_inner_smul_left]
    field_simp [hc.ne'] <;> ring
  have hGamma : lienardGamma c v ^ 6 = (1 - ‖v‖ ^ 2 / c ^ 2)⁻¹ ^ 3 := by
    have hSquare : lienardGamma c v ^ 2 = (1 - ‖v‖ ^ 2 / c ^ 2)⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hGap.ne').mpr (lienardGamma_sq_mul hc hv)
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hSquare]
  change (∫ n : FluxSphere, lienardEmittedAngularFlux q ε₀ c n.val v a ∂fluxMeasure) = _
  simp_rw [hEq]
  rw [integral_const_mul, flux_integral_kernel β a hb, hNum, hGapBeta]
  change Q * ((8 * Real.pi / 3) * (‖a‖ ^ 2 - ‖lwCross v a‖ ^ 2 / c ^ 2) /
      (1 - ‖v‖ ^ 2 / c ^ 2) ^ 3) =
    q ^ 2 * lienardGamma c v ^ 6 * (‖a‖ ^ 2 - ‖lwCross v a‖ ^ 2 / c ^ 2) /
      (6 * Real.pi * ε₀ * c ^ 3)
  rw [hGamma]
  dsimp [Q]
  field_simp [Real.pi_ne_zero, hε₀.ne', hc.ne', hGap.ne'] <;> ring

/-- At one emission event, the emitted angular power is the arrival-rate-weighted
limit of the actual retarded Poynting flux, and its sphere integral is the
Liénard power of that event's velocity and acceleration. -/
theorem lienard_power_from_retarded_flux (z : ℝ → EuclideanSpace ℝ (Fin 3)) (s q : ℝ)
    {c ε₀ : ℝ} {k : ℝ≥0} (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) s) :
    let v := deriv z s
    let a := deriv (deriv z) s
    (∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let xR := fun R : ℝ => z s + R • n.val
      let tR := fun R : ℝ => s + R / c
      (Tendsto (fun R : ℝ => lienardAngularKappa c n.val v *
          (R ^ 2 * ⟪poyntingVector ε₀ c
            (lwElectricField z (xR R) c ε₀ q (tR R))
            (lwMagneticField z (xR R) c ε₀ q (tR R)), n.val⟫_ℝ))
        atTop (𝓝 (lienardEmittedAngularFlux q ε₀ c n.val v a))) ∧
        ∀ R > 0, lwRetardedTime z (xR R) c (tR R) = s ∧
          HasDerivAt (lwArrivalTime z (xR R) c) (lienardAngularKappa c n.val v) s) ∧
      (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, lienardEmittedAngularFlux q ε₀ c n.val v a
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
          lienardPower q ε₀ c v a := by
  refine ⟨fun n => ?_, ?_⟩
  · have hn := mem_sphere_zero_iff_norm.mp n.property
    have h := lienard_radial_flux_and_arrival z n.val hn s q hc hε₀ hk hz hd hd2
    refine ⟨?_, h.2.1⟩
    have hScale := (tendsto_const_nhds (x := lienardAngularKappa c n.val (deriv z s))).mul h.1
    simpa only [← h.2.2] using hScale
  · exact lienard_emission_solid_angle q hε₀ hc (deriv z s) (deriv (deriv z) s)
      ((norm_deriv_le_of_lipschitz hz).trans_lt hk)

end Coelestis.Electromagnetism
