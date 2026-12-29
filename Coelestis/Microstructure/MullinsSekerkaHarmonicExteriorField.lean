import Coelestis.Microstructure.MullinsSekerkaHarmonicChartTrace

/-!
# MK-12 · Exterior harmonicity and far field for finite harmonic families

The one-sided quasistatic problem of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, uses an exterior
harmonic field with prescribed far-field value. Its finite polynomial
mixture has a Coulomb radial base and one decaying radial power for
each degree. In any orthonormal frame, the scaled three-dimensional
Laplacian is the sum of the radial Euler terms and the spherical
Hessian trace. Their degree-dependent terms cancel. The finite sum
converges to the driving value in the sphere's sup norm, uniformly
in direction.

This is the calibrated finite field used in the velocity and
Gibbs–Thomson calculations, evaluated at positive radial coordinate.
The angular functions and frames come from Apache-2.0
`gleason-theorem-lean` at commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.
The calculation uses finite families and a fixed reference radius.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter SphericalHarmonics
open scoped Topology BigOperators

namespace Coelestis.Microstructure

/-- Joint finite exterior field in the angular coordinates of a frame. -/
noncomputable def mullinsSekerkaHarmonicExteriorChart {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3)
    (e r x y : ℝ) : ℝ :=
  let base := mullinsSekerkaRadialField Δ Γ R r
  base + ∑ i ∈ modes, (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base) *
    mullinsSekerkaMixedFrameHeight Q (P i) x y

/-- The same joint exterior field as a continuous function on the unit sphere. -/
noncomputable def mullinsSekerkaHarmonicExteriorSphere {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (P : ι → Poly3) (e r : ℝ) : C(S2, ℝ) :=
  let base := mullinsSekerkaRadialField Δ Γ R r
  base • (1 : C(S2, ℝ)) + ∑ i ∈ modes,
    (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base) • restrictToSphere (P i)

/-- The Laplacian multiplied by r², evaluated at the centre of an
orthonormal sphere chart after radial separation. -/
noncomputable def mullinsSekerkaRadialAngularTrace (u : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * iteratedDeriv 2 (fun s => u s 0 0) r + 2 * r * deriv (fun s => u s 0 0) r +
    iteratedDeriv 2 (fun x => u r x 0) 0 + iteratedDeriv 2 (u r 0) 0

open private mixedAmplitude sectoralKernel_eq_amplitude from Coelestis.Microstructure.MullinsSekerkaMixedDegreeFlow
open private mullins_sekerka_radial_laplace from Coelestis.Microstructure.MullinsSekerkaSeparatedHarmonics

/-- Chart traces agree with the continuous sphere field at each frame centre. -/
theorem mullinsSekerka_harmonic_exterior_chart_centre {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3) (e r : ℝ) :
    mullinsSekerkaHarmonicExteriorChart modes m Δ Γ R Q P e r 0 0 =
      mullinsSekerkaHarmonicExteriorSphere modes m Δ Γ R P e r (Q.toSphere northPole) := by
  have hNorth : (northPole : E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
    change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hCentre (p : Poly3) :
      mullinsSekerkaMixedFrameHeight Q p 0 0 = restrictToSphere p (Q.toSphere northPole) := by
    unfold mullinsSekerkaMixedFrameHeight
    change _ = MvPolynomial.eval (Q (northPole : E3)).ofLp p
    simp [hNorth]
  simp [mullinsSekerkaHarmonicExteriorChart, mullinsSekerkaHarmonicExteriorSphere, hCentre]

private theorem coulombRadial_trace (Δ Γ R r : ℝ) (hr : 0 < r) :
    let f := mullinsSekerkaRadialField Δ Γ R
    r ^ 2 * iteratedDeriv 2 f r + 2 * r * deriv f r = 0 := by
  let a := (Δ - 2 * Γ / R) * R
  let f := mullinsSekerkaRadialField Δ Γ R
  have hFirst (t : ℝ) (ht : t ≠ 0) :
      deriv f t = a / t ^ 2 := (mullinsSekerka_radialField_hasDerivAt Δ Γ R t ht).deriv
  have hSecond : HasDerivAt (deriv f) (a * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have hPower : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h := (hPower.inv (pow_ne_zero 2 hr.ne')).const_mul a
    have h' : HasDerivAt (fun t : ℝ => a / t ^ 2) (a * (-(2 * r) / (r ^ 2) ^ 2)) r := by
      simpa only [div_eq_mul_inv, Pi.inv_apply] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with t ht
    exact hFirst t ht
  change r ^ 2 * iteratedDeriv 2 f r + 2 * r * deriv f r = 0
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    hSecond.deriv, hFirst r hr.ne']
  field_simp [hr.ne']
  <;> ring

set_option maxHeartbeats 1100000 in

/-- The actual finite exterior field solves the radial-angular Laplace
equation at positive radius in every orthonormal frame. -/
theorem mullinsSekerka_harmonic_exterior_radial_angular {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3) (e r : ℝ)
    (hP : ∀ i ∈ modes, P i ∈ harmonicHomogeneousSubmodule (m i + 1)) (hr : 0 < r) :
    mullinsSekerkaRadialAngularTrace (mullinsSekerkaHarmonicExteriorChart modes m Δ Γ R Q P e) r = 0 := by
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  let base := mullinsSekerkaRadialField Δ Γ R
  let A := fun i => mixedAmplitude (m i) Δ Γ R e
  let B := fun i t => A i * ((R + e) / t) ^ (m i + 2)
  let f := fun i t => ((R + e) / t) ^ (m i + 2) * (A i * H i 0 0)
  let field := mullinsSekerkaHarmonicExteriorChart modes m Δ Γ R Q P e
  have hField (t x y : ℝ) : field t x y = base t + ∑ i ∈ modes, B i t * H i x y := by
    simp only [field, mullinsSekerkaHarmonicExteriorChart, base, B, A,
      sectoralKernel_eq_amplitude, add_sub_cancel_left, H]
  have hRadEq : (fun t => field t 0 0) = fun t => base t + ∑ i ∈ modes, f i t := by
    funext t
    rw [hField]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by unfold B f; ring)
  have hChart (i : ι) (hi : i ∈ modes) :=
    mullinsSekerka_harmonic_frame_chart_trace (m i) Q (P i) (hP i hi)
  have hX (i : ι) (hi : i ∈ modes) : ContDiffAt ℝ 2 (fun x => H i x 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry (H i) ∘ fun x : ℝ => (x, (0 : ℝ))) 0
    exact (hChart i hi).1.comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 (by fun_prop)
  have hY (i : ι) (hi : i ∈ modes) : ContDiffAt ℝ 2 (H i 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry (H i) ∘ fun y : ℝ => ((0 : ℝ), y)) 0
    exact (hChart i hi).1.comp (f := fun y : ℝ => ((0 : ℝ), y)) 0 (by fun_prop)
  have hInv : ContDiffAt ℝ 2 (fun t : ℝ => t⁻¹) r := contDiffAt_id.inv hr.ne'
  have hBase : ContDiffAt ℝ 2 base r := by
    change ContDiffAt ℝ 2 (fun t : ℝ => Δ - (Δ - 2 * Γ / R) * R / t) r
    simpa [div_eq_mul_inv, mul_assoc] using
      (show ContDiffAt ℝ 2 (fun t : ℝ => Δ - ((Δ - 2 * Γ / R) * R) * t⁻¹) r from
        contDiffAt_const.sub (contDiffAt_const.mul hInv))
  have hF (i : ι) : ContDiffAt ℝ 2 (f i) r := by
    have hScale : ContDiffAt ℝ 2 (fun t : ℝ => (R + e) * t⁻¹) r := contDiffAt_const.mul hInv
    simpa [f, div_eq_mul_inv] using (hScale.pow (m i + 2)).mul
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => A i * H i 0 0) r)
  have hSum : ContDiffAt ℝ 2 (fun t => ∑ i ∈ modes, f i t) r := by
    simpa only [Finset.sum_apply] using (ContDiffAt.sum (s := modes) (fun i _ => hF i))
  have hRad1 : deriv (fun t => field t 0 0) r = deriv base r + ∑ i ∈ modes, deriv (f i) r := by
    rw [hRadEq]
    exact ((hBase.differentiableAt (by decide)).hasDerivAt.fun_add
      (HasDerivAt.fun_sum (u := modes) fun i _ => ((hF i).differentiableAt (by decide)).hasDerivAt)).deriv
  have hRad2 : iteratedDeriv 2 (fun t => field t 0 0) r =
      iteratedDeriv 2 base r + ∑ i ∈ modes, iteratedDeriv 2 (f i) r := by
    rw [hRadEq]
    change iteratedDeriv 2 (base + (fun t => ∑ i ∈ modes, f i t)) r = _
    rw [iteratedDeriv_add hBase hSum, iteratedDeriv_fun_sum fun i _ => hF i]
  have hX2 : iteratedDeriv 2 (fun x => field r x 0) 0 =
      ∑ i ∈ modes, B i r * iteratedDeriv 2 (fun x => H i x 0) 0 := by
    simp_rw [hField]
    rw [iteratedDeriv_const_add (by decide : 0 < (2 : ℕ))]
    rw [iteratedDeriv_fun_sum fun i hi =>
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => B i r) 0).mul (hX i hi)]
    simp_rw [iteratedDeriv_const_mul_field]
  have hY2 : iteratedDeriv 2 (field r 0) 0 =
      ∑ i ∈ modes, B i r * iteratedDeriv 2 (H i 0) 0 := by
    change iteratedDeriv 2 (fun y => field r 0 y) 0 = _
    simp_rw [hField]
    rw [iteratedDeriv_const_add (by decide : 0 < (2 : ℕ))]
    rw [iteratedDeriv_fun_sum fun i hi =>
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => B i r) 0).mul (hY i hi)]
    simp_rw [iteratedDeriv_const_mul_field]
  have hSep (i : ι) : r ^ 2 * iteratedDeriv 2 (f i) r + 2 * r * deriv (f i) r =
      ((m i : ℝ) + 1) * ((m i : ℝ) + 2) * f i r := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact mullins_sekerka_radial_laplace (m i) (R + e) r (A i * H i 0 0) hr.ne'
  change mullinsSekerkaRadialAngularTrace field r = 0
  unfold mullinsSekerkaRadialAngularTrace
  rw [hRad1, hRad2, hX2, hY2]
  calc
    _ = (r ^ 2 * iteratedDeriv 2 base r + 2 * r * deriv base r) +
        ∑ i ∈ modes, (r ^ 2 * iteratedDeriv 2 (f i) r + 2 * r * deriv (f i) r +
          B i r * (iteratedDeriv 2 (fun x => H i x 0) 0 + iteratedDeriv 2 (H i 0) 0)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      ring
    _ = 0 := by
      rw [coulombRadial_trace Δ Γ R r hr, zero_add]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hSep i, (hChart i hi).2]
      unfold B f
      ring

/-- Far-field convergence holds uniformly in direction for every finite family. -/
theorem mullinsSekerka_harmonic_exterior_tendsto {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (P : ι → Poly3) (e : ℝ) :
    Tendsto (mullinsSekerkaHarmonicExteriorSphere modes m Δ Γ R P e) atTop
      (𝓝 (Δ • (1 : C(S2, ℝ)))) := by
  let B := fun i r => mixedAmplitude (m i) Δ Γ R e * ((R + e) / r) ^ (m i + 2)
  have hTerm (i : ι) : Tendsto (fun r => B i r) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.const_mul (R + e)).pow (m i + 2)).const_mul
      (mixedAmplitude (m i) Δ Γ R e)
    simpa [B, div_eq_mul_inv, zero_pow (by omega : m i + 2 ≠ 0)] using h
  have hTerms : Tendsto (fun r => ∑ i ∈ modes, B i r • restrictToSphere (P i)) atTop
      (𝓝 (0 : C(S2, ℝ))) := by
    have h := tendsto_finsetSum modes (fun i _ =>
      (hTerm i).smul (tendsto_const_nhds : Tendsto (fun _ : ℝ => restrictToSphere (P i)) atTop
        (𝓝 (restrictToSphere (P i)))))
    simpa using h
  have hBase : Tendsto (mullinsSekerkaRadialField Δ Γ R) atTop (𝓝 Δ) := by
    change Tendsto (fun r : ℝ => Δ - (Δ - 2 * Γ / R) * R / r) atTop (𝓝 Δ)
    simpa [div_eq_mul_inv, mul_assoc] using
      (tendsto_inv_atTop_zero.const_mul ((Δ - 2 * Γ / R) * R)).const_sub Δ
  have h := (hBase.smul (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (1 : C(S2, ℝ))) atTop (𝓝 1))).add hTerms
  change Tendsto (fun r => mullinsSekerkaHarmonicExteriorSphere modes m Δ Γ R P e r) atTop _
  simpa [mullinsSekerkaHarmonicExteriorSphere, B, sectoralKernel_eq_amplitude] using h

end Coelestis.Microstructure
