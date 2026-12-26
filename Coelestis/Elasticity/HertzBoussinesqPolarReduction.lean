import Coelestis.Elasticity.HertzBoussinesqChord
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-42 · The Boussinesq disk integral of the Hertz pressure (proof)

**Theory.** The normal surface displacement of a linear elastic half-space under a normal surface
pressure `p` is the Boussinesq potential `u(x) = C/π ∫∫ p(q)/|x − q| dq`, with compliance
`C = 1/E*`. For the semi-ellipsoidal Hertz pressure `p(q) = p₀ √(1 − |q|²/a²)` on the disk of
radius `a`, this module evaluates the integral at every field point `x = (r, 0)` with
`0 ≤ r < a`:

  `∫∫_{|q| ≤ a} p(q)/|x − q| dq = π² p₀ (2a² − r²)/(4a)`,

and uses it to remove the assumed displacement formula (`hBoussinesq`) from EA-42.1 and EA-42.2.

**Setting and assumptions.** `a > 0`, `0 ≤ r < a`; the field point lies on the first axis
(the integral is rotation invariant, and the displacement is taken as a function of `r = |x|`).
In the contact theorems the displacement inside the disk is the Boussinesq potential of the
pressure (hypothesis `hDisp`, the half-space model), the surfaces coincide there (`hCompat`) and
the pressure carries the load (`hLoad`).

**Proof sketch.** Outside the disk the integrand vanishes (`√` of a negative number is `0`), so
the set integral is the integral over the plane. Translate by `x`, pass to polar coordinates
`q = x + s (cos θ, sin θ)` with `integral_comp_polarCoord_symm`; the Jacobian `s` cancels
`1/|x − q| = 1/s`, leaving `(p₀/a) √(a² − r² − 2 r cos θ s − s²)`. This vanishes for `s > 2a`,
so the domain can be cut to `(0, 2a] × (−π, π)`, where the continuous integrand is integrable and
Fubini applies with `θ` outside. For each `θ` the integrand also vanishes beyond the exit point
`s₁(θ) = √(a² − r² + r² cos² θ) − r cos θ ≤ 2a`, so the inner integral is the chord integral
`hertzChordIntegral a r θ` of the stage-1 module, whose angular integral is
`π² (2a² − r²)/4` (`hertz_polar_boussinesq_eq`).

**Not covered.** The Boussinesq Green's function `1/(π E* |x − q|)` itself (three-dimensional
elasticity); field points on the rim and outside the disk, hence the outside-gap inequality;
`p ≥ 0` and uniqueness of the semi-ellipsoidal pressure (Abel inversion); tangential tractions.

Catalogue id: EA-42 (proposed EA-42.8–EA-42.11; EA-22 extension). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

-- Proof-only: the Boussinesq integrand of the Hertz pressure at the field point `(r, 0)`.
private noncomputable def boussinesqIntegrand (p₀ a r : ℝ) (q : ℝ × ℝ) : ℝ :=
  hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)

-- Proof-only: the radial integrand in polar coordinates `(s, θ)` centred at `(r, 0)`.
private noncomputable def chordIntegrand (a r : ℝ) (z : ℝ × ℝ) : ℝ :=
  √(a ^ 2 - r ^ 2 - 2 * (r * cos z.2) * z.1 - z.1 ^ 2)

private lemma chordIntegrand_continuous (a r : ℝ) : Continuous (chordIntegrand a r) := by
  unfold chordIntegrand
  fun_prop

/-- Beyond `s = 2a` the radicand is negative, since `|x + s e_θ| ≥ s − r > a`. -/
private lemma chordIntegrand_eq_zero_of_far (a r s θ : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hra : r < a) (hs : 2 * a < s) : chordIntegrand a r (s, θ) = 0 := by
  unfold chordIntegrand
  apply sqrt_eq_zero'.mpr
  have hcos := neg_one_le_cos θ
  have hrs : 0 ≤ r * s := mul_nonneg hr (by linarith)
  nlinarith [mul_nonneg hrs (by linarith : (0 : ℝ) ≤ cos θ + 1)]

/-- The ray leaves the disk at `s₁(θ) = √(a² − r² + (r cos θ)²) − r cos θ`; beyond it the
radicand `c² − (s + r cos θ)²` is non-positive. -/
private lemma chordIntegrand_eq_zero_of_exit (a r s θ : ℝ) (hr : 0 ≤ r) (hra : r < a)
    (hs : √(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2) - r * cos θ ≤ s) :
    chordIntegrand a r (s, θ) = 0 := by
  unfold chordIntegrand
  apply sqrt_eq_zero'.mpr
  have hA : 0 ≤ a ^ 2 - r ^ 2 + (r * cos θ) ^ 2 := by nlinarith
  set c := √(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2)
  have hc2 : c ^ 2 = a ^ 2 - r ^ 2 + (r * cos θ) ^ 2 := sq_sqrt hA
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hge : c ≤ s + r * cos θ := by linarith
  nlinarith

/-- The exit distance is at most `a + r < 2a`. -/
private lemma exit_le_two_mul (a r θ : ℝ) (hr : 0 ≤ r) (hra : r < a) :
    √(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2) - r * cos θ ≤ 2 * a := by
  have hcos2 : cos θ ^ 2 ≤ 1 := cos_sq_le_one θ
  have hcos := neg_one_le_cos θ
  have hle : √(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2) ≤ a := by
    rw [sqrt_le_left (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith : (0 : ℝ) ≤ 1 - cos θ ^ 2)]
  nlinarith [mul_nonneg hr (by linarith : (0 : ℝ) ≤ cos θ + 1)]

/-- On the polar target, `s · (Boussinesq integrand) = (p₀/a) √(a² − |x + s e_θ|²)`. -/
private lemma polar_integrand_eq (p₀ a r : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (hp : p ∈ polarCoord.target) :
    p.1 • boussinesqIntegrand p₀ a r (polarCoord.symm p + ((r, 0) : ℝ × ℝ)) =
      p₀ / a * chordIntegrand a r p := by
  obtain ⟨s, θ⟩ := p
  have hs : 0 < s := hp.1
  have hPt : polarCoord.symm (s, θ) + ((r, 0) : ℝ × ℝ) = (s * cos θ + r, s * sin θ) := by
    simp [polarCoord_symm_apply]
  rw [hPt]
  show s * (p₀ * √(1 - ((s * cos θ + r) ^ 2 + (s * sin θ) ^ 2) / a ^ 2) /
      √((s * cos θ + r - r) ^ 2 + (s * sin θ) ^ 2)) =
    p₀ / a * √(a ^ 2 - r ^ 2 - 2 * (r * cos θ) * s - s ^ 2)
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have hDen : √((s * cos θ + r - r) ^ 2 + (s * sin θ) ^ 2) = s := by
    rw [show (s * cos θ + r - r) ^ 2 + (s * sin θ) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * cos_sq_add_sin_sq θ,
      sqrt_sq hs.le]
  have hNum : 1 - ((s * cos θ + r) ^ 2 + (s * sin θ) ^ 2) / a ^ 2 =
      (a ^ 2 - r ^ 2 - 2 * (r * cos θ) * s - s ^ 2) / a ^ 2 := by
    rw [eq_div_iff ha2, sub_mul, div_mul_cancel₀ _ ha2]
    linear_combination (-s ^ 2) * cos_sq_add_sin_sq θ
  rw [hDen, hNum, sqrt_div' _ (sq_nonneg a), sqrt_sq ha.le]
  field_simp

/-- For each direction, the radial integral over `(0, 2a]` is the chord integral. -/
private lemma radial_integral_eq_chord (a r θ : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hra : r < a) :
    ∫ s in Ioc (0 : ℝ) (2 * a), chordIntegrand a r (s, θ) = hertzChordIntegral a r θ := by
  have hCont : Continuous fun s : ℝ => chordIntegrand a r (s, θ) :=
    (chordIntegrand_continuous a r).comp (by fun_prop)
  have hExit := exit_le_two_mul a r θ hr hra
  rw [← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (b := √(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2) - r * cos θ)
      (hCont.intervalIntegrable _ _) (hCont.intervalIntegrable _ _)]
  have hTail : ∫ s in (√(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2) - r * cos θ)..(2 * a),
      chordIntegrand a r (s, θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_le hExit] at hs
      exact chordIntegrand_eq_zero_of_exit a r s θ hr hra hs.1
  rw [hTail, add_zero]
  rfl

/-- **EA-42 reduction lemma.** For `a > 0` and a field point `(r, 0)` with `0 ≤ r < a`, the
Boussinesq integral of the Hertz pressure over the contact disk equals `p₀/a` times the
polar-coordinate integral `hertzPolarBoussinesq a r` of the stage-1 module. -/
theorem hertz_boussinesq_polar_reduction (p₀ a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hra : r < a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2) =
      p₀ / a * hertzPolarBoussinesq a r := by
  show ∫ q in disk a, boussinesqIntegrand p₀ a r q = _
  -- the integrand vanishes off the disk
  have hOff : ∀ q, q ∉ disk a → boussinesqIntegrand p₀ a r q = 0 := by
    intro q hq
    have hq' : ¬ (q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2) := hq
    have hNeg : 1 - (q.1 ^ 2 + q.2 ^ 2) / a ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      linarith
    simp only [boussinesqIntegrand, hertzPressure, sqrt_eq_zero'.mpr hNeg, mul_zero, zero_div]
  -- the polar integrand vanishes beyond `s = 2a`
  have hCut : ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, chordIntegrand a r z =
      ∫ z in Ioc (0 : ℝ) (2 * a) ×ˢ Ioo (-π) π, chordIntegrand a r z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self subset_rfl) ?_
    rintro ⟨s, θ⟩ ⟨⟨hs, _⟩, hNot⟩
    have hFar : 2 * a < s := by
      by_contra hle
      exact hNot ⟨⟨hs, not_lt.mp hle⟩, ‹θ ∈ Ioo (-π) π›⟩
    exact chordIntegrand_eq_zero_of_far a r s θ ha hr hra hFar
  -- Fubini on the bounded box, with the angle outside
  have hInt : IntegrableOn (fun z : ℝ × ℝ => chordIntegrand a r z.swap)
      (Ioo (-π) π ×ˢ Ioc (0 : ℝ) (2 * a)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hK : IsCompact (Icc (-π) π ×ˢ Icc (0 : ℝ) (2 * a)) := isCompact_Icc.prod isCompact_Icc
    refine (((chordIntegrand_continuous a r).comp continuous_swap).continuousOn.integrableOn_compact
      hK).mono_set ?_
    exact prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self
  have hFubini : ∫ z in Ioc (0 : ℝ) (2 * a) ×ˢ Ioo (-π) π, chordIntegrand a r z =
      ∫ θ in Ioo (-π) π, hertzChordIntegral a r θ := by
    have hSwap := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Ioc (0 : ℝ) (2 * a)) (Ioo (-π) π) (chordIntegrand a r)
    rw [← Measure.volume_eq_prod] at hSwap
    rw [← hSwap, Measure.volume_eq_prod, setIntegral_prod _ hInt]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    exact radial_integral_eq_chord a r θ ha hr hra
  calc ∫ q in disk a, boussinesqIntegrand p₀ a r q
      = ∫ q, boussinesqIntegrand p₀ a r q :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hOff
    _ = ∫ y, boussinesqIntegrand p₀ a r (y + ((r, 0) : ℝ × ℝ)) :=
        (integral_add_right_eq_self (boussinesqIntegrand p₀ a r) ((r, 0) : ℝ × ℝ)).symm
    _ = ∫ p in polarCoord.target,
          p.1 • boussinesqIntegrand p₀ a r (polarCoord.symm p + ((r, 0) : ℝ × ℝ)) :=
        (integral_comp_polarCoord_symm fun y => boussinesqIntegrand p₀ a r
          (y + ((r, 0) : ℝ × ℝ))).symm
    _ = ∫ p in polarCoord.target, p₀ / a * chordIntegrand a r p :=
        setIntegral_congr_fun polarCoord.open_target.measurableSet
          (polar_integrand_eq p₀ a r ha)
    _ = p₀ / a * ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, chordIntegrand a r z := by
        rw [integral_const_mul]
        rfl
    _ = p₀ / a * hertzPolarBoussinesq a r := by
        rw [hCut, hFubini, hertzPolarBoussinesq,
          intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]

/-- **Closed form of the Boussinesq integral of the Hertz pressure** inside the contact disk:
`∫∫_{|q| ≤ a} p₀ √(1 − |q|²/a²)/|x − q| dq = π² p₀ (2a² − r²)/(4a)` for `|x| = r < a`. -/
theorem hertz_boussinesq_integral_eq (p₀ a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hra : r < a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2) =
      π ^ 2 * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a) := by
  rw [hertz_boussinesq_polar_reduction p₀ a r ha hr hra, hertz_polar_boussinesq_eq a r hr hra]
  field_simp

/-- **Hertz contact from the Boussinesq integral (EA-42.1 without `hBoussinesq`).** If the
combined normal surface displacement inside the contact disk is the Boussinesq potential of the
semi-ellipsoidal pressure, `u(r) = (1/(π E*)) ∫∫_{disk a} p(q)/|x − q| dq` at `x = (r, 0)`
(hypothesis `hDisp`, the half-space model), the deformed surfaces coincide there,
`u(r) = δ − r²/(2R)` for `0 ≤ r < a`, and the pressure carries the load `F`, then `a`, `p₀` and
`δ` are the Hertz contact radius, maximum pressure and approach. -/
theorem hertz_contact_of_boussinesq_integral {F R E a p₀ δ : ℝ} (u : ℝ → ℝ) (hR : 0 < R)
    (hE : 0 < E) (ha : 0 < a)
    (hDisp : ∀ r, 0 ≤ r → r < a →
      u r = E⁻¹ / π * ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    (hCompat : ∀ r, 0 ≤ r → r < a → u r = δ - r ^ 2 / (2 * R))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F R E ∧ p₀ = maxPressure F R E ∧ δ = approach F R E := by
  refine hertz_contact_of_polar_halfSpace u hR hE ha (fun r hr hra => ?_) hCompat hLoad
  rw [hDisp r hr hra, hertz_boussinesq_polar_reduction p₀ a r ha hr hra]
  field_simp

/-- **Two spheres from the Boussinesq integrals (EA-42.2 without `hBoussinesq₁,₂`).** Each
half-space `i` has compliance `(1 − νᵢ²)/Eᵢ` and its surface displacement inside the contact disk
is `((1 − νᵢ²)/Eᵢ)/π` times the Boussinesq integral of the semi-ellipsoidal pressure. If the
deformed surfaces coincide there, `u₁ + u₂ = δ − (r²/(2R₁) + r²/(2R₂))` for `0 ≤ r < a`, and the
pressure carries the load `F`, then `a`, `p₀`, `δ` are the Hertz values for the effective radius
and modulus. -/
theorem hertz_two_spheres_of_boussinesq_integral {R₁ R₂ E₁ ν₁ E₂ ν₂ F a p₀ δ : ℝ}
    (u₁ u₂ : ℝ → ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hν₁ : |ν₁| < 1) (hν₂ : |ν₂| < 1) (ha : 0 < a)
    (hDisp₁ : ∀ r, 0 ≤ r → r < a → u₁ r = (1 - ν₁ ^ 2) / E₁ / π *
      ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    (hDisp₂ : ∀ r, 0 ≤ r → r < a → u₂ r = (1 - ν₂ ^ 2) / E₂ / π *
      ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    (hCompat : ∀ r, 0 ≤ r → r < a →
      u₁ r + u₂ r = δ - (r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂)))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) ∧
      p₀ = maxPressure F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) ∧
      δ = approach F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) := by
  refine hertz_contact_of_boussinesq_integral (fun r => u₁ r + u₂ r) (effRadius_pos hR₁ hR₂)
    (effModulus_pos hE₁ hE₂ hν₁ hν₂) ha (fun r hr hra => ?_) (fun r hr hra => ?_) hLoad
  · show u₁ r + u₂ r = _
    rw [hDisp₁ r hr hra, hDisp₂ r hr hra, inv_effModulus]
    ring
  · show u₁ r + u₂ r = _
    rw [hCompat r hr hra,
      show r ^ 2 / (2 * effRadius R₁ R₂) = r ^ 2 / 2 * (effRadius R₁ R₂)⁻¹ by ring,
      inv_effRadius]
    ring

end Coelestis.Elasticity
