import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Coelestis.Astrophysics.LaneEmden

set_option autoImplicit false

/-!
# AC-13 · Newtonian hydrostatic equilibrium and the virial theorem for a star

A static, spherically symmetric, non-rotating star of radius `R` in Newtonian gravity is described
by its density `ρ(r)`, pressure `P(r)` and enclosed mass `m(r)` as functions of the radius `r`.
`IsHydrostaticStar G R ρ P m` records the equations of stellar structure used here:

* mass continuity `dm/dr = 4π r² ρ` on `0 < r < R`, with `m(0) = 0`;
* hydrostatic equilibrium `dP/dr = −G m ρ / r²` on `0 < r < R`;
* surface condition `P(R) = 0`;
* regular centre: `ρ`, `P` and `m` are continuous on the closed interval `[0, R]` (in particular
  finite at `r = 0`).

The **gravitational potential energy** is taken in its shell form
`Ω = −∫₀^R G m(r) dm / r = −∫₀^R G m(r) ρ(r) 4π r dr`. For an ideal
**monatomic** gas the internal (thermal kinetic) energy density is `(3/2) P`, so the thermal energy
is `K = (3/2) ∫₀^R P 4π r² dr`.

Results:
* AC-13.1: `m(r) = ∫₀^r 4π s² ρ(s) ds` for `0 ≤ r ≤ R`.
* AC-13.2 (virial identity): `3 ∫₀^R P 4π r² dr = −Ω`, from `d(r³P)/dr = 3r²P − G m ρ r` and
  `r³P = 0` at both ends.
* AC-13.3 (virial theorem): `2K + Ω = 0` for an ideal monatomic gas.
* AC-13.4: the uniform-density star `ρ = ρ₀`, `m = (4π/3) ρ₀ r³`, `P = (2π/3) G ρ₀² (R² − r²)` is
  a hydrostatic star and `Ω = −(3/5) G M² / R` with `M = m(R)`.
* AC-13.5 (Lane–Emden profiles, reusing AC-01 `IsLaneEmdenSolution`): a solution `θ` of index
  `n` with a zero at `ξ₁ > 0` gives profiles satisfying `IsHydrostaticStar`, with radius `a ξ₁`,
  `ρ = ρ_c θ(r/a)^n`, `P = P_c θ(r/a)^(n+1)` and `m = −4π a³ ρ_c (r/a)² θ'(r/a)`, whenever
  `(n + 1) P_c = 4π G a² ρ_c²`. Positivity, the first-zero condition and a polytropic
  equation of state are not proved; the index `n` may be zero.

Not covered: the equivalence of the shell form of `Ω` with the pair double integral
`−(G/2) ∬ ρ ρ' / |x − x'|` or with `∫ ρ Φ / 2`; the Poisson-equation route to hydrostatic
equilibrium; the converse of AC-13.5 (that every polytropic hydrostatic star comes from a
Lane–Emden solution, which needs `ρ > 0` inside the star and the real power `ρ^(1/n)`); equations of state
other than the ideal monatomic gas (`K = (3/2)∫P dV` is a hypothesis-free definition, its meaning
as kinetic energy is the modelling assumption); time-dependent, rotating, magnetized or
relativistic stars (AC-10); stars with an infinite radius. Positivity of `G`, `ρ` or `P` is not
assumed, since the identity does not need it. The particle virial theorem of classical mechanics
(MD-08, vendored lean-mechanics `ClassicalMechanics.ParticleSystem.virial`) is a different,
time-averaged statement and is not used.
-/

namespace Coelestis.Astrophysics

open Real Set intervalIntegral

/-- Newtonian hydrostatic star of radius `R` with density `ρ`, pressure `P` and enclosed mass `m`
(gravitational constant `G`): mass continuity, hydrostatic equilibrium, `m(0) = 0`, `P(R) = 0`,
and continuity of `ρ`, `P`, `m` on `[0, R]` (regular centre). -/
structure IsHydrostaticStar (G R : ℝ) (ρ P m : ℝ → ℝ) : Prop where
  radius_pos : 0 < R
  continuousOn_density : ContinuousOn ρ (Icc 0 R)
  continuousOn_pressure : ContinuousOn P (Icc 0 R)
  continuousOn_mass : ContinuousOn m (Icc 0 R)
  mass_centre : m 0 = 0
  mass_continuity : ∀ r ∈ Ioo 0 R, HasDerivAt m (4 * π * r ^ 2 * ρ r) r
  hydrostatic : ∀ r ∈ Ioo 0 R, HasDerivAt P (-(G * m r * ρ r / r ^ 2)) r
  pressure_surface : P R = 0

/-- Gravitational potential energy `Ω = −∫₀^R G m dm / r = −∫₀^R G m(r) ρ(r) 4π r dr`. -/
noncomputable def gravitationalEnergy (G R : ℝ) (ρ m : ℝ → ℝ) : ℝ :=
  -∫ r in (0)..R, G * m r * ρ r * (4 * π * r)

/-- Volume integral of the pressure, `∫₀^R P(r) 4π r² dr`. -/
noncomputable def pressureIntegral (R : ℝ) (P : ℝ → ℝ) : ℝ :=
  ∫ r in (0)..R, P r * (4 * π * r ^ 2)

/-- Thermal energy of an ideal monatomic gas, `K = (3/2) ∫ P dV`. -/
noncomputable def monatomicThermalEnergy (R : ℝ) (P : ℝ → ℝ) : ℝ :=
  3 / 2 * pressureIntegral R P

/-- AC-13.1: the enclosed mass is `m(r) = ∫₀^r 4π s² ρ(s) ds` for `0 ≤ r ≤ R`. -/
theorem IsHydrostaticStar.mass_eq_integral {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    m r = ∫ s in (0)..r, 4 * π * s ^ 2 * ρ s := by
  have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc le_rfl hrR
  have hint : IntervalIntegrable (fun s => 4 * π * s ^ 2 * ρ s) MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr0]
    exact (continuousOn_const.mul (continuousOn_pow 2)).mul
      (hStar.continuousOn_density.mono hsub)
  rw [integral_eq_sub_of_hasDerivAt_of_le hr0 (hStar.continuousOn_mass.mono hsub)
    (fun s hs => hStar.mass_continuity s ⟨hs.1, hs.2.trans_le hrR⟩) hint, hStar.mass_centre,
    sub_zero]

/-- AC-13.2 (virial identity): `3 ∫₀^R P 4π r² dr = −Ω`. -/
theorem IsHydrostaticStar.three_pressureIntegral {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) :
    3 * pressureIntegral R P = -gravitationalEnergy G R ρ m := by
  have hR := hStar.radius_pos
  set f' : ℝ → ℝ := fun r => 3 * (P r * (4 * π * r ^ 2)) - G * m r * ρ r * (4 * π * r)
    with hf'
  have hcont' : ContinuousOn f' (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact (continuousOn_const.mul (hStar.continuousOn_pressure.mul (continuousOn_const.mul
      (continuousOn_pow 2)))).sub (((continuousOn_const.mul hStar.continuousOn_mass).mul
      hStar.continuousOn_density).mul (continuousOn_const.mul continuousOn_id))
  have hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt (fun r => 4 * π * r ^ 3 * P r) (f' r) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have h := ((hasDerivAt_pow 3 r).const_mul (4 * π)).mul (hStar.hydrostatic r hr)
    convert h using 1
    simp only [hf']
    field_simp
    ring
  have hcont : ContinuousOn (fun r => 4 * π * r ^ 3 * P r) (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_pow 3)).mul hStar.continuousOn_pressure
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hR.le hcont hderiv
    (hcont'.intervalIntegrable)
  simp only [hStar.pressure_surface, mul_zero] at hFTC
  have hP : IntervalIntegrable (fun r => 3 * (P r * (4 * π * r ^ 2))) MeasureTheory.volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact continuousOn_const.mul (hStar.continuousOn_pressure.mul (continuousOn_const.mul
      (continuousOn_pow 2)))
  have hΩ : IntervalIntegrable (fun r => G * m r * ρ r * (4 * π * r)) MeasureTheory.volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact ((continuousOn_const.mul hStar.continuousOn_mass).mul
      hStar.continuousOn_density).mul (continuousOn_const.mul continuousOn_id)
  rw [hf', integral_sub hP hΩ, integral_const_mul] at hFTC
  unfold pressureIntegral gravitationalEnergy
  linarith

/-- AC-13.3 (virial theorem): for an ideal monatomic gas, `2K + Ω = 0`. -/
theorem IsHydrostaticStar.virial {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) :
    2 * monatomicThermalEnergy R P + gravitationalEnergy G R ρ m = 0 := by
  have h := hStar.three_pressureIntegral
  unfold monatomicThermalEnergy
  linarith

/-- Enclosed mass of the uniform-density star, `(4π/3) ρ₀ r³`. -/
noncomputable def uniformMass (ρ₀ r : ℝ) : ℝ := 4 * π / 3 * ρ₀ * r ^ 3

/-- Pressure of the uniform-density star of radius `R`, `(2π/3) G ρ₀² (R² − r²)`. -/
noncomputable def uniformPressure (G R ρ₀ r : ℝ) : ℝ := 2 * π / 3 * G * ρ₀ ^ 2 * (R ^ 2 - r ^ 2)

/-- AC-13.4: the uniform-density star is a hydrostatic star, and its gravitational energy is
`Ω = −(3/5) G M² / R` with total mass `M = (4π/3) ρ₀ R³`. -/
theorem uniformStar {G R ρ₀ : ℝ} (hR : 0 < R) :
    IsHydrostaticStar G R (fun _ => ρ₀) (uniformPressure G R ρ₀) (uniformMass ρ₀) ∧
      gravitationalEnergy G R (fun _ => ρ₀) (uniformMass ρ₀) =
        -(3 / 5 * G * uniformMass ρ₀ R ^ 2 / R) := by
  have hR0 : R ≠ 0 := hR.ne'
  refine ⟨⟨hR, continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold uniformPressure; fun_prop
  · unfold uniformMass; fun_prop
  · simp [uniformMass]
  · intro r _
    have h := ((hasDerivAt_pow 3 r).const_mul (4 * π / 3 * ρ₀))
    convert h using 1
    · funext x; simp [uniformMass]
    · push_cast; ring
  · intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have h := (((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (2 * π / 3 * G * ρ₀ ^ 2))
    convert h using 1
    · funext x; simp [uniformPressure]
    · simp only [uniformMass]
      field_simp
      ring
  · simp [uniformPressure]
  · unfold gravitationalEnergy uniformMass
    have : (fun r => G * (4 * π / 3 * ρ₀ * r ^ 3) * ρ₀ * (4 * π * r)) =
        fun r => (16 * π ^ 2 / 3 * G * ρ₀ ^ 2) * r ^ 4 := by
      funext r; ring
    rw [this, integral_const_mul, integral_pow]
    field_simp
    ring

/-- A Lane–Emden solution is continuous on `[0, ∞)`. -/
lemma IsLaneEmdenSolution.continuousOn_Ici {n : ℕ} {θ : ℝ → ℝ} (hθ : IsLaneEmdenSolution n θ) :
    ContinuousOn θ (Ici 0) := by
  intro ξ hξ
  rcases (mem_Ici.1 hξ).eq_or_lt with h | h
  · subst h; exact hθ.2.1.continuousAt.continuousWithinAt
  · exact (hθ.2.2 ξ h).1.continuousAt.continuousWithinAt

/-- Near the centre `|ξ² θ'(ξ)| ≤ C ξ` for `0 < ξ ≤ 1`. -/
lemma IsLaneEmdenSolution.exists_bound_massFunction {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) :
    ∃ C, ∀ ξ, 0 < ξ → ξ ≤ 1 → |ξ ^ 2 * deriv θ ξ| ≤ C * ξ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ.continuousOn_Ici.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  refine ⟨4 * M + M ^ n, fun ξ hξ hξ1 => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  -- mean value theorem for θ on [ξ/2, ξ]
  have hhalf : ξ / 2 < ξ := by linarith
  obtain ⟨c, hc, hcslope⟩ := exists_deriv_eq_slope θ hhalf
    (hθ.continuousOn_Ici.mono fun x hx => mem_Ici.2 (by linarith [hx.1]))
    (fun x hx => (hθ.2.2 x (by linarith [hx.1])).1.differentiableWithinAt)
  have hc0 : 0 < c := by linarith [hc.1]
  have hθξ : |θ ξ| ≤ M := hM ξ ⟨hξ.le, hξ1⟩
  have hθh : |θ (ξ / 2)| ≤ M := hM (ξ / 2) ⟨by linarith, by linarith⟩
  have hgc : |c ^ 2 * deriv θ c| ≤ 4 * M * ξ := by
    rw [hcslope, abs_mul, abs_div, abs_of_pos (by linarith : (0:ℝ) < ξ - ξ / 2),
      abs_of_pos (by positivity : (0:ℝ) < c ^ 2)]
    have hnum : |θ ξ - θ (ξ / 2)| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    have hc2 : c ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hc0.le hc.2.le 2
    rw [show ξ - ξ / 2 = ξ / 2 by ring, mul_div_assoc', div_le_iff₀ (by linarith)]
    calc c ^ 2 * |θ ξ - θ (ξ / 2)| ≤ ξ ^ 2 * (2 * M) :=
          mul_le_mul hc2 hnum (abs_nonneg _) (by positivity)
      _ = 4 * M * ξ * (ξ / 2) := by ring
  -- mean value inequality for g = ξ² θ' on [c, ξ]
  have hderiv : ∀ x ∈ Icc c ξ, HasDerivWithinAt (fun x => x ^ 2 * deriv θ x)
      (-(x ^ 2 * θ x ^ n)) (Icc c ξ) x := fun x hx =>
    (hθ.divergence_form (by linarith [hx.1])).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico c ξ, ‖-(x ^ 2 * θ x ^ n)‖ ≤ M ^ n := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have hθx : |θ x| ≤ M := hM x ⟨hx0.le, hx1⟩
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hx0]
    calc x ^ 2 * |θ x| ^ n ≤ 1 * M ^ n :=
          mul_le_mul (pow_le_one₀ hx0.le hx1) (pow_le_pow_left₀ (abs_nonneg _) hθx n)
            (by positivity) zero_le_one
      _ = M ^ n := one_mul _
  have hmvi := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound ξ
    ⟨hc.2.le, le_rfl⟩
  rw [Real.norm_eq_abs] at hmvi
  have hcξ : ξ - c ≤ ξ := by linarith
  calc |ξ ^ 2 * deriv θ ξ|
      ≤ |ξ ^ 2 * deriv θ ξ - c ^ 2 * deriv θ c| + |c ^ 2 * deriv θ c| := by
        have := abs_add_le (ξ ^ 2 * deriv θ ξ - c ^ 2 * deriv θ c) (c ^ 2 * deriv θ c)
        simpa using this
    _ ≤ M ^ n * (ξ - c) + 4 * M * ξ := add_le_add hmvi hgc
    _ ≤ M ^ n * ξ + 4 * M * ξ := by gcongr
    _ = (4 * M + M ^ n) * ξ := by ring

/-- The mass function `ξ² θ'(ξ)` is continuous on `[0, ∞)`. -/
lemma IsLaneEmdenSolution.continuousOn_massFunction {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) :
    ContinuousOn (fun ξ => ξ ^ 2 * deriv θ ξ) (Ici 0) := by
  intro ξ hξ
  rcases (mem_Ici.1 hξ).eq_or_lt with h | h
  · subst h
    obtain ⟨C, hC⟩ := hθ.exists_bound_massFunction
    rw [ContinuousWithinAt, show (0 : ℝ) ^ 2 * deriv θ 0 = 0 by simp]
    have hlim : Filter.Tendsto (fun x : ℝ => C * x) (nhdsWithin 0 (Ici 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with x hx hx1
    rcases (mem_Ici.1 hx).eq_or_lt with h0 | h0
    · subst h0; simp
    · rw [Real.norm_eq_abs]; exact hC x h0 (le_of_lt hx1)
  · exact ((continuousAt_id.pow 2).mul
      (hθ.2.2 ξ h).2.differentiableAt.continuousAt).continuousWithinAt

/-- AC-13.5: a Lane–Emden solution with a zero at `ξ₁ > 0` gives profiles satisfying
the hydrostatic equations at radius `R = a ξ₁`, with `ρ = ρ_c θ(r/a)^n`, `P = P_c θ(r/a)^(n+1)`,
and `m = −4π a³ ρ_c (r/a)² θ'(r/a)`, provided `(n + 1) P_c = 4π G a² ρ_c²`. -/
theorem IsLaneEmdenSolution.isHydrostaticStar {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) {G a ρc Pc ξ₁ : ℝ} (ha : 0 < a) (hξ₁ : 0 < ξ₁)
    (hzero : θ ξ₁ = 0) (hscale : (n + 1) * Pc = 4 * π * G * a ^ 2 * ρc ^ 2) :
    IsHydrostaticStar G (a * ξ₁) (fun r => ρc * θ (r / a) ^ n)
      (fun r => Pc * θ (r / a) ^ (n + 1))
      (fun r => -(4 * π * a ^ 3 * ρc * ((r / a) ^ 2 * deriv θ (r / a)))) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hmaps : MapsTo (fun r : ℝ => r / a) (Icc 0 (a * ξ₁)) (Ici 0) :=
    fun r hr => mem_Ici.2 (div_nonneg hr.1 ha.le)
  have hdiv : ContinuousOn (fun r : ℝ => r / a) (Icc 0 (a * ξ₁)) :=
    (continuous_id.div_const a).continuousOn
  have hθc := hθ.continuousOn_Ici.comp hdiv hmaps
  have hgc := hθ.continuousOn_massFunction.comp hdiv hmaps
  refine ⟨by positivity, continuousOn_const.mul (hθc.pow n),
    continuousOn_const.mul (hθc.pow (n + 1)), (continuousOn_const.mul hgc).neg,
    by simp, ?_, ?_, ?_⟩
  · intro r hr
    have hξ : 0 < r / a := div_pos hr.1 ha
    refine (((hθ.divergence_form hξ).comp r ((hasDerivAt_id r).div_const a)).const_mul
      (4 * π * a ^ 3 * ρc)).neg.congr_deriv ?_
    field_simp
  · intro r hr
    have hξ : 0 < r / a := div_pos hr.1 ha
    have hr0 : r ≠ 0 := hr.1.ne'
    have hθd : HasDerivAt θ (deriv θ (r / a)) (r / a) :=
      (hθ.2.2 (r / a) hξ).1.hasDerivAt
    refine (((hθd.comp r ((hasDerivAt_id r).div_const a)).pow (n + 1)).const_mul Pc).congr_deriv ?_
    simp only [id, Function.comp_apply]
    push_cast
    field_simp
    linear_combination (θ (r / a) ^ n * deriv θ (r / a)) * hscale
  · simp [mul_div_cancel_left₀ ξ₁ ha0, hzero]

end Coelestis.Astrophysics
