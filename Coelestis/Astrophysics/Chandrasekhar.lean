import Coelestis.Astrophysics.VirialStar

set_option autoImplicit false

/-!
# AC-08 · Chandrasekhar mass of an index-3 polytrope (ultra-relativistic white dwarf)

In the ultra-relativistic limit a fully degenerate electron gas has the equation of state
`P = K ρ^(4/3)`, a polytrope of index `n = 3`. With the Lane–Emden substitution
`ρ(r) = ρ_c θ(r/α)³` and the length scale

  `α² = (n + 1) K ρ_c^(1/n − 1) / (4π G)`, which for `n = 3` is `α² = K ρ_c^(−2/3) / (π G)`,

the star has radius `R = α ξ₁` (`ξ₁` the first zero of `θ`) and mass

  `M = ∫₀^R 4π r² ρ dr = 4π α³ ρ_c ξ₁² |θ'(ξ₁)| = 4π (K/(πG))^(3/2) ξ₁² |θ'(ξ₁)|`.

Because `α³ ρ_c = (K/(πG))^(3/2)` the central density cancels: every index-3 polytrope with the
same `K` and `G` has the same mass, the Chandrasekhar mass, while its radius
`R = √(K/(πG)) ρ_c^(−1/3) ξ₁`; the limit as `ρ_c → ∞` is not separately proved.
The row's formula was checked against the convention above and is correct as given.

Typical physical hypotheses (each theorem states its own assumptions):
* `θ` solves the index-3 Lane–Emden equation (AC-01 `IsLaneEmdenSolution 3 θ`) and `ξ₁ > 0` is its
  first zero: `θ > 0` on `[0, ξ₁)` and `θ(ξ₁) = 0` (AC-08.1 instead covers any index and zero);
* the density profile `ρ(r) = ρ_c θ(r/α)³` with `ρ_c > 0`, `α > 0`, `α² = K ρ_c^(−2/3)/(π G)`;
* for the equilibrium statement, the equation of state `P = K ρ^(4/3)` (real power).

Results:
* AC-08.1 (any index `n`, derived from the Lane–Emden equation in divergence form via AC-13):
  `∫₀^(a ξ₁) 4π r² ρ_c θ(r/a)^n dr = 4π a³ ρ_c (−ξ₁² θ'(ξ₁))` whenever `θ(ξ₁) = 0`.
* AC-08.2: at a first zero `θ'(ξ₁) ≤ 0`, so `|θ'(ξ₁)| = −θ'(ξ₁)`.
* AC-08.3: the index-3 polytrope with the Lane–Emden profile is a Newtonian hydrostatic star
  (AC-13 `IsHydrostaticStar`) of radius `α ξ₁`, with enclosed mass `m(r) = ∫₀^r 4π s² ρ(s) ds`.
* AC-08.4 (scaling): `M = 4π α³ ρ_c ξ₁² |θ'(ξ₁)|`.
* AC-08.5 (Chandrasekhar mass): `M = 4π (K/(πG))^(3/2) ξ₁² |θ'(ξ₁)|`.
* AC-08.6: `M` is the same for any two central densities.
* AC-08.7: the radius is `α ξ₁ = √(K/(πG)) ρ_c^(−1/3) ξ₁`.

Proof sketch: AC-13.5 turns the Lane–Emden solution into a hydrostatic star with enclosed mass
`−4π a³ ρ_c (r/a)² θ'(r/a)`, and AC-13.1 identifies that mass with the integral of `4π r² ρ`.
The integrand is non-negative up to the first zero, which gives the sign of `θ'(ξ₁)`. The equation
of state agrees with `P_c θ⁴`, `P_c = K ρ_c^(4/3)`, on `[0, R]` because `θ ≥ 0` there, and
`4 P_c = 4π G α² ρ_c²` is the `n = 3` case of the AC-13.5 scale condition. Real-power algebra gives
`α³ ρ_c = (K/(πG))^(3/2)`.

Not covered: the existence of an index-3 Lane–Emden solution with a first zero (no closed form;
the origin is a singular point), so the numerical value `ξ₁² |θ'(ξ₁)| ≈ 2.018` and hence
`M_Ch ≈ 5.84 μ_e⁻² M_☉` are not proved; the derivation of `K = (hc/8)(3/π)^(1/3)/(m_u μ_e)^(4/3)`
from the ultra-relativistic degenerate electron gas (SR-06 energy–momentum relation, Fermi
statistics); the full Chandrasekhar equation of state interpolating between `n = 3/2` and `n = 3`
and the statement that `M_Ch` is a maximum mass; general-relativistic, rotating, magnetic and
finite-temperature corrections. Positivity of `K` and `G` is not assumed separately: `α² > 0`
with `ρ_c > 0` forces `K/(πG) > 0`, which is all the proofs use; physical models need `K > 0`, `G > 0`.
-/

namespace Coelestis.Astrophysics

open Real Set intervalIntegral

/-- AC-08.1: for a Lane–Emden solution of any index `n` with a zero at `ξ₁ > 0`, the mass integral
of the profile `ρ = ρ_c θ(r/a)^n` over the star of radius `a ξ₁` is `4π a³ ρ_c (−ξ₁² θ'(ξ₁))`. -/
theorem IsLaneEmdenSolution.mass_integral {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) {a ρc ξ₁ : ℝ} (ha : 0 < a) (hξ₁ : 0 < ξ₁)
    (hzero : θ ξ₁ = 0) :
    ∫ r in (0)..(a * ξ₁), 4 * π * r ^ 2 * (ρc * θ (r / a) ^ n) =
      4 * π * a ^ 3 * ρc * (-(ξ₁ ^ 2 * deriv θ ξ₁)) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hStar := hθ.isHydrostaticStar (G := 1) (ρc := ρc)
    (Pc := 4 * π * 1 * a ^ 2 * ρc ^ 2 / ((n : ℝ) + 1))
    ha hξ₁ hzero (by field_simp)
  have h := hStar.mass_eq_integral (r := a * ξ₁) (by positivity) le_rfl
  rw [← h, mul_div_cancel_left₀ ξ₁ ha.ne']
  ring

/-- AC-08.2: at the first zero `ξ₁` of a Lane–Emden solution, `θ'(ξ₁) ≤ 0`. -/
theorem IsLaneEmdenSolution.deriv_nonpos_of_firstZero {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁)
    (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ) (hzero : θ ξ₁ = 0) :
    deriv θ ξ₁ ≤ 0 := by
  have h := hθ.mass_integral (a := 1) (ρc := 1) one_pos hξ₁ hzero
  have hnn : 0 ≤ ∫ r in (0)..(1 * ξ₁), 4 * π * r ^ 2 * (1 * θ (r / 1) ^ n) := by
    refine intervalIntegral.integral_nonneg (by positivity) fun u hu => ?_
    have hθu : 0 ≤ θ u := by
      rw [one_mul] at hu
      rcases hu.2.lt_or_eq with hlt | heq
      · exact (hpos u ⟨hu.1, hlt⟩).le
      · rw [heq, hzero]
    rw [div_one]
    positivity
  rw [h] at hnn
  by_contra hneg
  have hlt : 0 < 4 * π * 1 ^ 3 * 1 * (ξ₁ ^ 2 * deriv θ ξ₁) := by
    have := not_le.1 hneg
    positivity
  linarith

/-- On `[0, ξ₁]` a Lane–Emden solution with first zero `ξ₁` is non-negative. -/
private lemma nonneg_of_firstZero {θ : ℝ → ℝ} {ξ₁ : ℝ} (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hzero : θ ξ₁ = 0) {ξ : ℝ} (hξ : ξ ∈ Icc 0 ξ₁) : 0 ≤ θ ξ := by
  rcases hξ.2.lt_or_eq with hlt | heq
  · exact (hpos ξ ⟨hξ.1, hlt⟩).le
  · rw [heq, hzero]

/-- AC-08.3: an index-3 polytrope `P = K ρ^(4/3)` with density `ρ = ρ_c θ(r/α)³`, where `θ` is a
Lane–Emden solution of index 3 with first zero `ξ₁` and `α² = K ρ_c^(−2/3)/(π G)`, is a Newtonian
hydrostatic star of radius `α ξ₁` whose enclosed mass is `m(r) = ∫₀^r 4π s² ρ(s) ds`. -/
theorem chandrasekhar_isHydrostaticStar {K G ρc α ξ₁ : ℝ} {θ ρ P : ℝ → ℝ}
    (hρc : 0 < ρc) (hα : 0 < α) (hαsq : α ^ 2 = K * ρc ^ (-(2 / 3 : ℝ)) / (π * G))
    (hθ : IsLaneEmdenSolution 3 θ) (hξ₁ : 0 < ξ₁) (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hzero : θ ξ₁ = 0) (hρ : ∀ r, ρ r = ρc * θ (r / α) ^ 3)
    (hEoS : ∀ r, P r = K * ρ r ^ (4 / 3 : ℝ)) :
    IsHydrostaticStar G (α * ξ₁) ρ P (fun r => ∫ s in (0)..r, 4 * π * s ^ 2 * ρ s) := by
  have hG : π * G ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hαsq
    exact (pow_pos hα 2).ne' hαsq
  have hρfun : ρ = fun r => ρc * θ (r / α) ^ 3 := funext hρ
  have hscale : ((3 : ℕ) + 1 : ℝ) * (K * ρc ^ (4 / 3 : ℝ)) = 4 * π * G * α ^ 2 * ρc ^ 2 := by
    have hpow : ρc ^ (-(2 / 3 : ℝ)) * ρc ^ 2 = ρc ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hρc]
      norm_num
    have hG0 : G ≠ 0 := right_ne_zero_of_mul hG
    rw [hαsq, ← hpow]
    field_simp
    ring
  have hS := hθ.isHydrostaticStar hα hξ₁ hzero hscale
  rw [← hρfun] at hS
  have hR : 0 < α * ξ₁ := mul_pos hα hξ₁
  -- the equation of state agrees with `P_c θ⁴` on the star
  have hPeq : EqOn P (fun r => K * ρc ^ (4 / 3 : ℝ) * θ (r / α) ^ (3 + 1)) (Icc 0 (α * ξ₁)) := by
    intro r hr
    have hθr : 0 ≤ θ (r / α) := nonneg_of_firstZero hpos hzero
      ⟨div_nonneg hr.1 hα.le, by rw [div_le_iff₀ hα]; linarith [hr.2]⟩
    simp only
    rw [hEoS, hρ, Real.mul_rpow hρc.le (by positivity), ← Real.rpow_natCast (θ (r / α)) 3,
      ← Real.rpow_mul hθr]
    norm_num
    ring
  -- the integral mass agrees with the Lane–Emden mass on the star
  have hmeq : EqOn (fun r => ∫ s in (0)..r, 4 * π * s ^ 2 * ρ s)
      (fun r => -(4 * π * α ^ 3 * ρc * ((r / α) ^ 2 * deriv θ (r / α)))) (Icc 0 (α * ξ₁)) :=
    fun r hr => (hS.mass_eq_integral hr.1 hr.2).symm
  have hev : ∀ {f g : ℝ → ℝ}, EqOn f g (Icc 0 (α * ξ₁)) → ∀ r ∈ Ioo 0 (α * ξ₁),
      f =ᶠ[nhds r] g := fun {f g} hfg r hr =>
    Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun x hx => hfg (Ioo_subset_Icc_self hx)
  refine ⟨hR, hS.continuousOn_density, hS.continuousOn_pressure.congr hPeq,
    hS.continuousOn_mass.congr hmeq, by simp, ?_, ?_, ?_⟩
  · intro r hr
    exact (hS.mass_continuity r hr).congr_of_eventuallyEq (hev hmeq r hr)
  · intro r hr
    have hm := hmeq (Ioo_subset_Icc_self hr)
    simp only at hm
    rw [hm]
    exact (hS.hydrostatic r hr).congr_of_eventuallyEq (hev hPeq r hr)
  · rw [hPeq (right_mem_Icc.2 hR.le)]
    exact hS.pressure_surface

/-- AC-08.4 (mass scaling): the mass of the index-3 Lane–Emden star is
`M = ∫₀^(α ξ₁) 4π r² ρ dr = 4π α³ ρ_c ξ₁² |θ'(ξ₁)|`. -/
theorem chandrasekhar_mass_scaling {ρc α ξ₁ : ℝ} {θ ρ : ℝ → ℝ} (hα : 0 < α)
    (hθ : IsLaneEmdenSolution 3 θ) (hξ₁ : 0 < ξ₁) (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hzero : θ ξ₁ = 0) (hρ : ∀ r, ρ r = ρc * θ (r / α) ^ 3) :
    ∫ r in (0)..(α * ξ₁), 4 * π * r ^ 2 * ρ r =
      4 * π * α ^ 3 * ρc * (ξ₁ ^ 2 * |deriv θ ξ₁|) := by
  simp only [hρ]
  rw [hθ.mass_integral hα hξ₁ hzero, abs_of_nonpos (hθ.deriv_nonpos_of_firstZero hξ₁ hpos hzero)]
  ring

/-- `α³ ρ_c = (K/(πG))^(3/2)` when `α² = K ρ_c^(−2/3)/(π G)`. -/
private lemma chandrasekhar_scale_cube {K G ρc α : ℝ} (hρc : 0 < ρc) (hα : 0 < α)
    (hαsq : α ^ 2 = K * ρc ^ (-(2 / 3 : ℝ)) / (π * G)) :
    K / (π * G) = α ^ 2 * ρc ^ (2 / 3 : ℝ) ∧ α ^ 3 * ρc = (K / (π * G)) ^ (3 / 2 : ℝ) := by
  have hc : K / (π * G) = α ^ 2 * ρc ^ (2 / 3 : ℝ) := by
    rw [hαsq, mul_div_right_comm, mul_assoc, ← Real.rpow_add hρc]
    norm_num
  refine ⟨hc, ?_⟩
  rw [hc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast α 2,
    ← Real.rpow_mul hα.le, ← Real.rpow_mul hρc.le]
  norm_num

/-- AC-08.5 (Chandrasekhar mass): `M = 4π (K/(πG))^(3/2) ξ₁² |θ'(ξ₁)|` for the index-3 polytrope
with `α² = K ρ_c^(−2/3)/(π G)`. -/
theorem chandrasekhar_mass {K G ρc α ξ₁ : ℝ} {θ ρ : ℝ → ℝ}
    (hρc : 0 < ρc) (hα : 0 < α) (hαsq : α ^ 2 = K * ρc ^ (-(2 / 3 : ℝ)) / (π * G))
    (hθ : IsLaneEmdenSolution 3 θ) (hξ₁ : 0 < ξ₁) (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hzero : θ ξ₁ = 0) (hρ : ∀ r, ρ r = ρc * θ (r / α) ^ 3) :
    ∫ r in (0)..(α * ξ₁), 4 * π * r ^ 2 * ρ r =
      4 * π * (K / (π * G)) ^ (3 / 2 : ℝ) * (ξ₁ ^ 2 * |deriv θ ξ₁|) := by
  rw [chandrasekhar_mass_scaling hα hθ hξ₁ hpos hzero hρ,
    ← (chandrasekhar_scale_cube hρc hα hαsq).2]
  ring

/-- AC-08.6: the mass of the index-3 Lane–Emden star does not depend on the central density:
two stars with the same `K`, `G`, `θ`, `ξ₁` and central densities `ρ_c`, `ρ_c'` (scales `α`, `α'`)
have equal mass. -/
theorem chandrasekhar_mass_independent {K G ρc ρc' α α' ξ₁ : ℝ} {θ ρ ρ' : ℝ → ℝ}
    (hρc : 0 < ρc) (hα : 0 < α) (hαsq : α ^ 2 = K * ρc ^ (-(2 / 3 : ℝ)) / (π * G))
    (hρc' : 0 < ρc') (hα' : 0 < α') (hαsq' : α' ^ 2 = K * ρc' ^ (-(2 / 3 : ℝ)) / (π * G))
    (hθ : IsLaneEmdenSolution 3 θ) (hξ₁ : 0 < ξ₁) (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hzero : θ ξ₁ = 0) (hρ : ∀ r, ρ r = ρc * θ (r / α) ^ 3)
    (hρ' : ∀ r, ρ' r = ρc' * θ (r / α') ^ 3) :
    ∫ r in (0)..(α * ξ₁), 4 * π * r ^ 2 * ρ r = ∫ r in (0)..(α' * ξ₁), 4 * π * r ^ 2 * ρ' r := by
  rw [chandrasekhar_mass hρc hα hαsq hθ hξ₁ hpos hzero hρ,
    chandrasekhar_mass hρc' hα' hαsq' hθ hξ₁ hpos hzero hρ']

/-- AC-08.7: the radius of the index-3 Lane–Emden star is `α ξ₁ = √(K/(πG)) ρ_c^(−1/3) ξ₁`. -/
theorem chandrasekhar_radius {K G ρc α ξ₁ : ℝ} (hρc : 0 < ρc) (hα : 0 < α)
    (hαsq : α ^ 2 = K * ρc ^ (-(2 / 3 : ℝ)) / (π * G)) :
    α * ξ₁ = √(K / (π * G)) * ρc ^ (-(1 / 3 : ℝ)) * ξ₁ := by
  have hc := (chandrasekhar_scale_cube hρc hα hαsq).1
  have hsq : √(K / (π * G)) = α * ρc ^ (1 / 3 : ℝ) := by
    rw [hc, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [show α * ρc ^ (1 / 3 : ℝ) * (α * ρc ^ (1 / 3 : ℝ)) =
      α ^ 2 * (ρc ^ (1 / 3 : ℝ) * ρc ^ (1 / 3 : ℝ)) by ring, ← Real.rpow_add hρc]
    norm_num
  rw [hsq, mul_assoc α, ← Real.rpow_add hρc]
  norm_num

end Coelestis.Astrophysics
