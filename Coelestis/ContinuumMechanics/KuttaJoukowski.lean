import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option autoImplicit false

/-!
# FL-12 · Kutta–Joukowski lift theorem (proof)

Proofs of the statements in `CoelestisStatements/ContinuumMechanics/KuttaJoukowski.lean`, under the
same names, using only Mathlib (`circleIntegral`, Cauchy's theorem on an annulus, `IsBigO`).

Proof sketch:
1. Decay lemma `circleIntegral_eq_zero_of_isBigO`: if `f` is holomorphic on `|z| ≥ R` and
   `f = O(z⁻²)` at infinity, then `∮_{|z|=R} f = ∮_{|z|=r} f` for every `r ≥ R`
   (`circleIntegral_eq_of_differentiable_on_annulus_off_countable`), and the latter is at most
   `2π r · c / r² → 0`; hence it is `0`.
2. With `∮ 1 dz = 0` and `∮ z⁻¹ dz = 2π i`, any `f = A + B/z + O(z⁻²)` holomorphic on `|z| ≥ R` has
   `∮ f = 2π i B`. For `W` with `B = Γ/(2π i)` this is FL-12.1.
3. `W² = U² + 2U Γ/(2π i z) + E` with `E = r (r + 2(U + q)) + q²`, where `q = Γ/(2π i z) = O(1)`
   and the remainder `r = W − U − q = O(z⁻²)`; so `E = O(z⁻²)` and `∮ W² = 2π i · 2U Γ/(2π i) = 2UΓ`.
   Multiplying by `i ρ / 2` gives FL-12.2; FL-12.3 takes real and imaginary parts.
4. Cylinder (FL-12.4): `W` is holomorphic on `|z| ≥ a` and `W − U − q = −U a² z⁻²`, so step 3 gives
   `∮_{|z|=a} W² = 2UΓ`. On `|z| = a`, `a²/z = z̄`, so `z W = U (z − z̄) + Γ/(2π i)` is purely
   imaginary (no flow through the surface), which gives `|W|² z = conj(−W² z)` pointwise. With
   Bernoulli's law the force integrand is `(p∞ + ρU²/2) z − (ρ/2) |W|² z`; the first term integrates
   to `0` and the second to `(ρ/2) conj(i ∮ W² dz) = −i ρ U Γ`.

Catalogue id FL-12 (propositions FL-12.1 to FL-12.4).
-/

open scoped ComplexConjugate
open Real Complex MeasureTheory Filter Asymptotics Metric Bornology Topology

namespace Coelestis.ContinuumMechanics

/-- The **Blasius force integral** `(i ρ / 2) ∮_{|z|=R} W(z)² dz` for fluid density `ρ`, complex
velocity `W = u − i v` and a circle of radius `R` around the body. By Blasius' theorem it equals
`F_x − i F_y`, the force per unit span on the body. -/
noncomputable def blasiusForce (ρ : ℝ) (W : ℂ → ℂ) (R : ℝ) : ℂ :=
  I * ρ / 2 * ∮ z in C(0, R), W z ^ 2

/-- Complex velocity `W(z) = U (1 − a²/z²) + Γ / (2π i z)` of the uniform stream `U` past a circular
cylinder of radius `a` centred at the origin, with counterclockwise circulation `Γ`. -/
noncomputable def cylinderW (U a Γ : ℝ) (z : ℂ) : ℂ :=
  U * (1 - (a : ℂ) ^ 2 / z ^ 2) + Γ / (2 * π * I * z)

/-- The pressure force `−∮ p n ds` on the circle `|z| = a`, written as the complex number
`F_x + i F_y = −∫₀^{2π} p(a e^{iθ}) · a e^{iθ} dθ` (outward normal `e^{iθ}`, arc length `a dθ`). -/
noncomputable def pressureForceOnCircle (p : ℂ → ℝ) (a : ℝ) : ℂ :=
  -∫ θ in (0 : ℝ)..2 * π, (p (circleMap 0 a θ) : ℂ) * circleMap 0 a θ

/-- A function holomorphic outside the circle `|z| = R` that decays like `z⁻²` at infinity has
zero integral over that circle: the integral does not depend on the radius (Cauchy) and is
bounded by `2π c / r` on the circle of radius `r`. -/
theorem circleIntegral_eq_zero_of_isBigO {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f {z | R ≤ ‖z‖})
    (hO : f =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), f z) = 0 := by
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨M, hM⟩ := (Filter.hasBasis_cobounded_norm.eventually_iff).1 hc
  have hint : ∀ ρ, R ≤ ρ → (∮ z in C(0, ρ), f z) = ∮ z in C(0, R), f z := by
    intro ρ hρ
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hR hρ
      Set.countable_empty
    · refine hf.continuousOn.mono ?_
      intro z hz
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, dist_zero_right] at hz
      exact hz.2
    · intro z hz
      simp only [Set.sdiff_empty, Set.mem_sdiff, mem_ball, mem_closedBall, not_le,
        dist_zero_right] at hz
      refine hf.differentiableAt ?_
      exact Filter.mem_of_superset
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hz.2) fun w (hw : R < ‖w‖) => show R ≤ ‖w‖ from le_of_lt hw
  have hbound : ∀ᶠ ρ in atTop, ‖∮ z in C(0, R), f z‖ ≤ 2 * π * c * ρ⁻¹ := by
    filter_upwards [eventually_ge_atTop (max R (max M 1))] with ρ hρ
    have hRρ : R ≤ ρ := le_trans (le_max_left _ _) hρ
    have hMρ : M ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρ
    have hρpos : 0 < ρ := lt_of_lt_of_le hR hRρ
    rw [← hint ρ hRρ]
    calc ‖∮ z in C(0, ρ), f z‖ ≤ 2 * π * ρ * (c * (ρ ^ 2)⁻¹) := by
          apply circleIntegral.norm_integral_le_of_norm_le_const hρpos.le
          intro z hz
          have hz' : ‖z‖ = ρ := by simpa using hz
          have := hM.2 (show M ≤ ‖z‖ by rw [hz']; exact hMρ)
          simpa [hz', norm_inv, norm_pow] using this
      _ = 2 * π * c * ρ⁻¹ := by field_simp
  have ht : Tendsto (fun ρ : ℝ => 2 * π * c * ρ⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 * π * c)
  exact norm_le_zero_iff.mp (ge_of_tendsto ht hbound)


/-- `∮_{|z|=R} (A + B z⁻¹) dz = 2π i B`. -/
theorem circleIntegral_const_add_inv (A B : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), (A + B * z⁻¹)) = 2 * π * I * B := by
  have h1 : CircleIntegrable (fun _ : ℂ => A) 0 R := circleIntegrable_const _ _ _
  have h2 : CircleIntegrable (fun z : ℂ => B * z⁻¹) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => ?_)
    have : ‖z‖ = R := by simpa using hz
    rintro rfl; simp at this; linarith
  rw [circleIntegral.integral_add h1 h2, circleIntegral.integral_const_mul]
  have h0 : (∮ z in C(0, R), A) = 0 := by
    have : (∮ z in C(0, R), A) = ∮ z in C(0, R), A * (z - 0) ^ (0 : ℤ) := by simp
    rw [this, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by norm_num), mul_zero]
  have hinv := circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne'
  simp only [sub_zero] at hinv
  rw [h0, hinv]; ring

/-- If `f(z) = A + B / z + O(z⁻²)` at infinity and `f` is holomorphic outside `|z| = R`, then
`∮_{|z|=R} f dz = 2π i B` (the residue at infinity). -/
theorem circleIntegral_of_tail {f : ℂ → ℂ} {A B : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f {z | R ≤ ‖z‖})
    (hO : (fun z => f z - (A + B * z⁻¹)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), f z) = 2 * π * I * B := by
  have hsub : {z : ℂ | R ≤ ‖z‖} ⊆ {z | z ≠ 0} := fun z hz h => by
    simp only [Set.mem_ofPred_eq, h, norm_zero] at hz; linarith
  have hg : DifferentiableOn ℂ (fun z : ℂ => A + B * z⁻¹) {z | R ≤ ‖z‖} :=
    ((differentiableOn_const A).add ((differentiableOn_const B).mul
      (differentiableOn_inv.mono hsub)))
  have hr := circleIntegral_eq_zero_of_isBigO hR (hf.sub hg) hO
  have hsph : sphere (0 : ℂ) R ⊆ {z | R ≤ ‖z‖} := fun z hz => by
    simp only [mem_sphere_iff_norm, sub_zero] at hz; simp [hz]
  have hci : CircleIntegrable (fun z => f z - (A + B * z⁻¹)) 0 R :=
    ((hf.sub hg).continuousOn.mono hsph).circleIntegrable hR.le
  have hcg : CircleIntegrable (fun z : ℂ => A + B * z⁻¹) 0 R :=
    (hg.continuousOn.mono hsph).circleIntegrable hR.le
  have := circleIntegral.integral_add hci hcg
  simp only [sub_add_cancel] at this
  simp only [Pi.sub_apply] at hr
  rw [this, hr, circleIntegral_const_add_inv A B hR, zero_add]

/-- `Γ/(2π i z) = (Γ/(2π i)) z⁻¹`. -/
private lemma tail_form (Γ : ℝ) (z : ℂ) : (Γ : ℂ) / (2 * π * I * z) = (Γ / (2 * π * I)) * z⁻¹ := by
  field_simp

/-- **FL-12.1 · Circulation of the far field.** If `W` is holomorphic outside the circle `|z| = R`
and `W(z) = U + Γ / (2π i z) + O(z⁻²)` at infinity, then `∮_{|z|=R} W dz = Γ`: the circulation is
`Γ` and the net outflow is zero. -/
theorem circulation_eq {W : ℂ → ℂ} {U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), W z) = Γ := by
  rw [circleIntegral_of_tail (A := U) (B := Γ / (2 * π * I)) hR hW
    (by simpa only [tail_form] using hTail)]
  field_simp

/-- `z⁻² = O(1)` at infinity. -/
private lemma isBigO_inv_sq_one : (fun z : ℂ => (z ^ 2)⁻¹) =O[cobounded ℂ] fun _ => (1 : ℂ) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_cobounded_le_norm 1] with z hz
  simp only [norm_inv, norm_pow, norm_one, one_mul]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)

/-- `B z⁻¹ = O(1)` at infinity. -/
private lemma isBigO_inv_one (B : ℂ) : (fun z : ℂ => B * z⁻¹) =O[cobounded ℂ] fun _ => (1 : ℂ) := by
  refine IsBigO.const_mul_left (IsBigO.of_bound 1 ?_) B
  filter_upwards [eventually_cobounded_le_norm 1] with z hz
  simp only [norm_inv, norm_one, one_mul]
  exact inv_le_one_of_one_le₀ hz

/-- `∮_{|z|=R} W² dz = 2 U Γ` under the far-field hypotheses. -/
theorem circleIntegral_sq_eq {W : ℂ → ℂ} {U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), W z ^ 2) = 2 * (U * Γ) := by
  set B : ℂ := Γ / (2 * π * I)
  have hT : (fun z => W z - (U + B * z⁻¹)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹ := by
    simpa only [tail_form] using hTail
  have hrest : (fun z => W z ^ 2 - (U ^ 2 + 2 * U * B * z⁻¹)) =O[cobounded ℂ]
      fun z => (z ^ 2)⁻¹ := by
    have hq1 := isBigO_inv_one B
    have hr1 := hT.trans isBigO_inv_sq_one
    have hS : (fun z => (W z - (U + B * z⁻¹)) + 2 * ((U : ℂ) + B * z⁻¹)) =O[cobounded ℂ]
        fun _ => (1 : ℂ) :=
      hr1.add (((isBigO_const_one ℂ (U : ℂ) _).add hq1).const_mul_left 2)
    have hq2 : (fun z : ℂ => (B * z⁻¹) ^ 2) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹ := by
      have : (fun z : ℂ => (B * z⁻¹) ^ 2) = fun z => B ^ 2 * (z ^ 2)⁻¹ := by
        funext z; rw [mul_pow, inv_pow]
      rw [this]; exact (isBigO_refl _ _).const_mul_left _
    have hm : (fun z => (W z - (U + B * z⁻¹)) *
        ((W z - (U + B * z⁻¹)) + 2 * ((U : ℂ) + B * z⁻¹))) =O[cobounded ℂ]
        fun z => (z ^ 2)⁻¹ * (1 : ℂ) := IsBigO.mul hT hS
    simp only [mul_one] at hm
    have := hm.add hq2
    refine this.congr_left fun z => ?_
    ring
  have h := circleIntegral_of_tail (A := (U : ℂ) ^ 2) (B := 2 * U * B) hR (hW.pow 2) hrest
  simp only [Pi.pow_apply] at h
  rw [h]
  simp only [B]
  field_simp

/-- **FL-12.2 · Kutta–Joukowski theorem.** If `W` is holomorphic outside the circle `|z| = R` and
`W(z) = U + Γ / (2π i z) + O(z⁻²)` at infinity, the Blasius force is `F_x − i F_y = i ρ U Γ`. -/
theorem kutta_joukowski {W : ℂ → ℂ} {ρ U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    blasiusForce ρ W R = I * (ρ * U * Γ) := by
  rw [blasiusForce, circleIntegral_sq_eq hR hW hTail]
  ring

/-- **FL-12.3 · Zero drag, lift `−ρ U Γ`.** Under the hypotheses of FL-12.2, the drag
`F_x = Re (blasiusForce)` vanishes and the lift `F_y = −Im (blasiusForce)` equals `−ρ U Γ`. -/
theorem kutta_joukowski_drag_lift {W : ℂ → ℂ} {ρ U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (blasiusForce ρ W R).re = 0 ∧ -(blasiusForce ρ W R).im = -(ρ * U * Γ) := by
  rw [kutta_joukowski hR hW hTail]
  simp

/-- The cylinder velocity is holomorphic outside the cylinder. -/
theorem cylinder_differentiableOn {U a Γ : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (cylinderW U a Γ) {z | a ≤ ‖z‖} := by
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl; simp only [Set.mem_ofPred_eq, norm_zero] at hz; linarith
  unfold cylinderW
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := simp [hz0, Real.pi_ne_zero, I_ne_zero])

/-- The cylinder velocity has far field `U + Γ/(2π i z) − U a² z⁻²`. -/
theorem cylinder_tail (U a Γ : ℝ) :
    (fun z => cylinderW U a Γ z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ]
      fun z => (z ^ 2)⁻¹ := by
  have : (fun z => cylinderW U a Γ z - (U + Γ / (2 * π * I * z))) =
      fun z => (-(U * (a : ℂ) ^ 2)) * (z ^ 2)⁻¹ := by
    funext z; simp only [cylinderW]; ring
  rw [this]; exact (isBigO_refl _ _).const_mul_left _

/-- Blasius force on the cylinder with circulation. -/
theorem cylinder_kutta_joukowski {ρ U a Γ : ℝ} (ha : 0 < a) :
    blasiusForce ρ (cylinderW U a Γ) a = I * (ρ * U * Γ) :=
  kutta_joukowski ha (cylinder_differentiableOn ha) (cylinder_tail U a Γ)

/-- No flow through the cylinder surface: on `|z| = a`, `z W(z)` is purely imaginary (the radial
velocity `Re (z W) / a` vanishes). -/
lemma cylinder_noPenetration {U a Γ : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = a) :
    cylinderW U a Γ z * z = -conj (cylinderW U a Γ z * z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hc : conj z = (a : ℂ) ^ 2 / z := by
    rw [eq_div_iff hz0, Complex.conj_mul', hz]
  have hform : cylinderW U a Γ z * z = U * (z - conj z) + Γ / (2 * π * I) := by
    rw [hc]; simp only [cylinderW]; field_simp
  rw [hform]
  simp only [map_add, map_mul, map_sub, map_div₀, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj, map_ofNat]
  field_simp
  ring

/-- Blasius' pointwise identity on the cylinder surface: `|W|² z = conj(−W² z)`. -/
lemma cylinder_blasius_pointwise {U a Γ : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = a) :
    ((‖cylinderW U a Γ z‖ : ℂ) ^ 2) * z = conj (-(cylinderW U a Γ z) ^ 2 * z) := by
  have hw := cylinder_noPenetration (U := U) (Γ := Γ) ha hz
  rw [← Complex.mul_conj']
  simp only [map_mul, map_neg, map_pow] at hw ⊢
  linear_combination (conj (cylinderW U a Γ z)) * hw

/-- **FL-12.4 · Pressure force on a circular cylinder with circulation.** For the flow
`cylinderW U a Γ` past the cylinder `|z| = a` (`a > 0`), if the surface pressure obeys Bernoulli's law
`p = p∞ + (ρ/2)(U² − |W|²)`, the pressure force is `F_x + i F_y = −i ρ U Γ`. -/
theorem cylinder_pressure_force {ρ U a Γ pInf : ℝ} (ha : 0 < a) (p : ℂ → ℝ)
    (hBern : ∀ z : ℂ, ‖z‖ = a → p z = pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a Γ z‖ ^ 2)) :
    pressureForceOnCircle p a = -(I * (ρ * U * Γ)) := by
  set W := cylinderW U a Γ
  have hnorm : ∀ θ : ℝ, ‖circleMap 0 a θ‖ = a := fun θ => by
    simp [abs_of_pos ha]
  have hpt : ∀ θ : ℝ, (p (circleMap 0 a θ) : ℂ) * circleMap 0 a θ =
      ((pInf + ρ / 2 * U ^ 2 : ℝ) : ℂ) * circleMap 0 a θ -
        (ρ / 2 : ℂ) * conj (I * (deriv (circleMap 0 a) θ • W (circleMap 0 a θ) ^ 2)) := by
    intro θ
    have hb := cylinder_blasius_pointwise (U := U) (Γ := Γ) ha (hnorm θ)
    rw [hBern _ (hnorm θ), deriv_circleMap, smul_eq_mul]
    have : I * (circleMap 0 a θ * I * W (circleMap 0 a θ) ^ 2) =
        -W (circleMap 0 a θ) ^ 2 * circleMap 0 a θ := by
      ring_nf; rw [I_sq]; ring
    rw [this, ← hb]
    push_cast
    ring
  have hWc : Continuous fun θ => W (circleMap 0 a θ) :=
    (cylinder_differentiableOn ha).continuousOn.comp_continuous (continuous_circleMap 0 a)
      fun θ => by simp [hnorm θ]
  have hi1 : IntervalIntegrable (fun θ => ((pInf + ρ / 2 * U ^ 2 : ℝ) : ℂ) * circleMap 0 a θ)
      volume 0 (2 * π) :=
    (continuous_const.mul (continuous_circleMap 0 a)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => (ρ / 2 : ℂ) *
      conj (I * (deriv (circleMap 0 a) θ • W (circleMap 0 a θ) ^ 2))) volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [deriv_circleMap, smul_eq_mul]
    exact continuous_const.mul (Complex.continuous_conj.comp (continuous_const.mul
      (((continuous_circleMap 0 a).mul continuous_const).mul (hWc.pow 2))))
  have hz0 : ∫ θ in (0 : ℝ)..2 * π, circleMap 0 a θ = 0 := by
    have h1 : (∮ z in C(0, a), (z - 0) ^ (0 : ℤ)) = 0 :=
      circleIntegral.integral_sub_zpow_of_ne (by norm_num) 0 0 a
    simp only [circleIntegral, deriv_circleMap, zpow_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_mul_const] at h1
    simpa [I_ne_zero] using h1
  have hcirc : (∮ z in C(0, a), W z ^ 2) = 2 * (U * Γ) :=
    circleIntegral_sq_eq ha (cylinder_differentiableOn ha) (cylinder_tail U a Γ)
  have hcirc' : ∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 a) θ • W (circleMap 0 a θ) ^ 2 =
      2 * (U * Γ) := hcirc
  rw [pressureForceOnCircle, intervalIntegral.integral_congr (fun θ _ => hpt θ),
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hz0, intervalIntegral.intervalIntegral_conj,
    intervalIntegral.integral_const_mul, hcirc']
  simp only [map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
  ring

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-12.12–FL-12.13 · Blasius' theorem on a general body contour

The body surface is a closed curve `γ : [a, b] → ℂ`, `γ a = γ b`, traversed counterclockwise, with
derivative `γ'` off a countable set (piecewise `C¹` bodies with corners are allowed). The outward
normal times arc length is `n ds = −i γ'(t) dt`, so the pressure force `−∮ p n ds` is the complex
number `F_x + i F_y = ∫_a^b i p(γ t) γ'(t) dt` (`pressureForceOnContour`). Bernoulli's law
`p = p∞ + (ρ/2)(U² − |W|²)` holds on the surface and the surface is a streamline,
`Im (W(γ t) γ'(t)) = 0` (no flow through the body). Then `|W|² γ' = conj (W² γ')` pointwise and
`∫ γ' = γ b − γ a = 0`, so `F_x − i F_y = (i ρ / 2) ∮_γ W² dz` (`blasius_contour`): Blasius'
theorem. No holomorphy of `W` is used. The deformation of `∮_γ` to a circle `|z| = R` enclosing the
body (Cauchy's theorem on the region between) is not covered here; for a body whose surface is
itself a circle `|z| = R` the Blasius integral is `blasiusForce ρ W R` and FL-12.2 applies.
-/

/-- The pressure force `F_x + i F_y = −∮ p n ds = ∫_a^b i p(γ t) γ'(t) dt` on a body whose surface
is the counterclockwise closed curve `γ` on `[a, b]` with derivative `γ'` (`n ds = −i γ' dt`). -/
noncomputable def pressureForceOnContour (p : ℂ → ℝ) (γ γ' : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, I * (p (γ t) : ℂ) * γ' t

/-- The Blasius integral `(i ρ / 2) ∮_γ W(z)² dz = (i ρ / 2) ∫_a^b W(γ t)² γ'(t) dt` along the body
contour `γ`. -/
noncomputable def blasiusContourForce (ρ : ℝ) (W : ℂ → ℂ) (γ γ' : ℝ → ℂ) (a b : ℝ) : ℂ :=
  I * ρ / 2 * ∫ t in a..b, W (γ t) ^ 2 * γ' t

/-- FL-12.13 · On a streamline, `Im (w d) = 0`, the identity `|w|² d = conj (w² d)`. -/
lemma normSq_mul_eq_conj_of_im_eq_zero {w d : ℂ} (hIm : (w * d).im = 0) :
    ((‖w‖ : ℂ) ^ 2) * d = conj (w ^ 2 * d) := by
  have hreal : conj (w * d) = w * d := Complex.conj_eq_iff_im.mpr hIm
  have hsq : conj (w ^ 2 * d) = conj w * conj (w * d) := by
    simp only [map_mul, map_pow]; ring
  rw [hsq, hreal, ← Complex.mul_conj']
  ring

/-- **FL-12.12 · Blasius' theorem on a general contour.** For a closed counterclockwise body contour
`γ` on `[a, b]` (continuous, with derivative `γ'` off a countable set `s`, `γ'` integrable), a
velocity `W` with `W(γ t)² γ'(t)` integrable, no flow through the surface and Bernoulli's law on it,
the pressure force `F_x + i F_y` is the conjugate of the Blasius integral: `F_x − i F_y =
(i ρ / 2) ∮_γ W² dz`. -/
theorem blasius_contour {ρ U pInf a b : ℝ} {W : ℂ → ℂ} {p : ℂ → ℝ} {γ γ' : ℝ → ℂ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hClosed : γ a = γ b) (hγc : ContinuousOn γ (Set.Icc a b))
    (hγd : ∀ t ∈ Set.Ioo a b \ s, HasDerivAt γ (γ' t) t)
    (hγi : IntervalIntegrable γ' volume a b)
    (hWi : IntervalIntegrable (fun t => W (γ t) ^ 2 * γ' t) volume a b)
    (hStream : ∀ t ∈ Set.Ioo a b \ s, (W (γ t) * γ' t).im = 0)
    (hBern : ∀ t ∈ Set.Icc a b, p (γ t) = pInf + ρ / 2 * (U ^ 2 - ‖W (γ t)‖ ^ 2)) :
    pressureForceOnContour p γ γ' a b = conj (blasiusContourForce ρ W γ γ' a b) := by
  have hpt : ∀ t ∈ Set.Ioo a b \ s, I * (p (γ t) : ℂ) * γ' t =
      I * ((pInf + ρ / 2 * U ^ 2 : ℝ) : ℂ) * γ' t -
        (I * ρ / 2) * conj (W (γ t) ^ 2 * γ' t) := by
    intro t ht
    rw [← normSq_mul_eq_conj_of_im_eq_zero (hStream t ht),
      hBern t (Set.Ioo_subset_Icc_self ht.1)]
    push_cast
    ring
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → I * (p (γ t) : ℂ) * γ' t =
      I * ((pInf + ρ / 2 * U ^ 2 : ℝ) : ℂ) * γ' t -
        (I * ρ / 2) * conj (W (γ t) ^ 2 * γ' t) := by
    filter_upwards [(hs.insert b).ae_notMem volume] with t ht hmem
    rw [Set.uIoc_of_le hab] at hmem
    refine hpt t ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩, ?_⟩
    · exact fun h => ht (by rw [h]; exact Set.mem_insert b s)
    · exact fun h => ht (Set.mem_insert_of_mem _ h)
  have hFTC : ∫ t in a..b, γ' t = γ b - γ a :=
    integral_eq_of_hasDerivAt_off_countable_of_le γ γ' hab hs hγc hγd hγi
  have hi1 : IntervalIntegrable (fun t => I * ((pInf + ρ / 2 * U ^ 2 : ℝ) : ℂ) * γ' t)
      volume a b := hγi.const_mul _
  have hi2 : IntervalIntegrable (fun t => (I * ρ / 2) * conj (W (γ t) ^ 2 * γ' t))
      volume a b := by
    have : IntervalIntegrable (fun t => conj (W (γ t) ^ 2 * γ' t)) volume a b := by
      refine ⟨?_, ?_⟩
      · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hWi.1
      · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hWi.2
    exact this.const_mul _
  rw [pressureForceOnContour, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hFTC, hClosed, sub_self, mul_zero, zero_sub,
    intervalIntegral.intervalIntegral_conj, blasiusContourForce]
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

end Coelestis.ContinuumMechanics
