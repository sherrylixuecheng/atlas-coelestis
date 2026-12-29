import Coelestis.CriticalPhenomena.MerminWagnerStaggeredPressureLimitParent
import Mathlib.Analysis.Convex.Deriv

/-!
# CP-11 · Fixed-field magnetization at differentiable thermodynamic pressures

The lower and upper finite-volume Gibbs secants squeeze the signed response
at a differentiability point of the limiting pressure. The limiting pressure
is convex, so its exceptional fields form a countable set. Apply this to the
actual uniform and checkerboard Gibbs Hamiltonians on rings and square tori.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- Gibbs magnetization of the actual finite-range Hamiltonian, using its
canonical Hermiticity witness. -/
noncomputable def mwGibbsFieldMagnetization {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) : ℝ :=
  mwFiniteRangeMagnetization q shift J σ β b (mw_finite_range_hermitian q shift J σ b)

/-- The joint pressure and magnetization conclusions for a periodic family. -/
def mwThermodynamicFieldResponse (p m : ℕ → ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ b, Tendsto (fun n => p n b) atTop (𝓝 (F b))) ∧
    ConvexOn ℝ univ F ∧ {b | ¬ DifferentiableAt ℝ F b}.Countable ∧
    (∀ b, DifferentiableAt ℝ F b →
      Tendsto (fun n => m n b) atTop (𝓝 (deriv F b / β))) ∧
    HasDerivAt F 0 0 ∧ Tendsto (fun n => m n 0) atTop (𝓝 0) ∧
    Tendsto (fun b => deriv F b / β) (𝓝[{b | DifferentiableAt ℝ F b}] 0) (𝓝 0)

/-- Two-sided secant bounds identify the limit of an approximating slope
at each differentiability point of the pointwise pressure limit. -/
theorem mw_secants_force_response_limit {p : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {m : ℕ → ℝ}
    {b d : ℝ} (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (F x)))
    (hLeft : ∀ n x, x < b → slope (p n) x b ≤ m n)
    (hRight : ∀ n y, b < y → m n ≤ slope (p n) b y)
    (hd : HasDerivAt F d b) : Tendsto m atTop (𝓝 d) := by
  have hSlope (x y : ℝ) : Tendsto (fun n => slope (p n) x y) atTop (𝓝 (slope F x y)) := by
    simpa only [slope_def_field] using ((hp y).sub (hp x)).div_const (y - x)
  obtain ⟨hL, hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    have he : ∀ᶠ x in 𝓝[<] b, x < b ∧ c < slope F b x :=
      (show ∀ᶠ x in 𝓝[<] b, x < b from self_mem_nhdsWithin).and
        (hL.eventually (eventually_gt_nhds hc))
    obtain ⟨x, hxb, hcx⟩ := he.exists
    rw [slope_comm] at hcx
    filter_upwards [(hSlope x b).eventually (eventually_gt_nhds hcx)] with n hn
    exact hn.trans_le (hLeft n x hxb)
  · intro c hc
    have he : ∀ᶠ y in 𝓝[>] b, b < y ∧ slope F b y < c :=
      (show ∀ᶠ y in 𝓝[>] b, b < y from self_mem_nhdsWithin).and
        (hR.eventually (eventually_lt_nhds hc))
    obtain ⟨y, hby, hyc⟩ := he.exists
    filter_upwards [(hSlope b y).eventually (eventually_lt_nhds hyc)] with n hn
    exact (hRight n y hby).trans_lt hn

/-- A finite real convex pressure has at most countably many fields
where its two one-sided derivatives do not agree. -/
theorem mw_convex_pressure_countable_exceptions {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) :
    {b | ¬ DifferentiableAt ℝ F b}.Countable := by
  let L (x : ℝ) := derivWithin F (Iio x) x
  let R (x : ℝ) := derivWithin F (Ioi x) x
  let s := {b | ¬ DifferentiableAt ℝ F b}
  have hInter (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp
  have hGap (x : ℝ) (hx : x ∈ s) : L x < R x := by
    have hle := hF.leftDeriv_le_rightDeriv_of_mem_interior (hInter x)
    refine lt_of_le_of_ne hle ?_
    intro he
    change ¬ DifferentiableAt ℝ F x at hx
    apply hx
    have hl := hF.hasDerivWithinAt_leftDeriv_of_mem_interior (hInter x)
    have hr := hF.hasDerivWithinAt_rightDeriv_of_mem_interior (hInter x)
    change HasDerivWithinAt F (R x) (Ioi x) x at hr
    rw [← he] at hr
    exact (hasDerivAt_iff_tendsto_slope_left_right.2
      ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hl,
        (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hr⟩).differentiableAt
  have hOrder {x y : ℝ} (hxy : x < y) : R x ≤ L y :=
    (hF.rightDeriv_le_slope_of_mem_interior (hInter x) trivial hxy).trans
      (hF.slope_le_leftDeriv_of_mem_interior trivial (hInter y) hxy)
  have hDisj : s.PairwiseDisjoint (fun x => Ioo (L x) (R x)) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.2 ?_
    intro z hzx hzy
    rcases lt_or_gt_of_ne hxy with hxy | hyx
    · exact (not_lt_of_ge ((hOrder hxy).trans hzy.1.le)) hzx.2
    · exact (not_lt_of_ge ((hOrder hyx).trans hzx.1.le)) hzy.2
  exact hDisj.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun x hx => nonempty_Ioo.2 (hGap x hx))

private theorem mw_convex_deriv_within_continuous {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F)
    {b d : ℝ} (hd : HasDerivAt F d b) :
    Tendsto (deriv F) (𝓝[{x | DifferentiableAt ℝ F x}] b) (𝓝 d) := by
  have hFcont : Continuous F := by
    simpa only [interior_univ, continuousOn_univ] using hF.continuousOn_interior
  have hSlope (x : ℝ) (hxb : b ≠ x) : Tendsto (slope F x) (𝓝 b) (𝓝 (slope F x b)) := by
    rw [slope_fun_def_field]
    exact ((hFcont.continuousAt.tendsto).sub tendsto_const_nhds).div
      (tendsto_id.sub tendsto_const_nhds) (sub_ne_zero.mpr hxb)
  have hRestrict : 𝓝[{x | DifferentiableAt ℝ F x}] b ≤ 𝓝 b := nhdsWithin_le_nhds
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    have he : ∀ᶠ x in 𝓝[<] b, x < b ∧ c < slope F b x :=
      (show ∀ᶠ x in 𝓝[<] b, x < b from self_mem_nhdsWithin).and
        (hl.eventually (eventually_gt_nhds hc))
    obtain ⟨x, hxb, hcx⟩ := he.exists
    rw [slope_comm] at hcx
    have h₁ := ((hSlope x hxb.ne').eventually (eventually_gt_nhds hcx)).filter_mono hRestrict
    have h₂ := (eventually_gt_nhds hxb).filter_mono hRestrict
    filter_upwards [h₁, h₂, self_mem_nhdsWithin] with z hza hxz hdz
    exact hza.trans_le (hF.slope_le_deriv trivial trivial hxz hdz)
  · intro c hc
    have he : ∀ᶠ y in 𝓝[>] b, b < y ∧ slope F b y < c :=
      (show ∀ᶠ y in 𝓝[>] b, b < y from self_mem_nhdsWithin).and
        (hr.eventually (eventually_lt_nhds hc))
    obtain ⟨y, hby, hyc⟩ := he.exists
    rw [slope_comm] at hyc
    have h₁ := ((hSlope y hby.ne).eventually (eventually_lt_nhds hyc)).filter_mono hRestrict
    have h₂ := (eventually_lt_nhds hby).filter_mono hRestrict
    filter_upwards [h₁, h₂, self_mem_nhdsWithin] with z hza hzy hdz
    rw [slope_comm] at hza
    exact (hF.deriv_le_slope trivial trivial hzy hdz).trans_lt hza


/-- Pointwise pressure convergence to a pressure differentiable at zero
implies the fixed-field Gibbs response wherever the pressure is differentiable. -/
theorem mw_finite_range_thermodynamic_field_response
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (shift : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ)
    (hP : ∀ b, Tendsto (fun n => mwFiniteRangePressure q (shift n) J (σ n) β b)
      atTop (𝓝 (F b))) (hZero : HasDerivAt F 0 0) :
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (σ n) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (σ n) β) β := by
  let p (n : ℕ) := mwFiniteRangePressure q (shift n) J (σ n) β
  let m (n : ℕ) := mwGibbsFieldMagnetization q (shift n) J (σ n) β
  have hF : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    change F (a * x + b * y) ≤ a * F x + b * F y
    have hC := ((hP x).const_mul a).add ((hP y).const_mul b)
    exact le_of_tendsto_of_tendsto (hP (a * x + b * y)) hC (Eventually.of_forall fun n =>
      (mw_finite_range_pressure_convex q (shift n) J (σ n) β).2 hx hy ha hb hab)
  have hLimit (b d : ℝ) (hd : HasDerivAt F d b) :
      Tendsto (fun n => m n b) atTop (𝓝 (d / β)) := by
    have hScaled : Tendsto (fun n => β * m n b) atTop (𝓝 d) := by
      apply mw_secants_force_response_limit hP _ _ hd
      · intro n x hxb
        have hS := (mw_finite_range_pressure_secants q (shift n) J (σ n) β x b).2
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxb)]
        change p n b - p n x ≤ β * m n b * (b - x)
        simpa only [p, m, mwGibbsFieldMagnetization, mul_right_comm] using hS
      · intro n y hby
        have hS := (mw_finite_range_pressure_secants q (shift n) J (σ n) β b y).1
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hby)]
        change β * m n b * (y - b) ≤ p n y - p n b
        simpa only [p, m, mwGibbsFieldMagnetization, mul_right_comm] using hS
    have hEq (n : ℕ) : (β * m n b) / β = m n b := by
      rw [mul_comm, mul_div_cancel_right₀ _ hβ.ne']
    simpa only [hEq] using hScaled.div_const β
  have hAtZero : Tendsto (fun n => m n 0) atTop (𝓝 0) := by
    simpa only [zero_div] using hLimit 0 0 hZero
  have hNearZero : Tendsto (fun b => deriv F b / β) (𝓝[{b | DifferentiableAt ℝ F b}] 0) (𝓝 0) := by
    simpa only [zero_div] using (mw_convex_deriv_within_continuous hF hZero).div_const β
  exact ⟨F, hP, hF, mw_convex_pressure_countable_exceptions hF,
    fun b hb => hLimit b _ hb.hasDerivAt, hZero, hAtZero, hNearZero⟩

/-- The fixed uniform field response of finite-range periodic quantum rings. -/
theorem mw_uniform_ring_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (n + 1)) (a : D) := x + (r a : ZMod (n + 1))
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (fun _ => 1) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (fun _ => 1) β) β := by
  obtain ⟨F, hP, hZero⟩ := mw_periodic_ring_pressure_zero_field q J r β hβ
  exact mw_finite_range_thermodynamic_field_response (V := fun n => ZMod (n + 1))
    q (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) β hβ F hP hZero

/-- The fixed uniform field response of finite-range periodic quantum square tori. -/
theorem mw_uniform_square_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (n + 1) × ZMod (n + 1)) (a : D) := mwFiniteRangeSquareShift (r a) x
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (fun _ => 1) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (fun _ => 1) β) β := by
  obtain ⟨F, hP, hZero⟩ := mw_periodic_square_pressure_zero_field q J r β hβ
  exact mw_finite_range_thermodynamic_field_response (V := fun n => ZMod (n + 1) × ZMod (n + 1))
    q (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) β hβ F hP hZero

/-- The fixed checkerboard field response of finite-range even periodic quantum rings. -/
theorem mw_staggered_ring_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (2 * (n + 1))) (a : D) := x + (r a : ZMod (2 * (n + 1)))
    let σ (n : ℕ) := @mwEvenRingSign (2 * (n + 1)) ⟨n + 1, rfl⟩
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (σ n) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (σ n) β) β := by
  obtain ⟨F, hP, hZero⟩ := mw_even_ring_staggered_pressure_zero_field q J r β hβ
  exact mw_finite_range_thermodynamic_field_response (V := fun n => ZMod (2 * (n + 1)))
    q (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
    (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) β hβ F hP hZero

/-- The fixed checkerboard field response of finite-range even periodic quantum square tori. -/
theorem mw_staggered_square_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) (a : D) :=
      mwFiniteRangeSquareShift (r a) x
    let σ (n : ℕ) := @mwEvenSquareSign (2 * (n + 1)) ⟨n + 1, rfl⟩
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (σ n) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (σ n) β) β := by
  obtain ⟨F, hP, hZero⟩ := mw_even_square_staggered_pressure_zero_field q J r β hβ
  exact mw_finite_range_thermodynamic_field_response
    (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1)))
    q (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
    (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) β hβ F hP hZero

end Coelestis.CriticalPhenomena
