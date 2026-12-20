import CoelestisStatements.CriticalPhenomena.PlanarXYBondComparison
import CoelestisStatements.CriticalPhenomena.PlanarXYLimit
import CoelestisStatements.CriticalPhenomena.PlanarXYZeroCoupling

/-!
# CP-22 · Free square-box XY limit

Push the uniform one-turn reference law to Haar measure. Projecting a
larger torus onto an inner square preserves that probability, so its
uncoupled exterior cancels exactly. The two free-box energies on the
common torus differ only by nonnegative bond increments. Comparison
therefore gives eventual monotonicity and full convergence for each pair.
No assertion about the critical inverse temperature is used or proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace Coelestis.CriticalPhenomena
namespace FreeXY

private abbrev Site := ℤ × ℤ
private abbrev Tor (n : ℕ) := ↥(planarXYBox n) → UnitAddCircle
private abbrev law (n : ℕ) : Measure (Tor n) := Measure.pi (fun _ => volume)

local instance oneTurn : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private def turn (n : ℕ) (x : Site) (t : Tor n) : UnitAddCircle :=
  if h : x ∈ planarXYBox n then t ⟨x,h⟩ else 0

private def phase (n : ℕ) (x y : Site) : Tor n →+ UnitAddCircle where
  toFun t := turn n x t - turn n y t
  map_zero' := by simp [turn]
  map_add' := by
    intro u v
    unfold turn
    split_ifs <;> simp [Pi.add_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

private def C (x : UnitAddCircle) := (AddCircle.toCircle x : ℂ).re
private def S (x : UnitAddCircle) := (AddCircle.toCircle x : ℂ).im

private theorem plus (u v : UnitAddCircle) : C (u+v) = C u * C v - S u * S v := by
  simp only [C, S, AddCircle.toCircle_add, Circle.coe_mul, Complex.mul_re]

private theorem minus (u v : UnitAddCircle) : C (u-v) = C u * C v + S u * S v := by
  simp only [C, S, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
    Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, neg_neg]

private def dot (n : ℕ) (x y : Site) (t : Tor n) := C (phase n x y t)

private theorem cont_phase (n : ℕ) (x y : Site) : Continuous (phase n x y) := by
  have h (z : Site) : Continuous (turn n z) := by
    change Continuous (fun t : Tor n => turn n z t)
    by_cases hz : z ∈ planarXYBox n
    · simpa only [turn, dif_pos hz] using
        (continuous_apply (A := fun _ : ↥(planarXYBox n) => UnitAddCircle) (⟨z,hz⟩ : ↥(planarXYBox n)))
    · simp only [turn, dif_neg hz]
      exact continuous_const
  change Continuous (fun t => turn n x t - turn n y t)
  exact (h x).fun_sub (h y)

private theorem contC : Continuous C :=
  Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private theorem contS : Continuous S :=
  Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private def step (b : Bool) : Site := if b then (1,0) else (0,1)

private def bond (N n : ℕ) (x : Site) (b : Bool) (t : Tor N) : ℝ :=
  if x + step b ∈ planarXYBox n then dot N x (x + step b) t else 0

private def W (N n : ℕ) (β : ℝ) (t : Tor N) : ℝ :=
  Real.exp (β * ∑ x ∈ planarXYBox n, (bond N n x true t + bond N n x false t))

private theorem contW (N n : ℕ) (β : ℝ) : Continuous (W N n β) := by
  have h (x : Site) (b : Bool) : Continuous (bond N n x b) := by
    unfold bond
    split_ifs
    · exact contC.comp (cont_phase _ _ _)
    · exact continuous_const
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun x _ => (h x true).add (h x false)))

private def liftTurns (n : ℕ) (u : ↥(planarXYBox n) → ℝ) : Tor n :=
  fun i => ↑(u i)

private theorem push (n : ℕ) : MeasurePreserving (liftTurns n) (planarXYReference n) (law n) := by
  have h : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Set.Icc 0 1)) volume := by
    simpa only [zero_add, restrict_Ioc_eq_restrict_Icc] using
      UnitAddCircle.measurePreserving_mk 0
  exact measurePreserving_pi
    (fun _ : ↥(planarXYBox n) => volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun _ => (volume : Measure UnitAddCircle))
    (f := fun _ (x : ℝ) => (x : UnitAddCircle)) (fun _ => h)

private theorem turn_lift (n : ℕ) (x : Site) (u : ↥(planarXYBox n) → ℝ) :
    turn n x (liftTurns n u) = ↑(planarXYAngle n u x) := by
  by_cases h : x ∈ planarXYBox n <;> simp [turn, liftTurns, planarXYAngle, h]

private theorem dot_lift (n : ℕ) (x y : Site) (u : ↥(planarXYBox n) → ℝ) :
    dot n x y (liftTurns n u) = planarXYDot n u x y := by
  change C (turn n x (liftTurns n u) - turn n y (liftTurns n u)) = _
  rw [turn_lift, turn_lift, ← AddCircle.coe_sub]
  simp only [C, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, planarXYDot]

private theorem weight_lift (n : ℕ) (β : ℝ) (u : ↥(planarXYBox n) → ℝ) :
    W n n β (liftTurns n u) = planarXYWeight n β u := by
  simp only [W, bond, step, if_true, Bool.false_eq_true, if_false, dot_lift, planarXYWeight]

private theorem integrate_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    {p : X → Y} (h : MeasurePreserving p μ ν) (f : Y → ℝ) (hf : Continuous f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]

private def restrictTor {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N) : Tor N →+ Tor n where
  toFun t i := t ⟨i.val,h i.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem preserve {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N) :
    MeasurePreserving (restrictTor h) (law N) (law n) := by
  have hc : Continuous (restrictTor h) := continuous_pi fun i => continuous_apply (⟨i.val, h i.property⟩ : ↥(planarXYBox N))
  have hs : Function.Surjective (restrictTor h) := by
    intro t
    refine ⟨fun i => turn n i.val t, ?_⟩
    funext i
    change turn n i.val t = t i
    simp [turn, i.property]
  exact AddMonoidHom.measurePreserving hc hs (by simp)

private theorem project_dot {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N)
    {x y : Site} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) (t : Tor N) :
    dot n x y (restrictTor h t) = dot N x y t := by
  have he (z : Site) (hz : z ∈ planarXYBox n) :
      turn n z (restrictTor h t) = turn N z t := by
    simp only [turn, dif_pos hz, dif_pos (h hz)] <;> rfl
  change C (turn n x _ - turn n y _) = C (turn N x t - turn N y t)
  rw [he x hx, he y hy]

private theorem project_weight {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N)
    (β : ℝ) (t : Tor N) : W n n β (restrictTor h t) = W N n β t := by
  unfold W
  apply congrArg Real.exp
  apply congrArg (fun a : ℝ => β * a)
  refine Finset.sum_congr rfl fun x hx => ?_
  have hb (b : Bool) : bond n n x b (restrictTor h t) = bond N n x b t := by
    unfold bond
    split_ifs with hy
    · exact project_dot h hx hy t
    · rfl
  rw [hb true,hb false]

private theorem common_box {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N)
    (β : ℝ) {x y : Site} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y =
      (∫ t, dot N x y t * W N n β t ∂law N) / (∫ t, W N n β t ∂law N) := by
  have aux (f : Tor n → ℝ) (hf : Continuous f) :
      (∫ u, f (liftTurns n u) ∂planarXYReference n) =
        ∫ t, f (restrictTor h t) ∂law N :=
    (integrate_map (push n) f hf).trans (integrate_map (preserve h) f hf).symm
  have hnum := aux (fun t => dot n x y t * W n n β t)
    ((contC.comp (cont_phase n x y)).mul (contW n n β))
  have hden := aux (W n n β) (contW n n β)
  simp only [dot_lift, weight_lift, project_dot h hx hy, project_weight h] at hnum hden
  unfold planarXYCorrelation
  rw [hnum,hden]

private abbrev Edge (N : ℕ) := ↥(planarXYBox N) × Bool
private def coef (N n : ℕ) (β : ℝ) (i : Edge N) : ℝ :=
  if i.1.val ∈ planarXYBox n ∧ i.1.val + step i.2 ∈ planarXYBox n then β else 0

private def arg (N : ℕ) (i : Edge N) := phase N i.1.val (i.1.val + step i.2)

private theorem energy {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N) (β : ℝ) (t : Tor N) :
    Real.exp (∑ i, coef N n β i * C (arg N i t)) = W N n β t := by
  let f := fun x : Site => if x ∈ planarXYBox n then
    β * (bond N n x true t + bond N n x false t) else 0
  have he (x : ↥(planarXYBox N)) :
      (∑ b : Bool, coef N n β (x,b) * C (arg N (x,b) t)) = f x.val := by
    rw [Fintype.sum_bool]
    by_cases hx : x.val ∈ planarXYBox n
    · by_cases hr : x.val + step true ∈ planarXYBox n <;>
        by_cases hu : x.val + step false ∈ planarXYBox n <;>
        simp [coef, f, arg, bond, dot, hx, hr, hu, mul_add]
    · simp [coef, f, hx]
  unfold W
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  rw [Finset.sum_coe_sort (planarXYBox N) f, ← Finset.sum_subset h
    (fun z _ hz => by simp [f,hz]), Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun z hz => if_pos hz)

private theorem halfTor (N : ℕ) (t : Tor N) : ∃ u, u + u = t := by
  have hh (a : UnitAddCircle) : ∃ b, b + b = a := by
    refine QuotientAddGroup.induction_on a fun r => ?_
    refine ⟨↑(r/2 : ℝ), ?_⟩
    rw [← AddCircle.coe_add, add_halves] <;> rfl
  choose u hu using fun i => hh (t i)
  exact ⟨u, funext hu⟩

/-- Increasing the free square preserves or increases every correlation of
two sites already inside the smaller box at nonnegative inverse temperature. -/
theorem planarXY_box_beta_mono {n N : ℕ} (hn : n ≤ N) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β ≤ γ)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y ≤ planarXYCorrelation N γ x y := by
  have h : planarXYBox n ⊆ planarXYBox N := by
    intro z hz
    simp only [planarXYBox, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    omega
  let D := arg N
  have hc (i : Edge N) : Continuous (D i) := cont_phase _ _ _
  have hk (i : Edge N) : coef N n β i ≤ coef N N γ i := by
    unfold coef
    split_ifs with hs ht hu
    · exact hγ
    · exact (ht ⟨h hs.1, h hs.2⟩).elim
    · exact hβ.trans hγ
    · exact le_rfl
  have hcmp := Ginibre.xy_bond_comparison (law N) (halfTor N)
    (fun i t => C (D i t)) (fun i t => S (D i t))
    (fun i => contC.comp (hc i)) (fun i => contS.comp (hc i))
    (fun i u v => by rw [map_add, plus]) (fun i u v => by rw [map_sub, minus])
    (dot N x y) (fun t => S (phase N x y t))
    (contC.comp (cont_phase N x y)) (contS.comp (cont_phase N x y))
    (by intro u v; unfold dot; rw [map_sub, map_add, minus, plus]; ring)
    (coef N n β) (coef N N γ) (by intro i; unfold coef; split <;> simp [hβ]) hk
  have hrefl : planarXYBox N ⊆ planarXYBox N := Finset.Subset.refl _
  rw [common_box h β hx hy, common_box hrefl γ (h hx) (h hy)]
  simpa only [D, energy h, energy hrefl] using hcmp

/-- Box growth at fixed coupling. -/
theorem planarXY_box_mono {n N : ℕ} (hn : n ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y ≤ planarXYCorrelation N β x y :=
  planarXY_box_beta_mono hn hβ le_rfl hx hy

/-- The entire free-box sequence converges at each nonnegative β. -/
theorem planarXY_free_limit {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 r) :=
  planarXY_limit_of_growth β x y fun n => planarXY_box_mono (Nat.le_succ n) hβ

/-- The canonical infinite-volume value for nonnegative inverse temperatures. -/
noncomputable def freeCorrelation (β : ℝ) (x y : ℤ × ℤ) : ℝ :=
  limUnder atTop (fun n => planarXYCorrelation n β x y)

theorem freeCorrelation_tendsto {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 (freeCorrelation β x y)) :=
  tendsto_nhds_limUnder (planarXY_free_limit hβ x y)

private theorem eventually_inside (x : Site) : ∀ᶠ n in atTop, x ∈ planarXYBox n := by
  filter_upwards [eventually_ge_atTop (planarXYRadius x 0)] with n hn
  simp [planarXYRadius] at hn
  simp [planarXYBox] <;> omega

/-- Passing the two monotonicity and positivity bounds to infinite volume. -/
theorem freeCorrelation_bounds {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β ≤ γ) (x y : ℤ × ℤ) :
    0 ≤ freeCorrelation β x y ∧ freeCorrelation β x y ≤ freeCorrelation γ x y ∧
      freeCorrelation γ x y ≤ 1 := by
  have ht := freeCorrelation_tendsto hβ x y
  have hu := freeCorrelation_tendsto (hβ.trans hγ) x y
  refine ⟨ge_of_tendsto ht ?_, le_of_tendsto_of_tendsto ht hu ?_, le_of_tendsto hu ?_⟩
  · filter_upwards [eventually_inside x, eventually_inside y] with n hx hy
    by_cases h : x = y
    · subst y
      simp [planarXYCorrelation_self]
    · rw [← planarXY_zero_off_diagonal n x y hx hy h]
      exact planarXY_box_beta_mono le_rfl le_rfl hβ hx hy
  · filter_upwards [eventually_inside x, eventually_inside y] with n hx hy
    exact planarXY_box_beta_mono le_rfl hβ hγ hx hy
  · exact Eventually.of_forall fun n => (abs_le.mp (planarXYCorrelation_bound n γ x y)).2

end FreeXY
end Coelestis.CriticalPhenomena
