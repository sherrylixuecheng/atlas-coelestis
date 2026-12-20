import CoelestisStatements.CriticalPhenomena.XYChargeTransport
import CoelestisStatements.CriticalPhenomena.PlanarXYFreeLimit

/-!
# CP-22 · Exponential decay of free planar XY correlations at high temperature

Use the larger coordinate displacement as the integer test height.
A site meets at most two horizontal and two vertical bonds. The charge
recursion therefore gives (4β)^r uniformly in the free box and in its
limit. This is a sufficient high-temperature regime, not a formula for
the transition or a proof of the low-temperature power law.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena.XYFourier

def axis (b : Bool) : ℤ × ℤ := if b then (1,0) else (0,1)

def edges (n : ℕ) : Finset ((ℤ × ℤ) × Bool) :=
  ((planarXYBox n).product Finset.univ).filter fun e => e.1 + axis e.2 ∈ planarXYBox n

def charge (n : ℕ) (x y : ℤ × ℤ) (i : ↥(planarXYBox n)) : ℤ :=
  (if x = i.val then 1 else 0) - (if y = i.val then 1 else 0)

def bondCharge (n : ℕ) (e : (ℤ × ℤ) × Bool) := charge n e.1 (e.1 + axis e.2)

private theorem charge_sum {R : Type*} [Ring R] (n : ℕ) (x y : ℤ × ℤ)
    (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n)
    (f : ↥(planarXYBox n) → R) :
    (∑ i, (charge n x y i : R) * f i) = f ⟨x,hx⟩ - f ⟨y,hy⟩ := by
  have select (z : ℤ × ℤ) (hz : z ∈ planarXYBox n) :
      (∑ i : ↥(planarXYBox n), (if z = i.val then (1 : R) else 0) * f i) = f ⟨z,hz⟩ := by
    rw [Finset.sum_eq_single (⟨z,hz⟩ : ↥(planarXYBox n))]
    · simp
    · intro i _ hi
      have distinct : z ≠ i.val := fun he => hi (Subtype.ext he.symm)
      simp [distinct]
    · simp
  simp only [charge, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sub_mul, Finset.sum_sub_distrib, select x hx, select y hy]

theorem charge_phase {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) (θ : ↥(planarXYBox n) → ℝ) :
    Real.cos (phase (charge n x y) θ) = planarXYDot n θ x y := by
  have h := charge_sum n x y hx hy θ
  unfold planarXYDot planarXYAngle phase
  rw [h, dite_eq_left hx, dite_eq_left hy]

theorem charge_pairing {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) (t : ℤ × ℤ → ℤ) :
    pairing (fun i : ↥(planarXYBox n) => t i.val) (charge n x y) = t x - t y := by
  simpa only [pairing, Int.cast_id] using charge_sum n x y hx hy (fun i => t i.val)

theorem box_weight (n : ℕ) (β : ℝ) :
    weight (edges n) (bondCharge n) β = planarXYWeight n β := by
  ext θ
  let localBond (x : ℤ × ℤ) (b : Bool) :=
    if x + axis b ∈ planarXYBox n then planarXYDot n θ x (x + axis b) else 0
  have bondAgreement (x : ℤ × ℤ) (hx : x ∈ planarXYBox n) (b : Bool) :
      (if x + axis b ∈ planarXYBox n then Real.cos (phase (bondCharge n (x,b)) θ) else 0)
        = localBond x b := by
    by_cases hy : x + axis b ∈ planarXYBox n
    · simpa [localBond, hy, bondCharge] using charge_phase hx hy θ
    · simp [localBond, hy]
  have sumAgreement :
      (∑ e ∈ edges n, Real.cos (phase (bondCharge n e) θ)) =
        ∑ x ∈ planarXYBox n, (localBond x true + localBond x false) := by
    rw [edges, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Fintype.sum_bool, bondAgreement x hx]
  exact congrArg (fun t => Real.exp (β * t)) sumAgreement

theorem box_degree (n : ℕ) (i : ↥(planarXYBox n)) :
    (∑ e ∈ edges n, |(bondCharge n e i : ℝ)|) ≤ 4 := by
  let starts (e : (ℤ × ℤ) × Bool) : ℝ := if e.1 = i.val then 1 else 0
  let ends (e : (ℤ × ℤ) × Bool) : ℝ := if e.1 = i.val - axis e.2 then 1 else 0
  have incidence (e : (ℤ × ℤ) × Bool) :
      |(bondCharge n e i : ℝ)| ≤ starts e + ends e := by
    simp only [bondCharge, charge, starts, ends, ← eq_sub_iff_add_eq, Int.cast_sub, Int.cast_ite,
      Int.cast_one, Int.cast_zero]
    exact (abs_sub _ _).trans_eq (by split_ifs <;> norm_num)
  have allBonds :
      (∑ e ∈ (planarXYBox n).product Finset.univ, (starts e + ends e)) ≤ 4 := by
    rw [Finset.product_eq_sprod, Finset.sum_product_right]
    have alongAxis (b : Bool) :
        (∑ x ∈ planarXYBox n, (starts (x,b) + ends (x,b))) ≤ 2 := by
      simp only [starts, ends, Finset.sum_add_distrib, Finset.sum_ite_eq']
      split_ifs <;> norm_num
    exact (Finset.sum_le_sum (fun b _ => alongAxis b)).trans_eq (by norm_num)
  calc
    _ ≤ ∑ e ∈ edges n, (starts e + ends e) := Finset.sum_le_sum fun e _ => incidence e
    _ ≤ ∑ e ∈ (planarXYBox n).product Finset.univ, (starts e + ends e) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => by
        unfold starts ends
        positivity
    _ ≤ _ := allBonds

theorem box_direction {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) (β : ℝ) (hb : 0 ≤ β) (t : ℤ × ℤ → ℤ)
    (ht : ∀ z b, |t z - t (z + axis b)| ≤ 1) :
    |planarXYCorrelation n β x y| ≤ (4 * β) ^ (t x - t y).natAbs := by
  have heightStep (e : (ℤ × ℤ) × Bool) (he : e ∈ edges n) :
      |pairing (fun i : ↥(planarXYBox n) => t i.val) (bondCharge n e)| ≤ 1 := by
    have ends := Finset.mem_filter.mp he
    exact (congrArg abs (charge_pairing (Finset.mem_product.mp ends.1).1 ends.2 t)).le.trans
      (ht e.1 e.2)
  have pairHeight := charge_pairing hx hy t
  have powerBound := moment_decay (edges n) (bondCharge n) β 4 hb (by norm_num) (box_degree n)
    _ heightStep (t x - t y).natAbs (charge n x y)
    (by rw [pairHeight, Int.abs_eq_natAbs])
  have numerator :
      moment (edges n) (bondCharge n) β (charge n x y) =
        ∫ θ, planarXYDot n θ x y * planarXYWeight n β θ ∂turns ↥(planarXYBox n) := by
    simp only [moment, box_weight, charge_phase hx hy]
  rw [numerator, box_weight, mul_comm β 4] at powerBound
  exact (abs_div _ _).le.trans
    (by rwa [abs_of_pos (planarXYPartition_pos n β), div_le_iff₀ (planarXYPartition_pos n β)])

theorem box_decay {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) {β : ℝ} (hb : 0 ≤ β) :
    |planarXYCorrelation n β x y| ≤ (4 * β) ^ planarXYRadius x y := by
  have horizontal := box_direction hx hy β hb Prod.fst (fun z b => by cases b <;> simp [axis])
  have vertical := box_direction hx hy β hb Prod.snd (fun z b => by cases b <;> simp [axis])
  change _ ≤ (4 * β) ^ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs
  obtain first | second := max_cases (x.1 - y.1).natAbs (x.2 - y.2).natAbs
  · exact first.1.symm ▸ horizontal
  · exact second.1.symm ▸ vertical

theorem free_high_temperature_decay {β : ℝ} (hb : 0 ≤ β) (x y : ℤ × ℤ) :
    |FreeXY.freeCorrelation β x y| ≤ (4 * β) ^ planarXYRadius x y := by
  refine isClosed_Iic.mem_of_tendsto (FreeXY.freeCorrelation_tendsto hb x y).abs ?_
  filter_upwards [eventually_ge_atTop (max (planarXYRadius x 0) (planarXYRadius y 0))] with n hn
  have inBox (z : ℤ × ℤ) (hz : planarXYRadius z 0 ≤ n) : z ∈ planarXYBox n := by
    simp only [planarXYRadius, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at hz
    simp [planarXYBox]
    omega
  exact box_decay (inBox x ((le_max_left _ _).trans hn))
    (inBox y ((le_max_right _ _).trans hn)) hb

end Coelestis.CriticalPhenomena.XYFourier
