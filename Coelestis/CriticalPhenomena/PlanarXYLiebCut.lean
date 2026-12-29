import Coelestis.CriticalPhenomena.PlanarXYDiamondContraction
import Coelestis.CriticalPhenomena.XYFreeBoxDecay

/-!
# CP-101 · The translated diamond cut from the finite Lieb–Rivasseau inequality

The CP-101 contraction (`planarXY_exponential_of_diamond_cut`) assumes a
translated cut inequality for the free infinite-volume planar XY
correlation, with the free box-`m` correlations as weights. This module
derives that inequality from the finite-graph Lieb–Rivasseau inequality on
the free square boxes (van Engelenburg–Lis, arXiv:2110.09465, Lemma 20;
Lieb 1980, Rivasseau 1980): for a finite subgraph `H` of `G` containing
`a` and not `b`,
`⟨σ_a σ̄_b⟩_G ≤ ∑_{c ∈ ∂H} ⟨σ_a σ̄_c⟩_H ⟨σ_c σ̄_b⟩_G`.
Here `G` is the free box of radius `N` and `H` is the subgraph induced on a
vertex set `S`; the boundary set `B` may be any subset of `S` containing
the vertices adjacent to the outside.

The initial reduction takes the finite inequality as a hypothesis
(`PlanarXYLiebRivasseau β`, constant coupling `β` on the box bonds). What
is proved here, without further assumptions:

* `planarXYRegion_mono` — Ginibre monotonicity of induced-subgraph
  correlations in the vertex set (second Ginibre inequality through the
  bond comparison `Ginibre.xy_bond_comparison`);
* `planarXYRegion_translate` — the correlation of a translated box
  embedded in a larger box equals the free box correlation;
* `planarXY_cut_of_liebRivasseau` — the translated diamond cut used by
  CP-101, for every pair at ℓ¹ distance above `2n`: apply the finite
  inequality with `S` the ℓ¹ ball of radius `2n` about `x` and `B` its
  sphere, enlarge the ball to the translated box of radius `m`, translate,
  and let the box radius tend to infinity;
* `planarXY_exponential_of_diamond_liebRivasseau` — the CP-101 decay with
  the cut hypothesis replaced by the finite Lieb–Rivasseau inequality.

Toward that inequality (part 1 of its proof), the integer-current
expansion is proved: `XYFourier.moment_current_expansion` writes every
Fourier moment of a finite rotator graph as a sum over integer currents on
the oriented bonds with prescribed divergence, weighted by
`∏ (β/2)^{a j} / (a j)!` (expand `exp (β cos θ)` as a product of two
exponential series and use character orthogonality on the torus).
`planarXYRegion_currents` and `planarXYRegionCorrelation_eq_currents`
specialize it to the induced-subgraph correlations above.

The coloured-loop switching argument then establishes the finite inequality for `β ≥ 0`
(van Engelenburg–Lis, Appendix A). Exponential decay still requires a subunit diamond sum.

Not covered: couplings other than the constant `β` on the box bonds, and
infinite-volume or other boundary conditions for the finite inequality.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace Coelestis.CriticalPhenomena

/-- Free-boundary weight of the subgraph of the nearest-neighbour lattice
induced on `T`, evaluated on the box-`N` angles. -/
noncomputable def planarXYRegionWeight (N : ℕ) (T : Finset (ℤ × ℤ)) (β : ℝ)
    (θ : ↥(planarXYBox N) → ℝ) : ℝ :=
  Real.exp (β * ∑ x ∈ T,
    ((if x + (1, 0) ∈ T then planarXYDot N θ x (x + (1, 0)) else 0) +
     (if x + (0, 1) ∈ T then planarXYDot N θ x (x + (0, 1)) else 0)))

/-- Two-point function of the subgraph induced on `T`. Spins of the box
outside `T` are free and cancel from the ratio. -/
noncomputable def planarXYRegionCorrelation (N : ℕ) (T : Finset (ℤ × ℤ)) (β : ℝ)
    (x y : ℤ × ℤ) : ℝ :=
  (∫ θ, planarXYDot N θ x y * planarXYRegionWeight N T β θ ∂planarXYReference N) /
    (∫ θ, planarXYRegionWeight N T β θ ∂planarXYReference N)

/-- Translation of the lattice by `x0`. -/
def planarXYShift (x0 : ℤ × ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
  ⟨fun z => x0 + z, fun _ _ h => add_left_cancel h⟩

/-- The finite-graph Lieb–Rivasseau inequality on the free box of radius `N`
at inverse temperature `β` (van Engelenburg–Lis, Lemma 20), for the
subgraph induced on `S`. `B ⊆ S` must contain every vertex of `S` with a
box neighbour outside `S`. -/
def PlanarXYLiebRivasseau (β : ℝ) : Prop :=
  ∀ (N : ℕ) (S B : Finset (ℤ × ℤ)) (x y : ℤ × ℤ),
    S ⊆ planarXYBox N → B ⊆ S → x ∈ S → y ∈ planarXYBox N → y ∉ S →
    (∀ w ∈ S, ∀ v ∈ planarXYBox N, v ∉ S →
      (v = w + (1, 0) ∨ v = w + (0, 1) ∨ w = v + (1, 0) ∨ w = v + (0, 1)) → w ∈ B) →
    planarXYCorrelation N β x y ≤
      ∑ z ∈ B, planarXYRegionCorrelation N S β x z * planarXYCorrelation N β z y

namespace XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Charge of an oriented bond: `true` traverses `D e`, `false` its reverse. -/
def orientedCharge {s : Finset E} (D : E → V → ℤ) (j : ↥s × Bool) : V → ℤ :=
  if j.2 then D j.1 else -D j.1

/-- Divergence of an integer current that traverses each oriented bond `a j` times. -/
def currentCharge {s : Finset E} (D : E → V → ℤ) (a : ↥s × Bool → ℕ) : V → ℤ :=
  ∑ j, (a j : ℤ) • orientedCharge D j

/-- Weight of an integer current at inverse temperature `β`. -/
noncomputable def currentWeight {s : Finset E} (β : ℝ) (a : ↥s × Bool → ℕ) : ℝ :=
  ∏ j, (β / 2) ^ a j / ((a j).factorial : ℝ)

/-- Total weight of the currents of size `n` with divergence `q`. -/
noncomputable def currentSum [DecidableEq E] (s : Finset E) (D : E → V → ℤ) (β : ℝ)
    (q : V → ℤ) (n : ℕ) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (↥s × Bool)).piAntidiag n with currentCharge D a = q,
    currentWeight β a

/-- Bonds of the box of radius `N` induced on `T`. -/
def regionEdges (N : ℕ) (T : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × Bool) :=
  (edges N).filter fun e => e.1 ∈ T ∧ e.1 + axis e.2 ∈ T

end XYFourier

namespace LoopRep

/-- A maximal partial matching of `α` into `β`: injective where defined, and
either every element of `α` or every element of `β` is matched. -/
def IsMaxMatch {α β : Type*} (f : α → Option β) : Prop :=
  (∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) ∧
    ((∀ a, ∃ b, f a = some b) ∨ (∀ b, ∃ a, f a = some b))

end LoopRep

private theorem shift_apply (x0 z : ℤ × ℤ) : planarXYShift x0 z = x0 + z := rfl

namespace LiebCut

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
        (continuous_apply (A := fun _ : ↥(planarXYBox n) => UnitAddCircle)
          (⟨z,hz⟩ : ↥(planarXYBox n)))
    · simp only [turn, dif_neg hz]
      exact continuous_const
  change Continuous (fun t => turn n x t - turn n y t)
  exact (h x).fun_sub (h y)

private theorem contC : Continuous C :=
  Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private theorem contS : Continuous S :=
  Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private def step (b : Bool) : Site := if b then (1,0) else (0,1)

private def bnd (N : ℕ) (T : Finset Site) (x : Site) (b : Bool) (t : Tor N) : ℝ :=
  if x + step b ∈ T then dot N x (x + step b) t else 0

private def WT (N : ℕ) (T : Finset Site) (β : ℝ) (t : Tor N) : ℝ :=
  Real.exp (β * ∑ x ∈ T, (bnd N T x true t + bnd N T x false t))

private theorem contWT (N : ℕ) (T : Finset Site) (β : ℝ) : Continuous (WT N T β) := by
  have h (x : Site) (b : Bool) : Continuous (bnd N T x b) := by
    unfold bnd
    split_ifs
    · exact contC.comp (cont_phase _ _ _)
    · exact continuous_const
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun x _ => (h x true).add (h x false)))

private def liftTurns (n : ℕ) (u : ↥(planarXYBox n) → ℝ) : Tor n :=
  fun i => ↑(u i)

private theorem push (n : ℕ) :
    MeasurePreserving (liftTurns n) (planarXYReference n) (law n) := by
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

private theorem weight_lift (N : ℕ) (T : Finset Site) (β : ℝ) (u : ↥(planarXYBox N) → ℝ) :
    WT N T β (liftTurns N u) = planarXYRegionWeight N T β u := by
  simp only [WT, bnd, step, if_true, Bool.false_eq_true, if_false, dot_lift,
    planarXYRegionWeight]

private theorem integrate_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    {p : X → Y} (h : MeasurePreserving p μ ν) (f : Y → ℝ) (hf : Continuous f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]

private theorem region_torus (N : ℕ) (T : Finset Site) (β : ℝ) (x y : Site) :
    planarXYRegionCorrelation N T β x y =
      (∫ t, dot N x y t * WT N T β t ∂law N) / (∫ t, WT N T β t ∂law N) := by
  have hnum := integrate_map (push N) (fun t => dot N x y t * WT N T β t)
    ((contC.comp (cont_phase N x y)).mul (contWT N T β))
  have hden := integrate_map (push N) (WT N T β) (contWT N T β)
  simp only [dot_lift, weight_lift] at hnum hden
  unfold planarXYRegionCorrelation
  rw [hnum, hden]

private abbrev Edge (N : ℕ) := ↥(planarXYBox N) × Bool

private def kappa (N : ℕ) (T : Finset Site) (β : ℝ) (i : Edge N) : ℝ :=
  if i.1.val ∈ T ∧ i.1.val + step i.2 ∈ T then β else 0

private def arg (N : ℕ) (i : Edge N) := phase N i.1.val (i.1.val + step i.2)

private theorem energy {N : ℕ} {T : Finset Site} (h : T ⊆ planarXYBox N) (β : ℝ)
    (t : Tor N) :
    Real.exp (∑ i, kappa N T β i * C (arg N i t)) = WT N T β t := by
  let f := fun x : Site => if x ∈ T then
    β * (bnd N T x true t + bnd N T x false t) else 0
  have he (x : ↥(planarXYBox N)) :
      (∑ b : Bool, kappa N T β (x,b) * C (arg N (x,b) t)) = f x.val := by
    rw [Fintype.sum_bool]
    by_cases hx : x.val ∈ T
    · by_cases hr : x.val + step true ∈ T <;>
        by_cases hu : x.val + step false ∈ T <;>
        simp [kappa, f, arg, bnd, dot, hx, hr, hu, mul_add]
    · simp [kappa, f, hx]
  unfold WT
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

private def restrictShift {m N : ℕ} (x0 : Site)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) : Tor N →+ Tor m where
  toFun t j := t ⟨x0 + j.val, h j.val j.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem preserveShift {m N : ℕ} (x0 : Site)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) :
    MeasurePreserving (restrictShift x0 h) (law N) (law m) := by
  have hc : Continuous (restrictShift x0 h) :=
    continuous_pi fun j => continuous_apply
      (⟨x0 + j.val, h j.val j.property⟩ : ↥(planarXYBox N))
  have hs : Function.Surjective (restrictShift x0 h) := by
    intro t
    refine ⟨fun i => turn m (i.val - x0) t, ?_⟩
    funext j
    change turn m (x0 + j.val - x0) t = t j
    rw [add_sub_cancel_left]
    simp [turn, j.property]
  exact AddMonoidHom.measurePreserving hc hs (by simp)

private theorem turn_shift {m N : ℕ} (x0 : Site)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) (t : Tor N) {j : Site}
    (hj : j ∈ planarXYBox m) :
    turn m j (restrictShift x0 h t) = turn N (x0 + j) t := by
  simp only [turn, dif_pos hj, dif_pos (h j hj)]
  rfl

private theorem dot_shift {m N : ℕ} (x0 : Site)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) (t : Tor N) {a b : Site}
    (ha : a ∈ planarXYBox m) (hb : b ∈ planarXYBox m) :
    dot m a b (restrictShift x0 h t) = dot N (x0 + a) (x0 + b) t := by
  change C (turn m a _ - turn m b _) = C (turn N (x0 + a) t - turn N (x0 + b) t)
  rw [turn_shift x0 h t ha, turn_shift x0 h t hb]

private theorem weight_shift {m N : ℕ} (x0 : Site)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) (β : ℝ) (t : Tor N) :
    WT N ((planarXYBox m).map (planarXYShift x0)) β t =
      WT m (planarXYBox m) β (restrictShift x0 h t) := by
  unfold WT
  apply congrArg Real.exp
  apply congrArg (fun a : ℝ => β * a)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hb (b : Bool) : bnd N ((planarXYBox m).map (planarXYShift x0)) (planarXYShift x0 j) b t =
      bnd m (planarXYBox m) j b (restrictShift x0 h t) := by
    have he : planarXYShift x0 j + step b = planarXYShift x0 (j + step b) := by
      rw [shift_apply, shift_apply, add_assoc]
    have hmem : planarXYShift x0 j + step b ∈ (planarXYBox m).map (planarXYShift x0) ↔
        j + step b ∈ planarXYBox m := by
      rw [he]
      exact Finset.mem_map' _
    unfold bnd
    by_cases hs : j + step b ∈ planarXYBox m
    · rw [if_pos (hmem.mpr hs), if_pos hs, dot_shift x0 h t hj hs, he, shift_apply, shift_apply]
    · rw [if_neg (fun h' => hs (hmem.mp h')), if_neg hs]
  rw [hb true, hb false]

/-- Finite-volume positivity of the free-box correlation. -/
private theorem corr_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {z y : ℤ × ℤ}
    (hz : z ∈ planarXYBox N) (hy : y ∈ planarXYBox N) :
    0 ≤ planarXYCorrelation N β z y := by
  by_cases h : z = y
  · subst y
    rw [planarXYCorrelation_self]
    exact zero_le_one
  · rw [← planarXY_zero_off_diagonal N z y hz hy h]
    exact FreeXY.planarXY_box_beta_mono le_rfl le_rfl hβ hz hy

end LiebCut

open LiebCut in
/-- Ginibre monotonicity of induced-subgraph correlations: enlarging the
vertex set inside the box does not decrease any two-point function. -/
theorem planarXYRegion_mono {N : ℕ} {T T' : Finset (ℤ × ℤ)} (hT : T ⊆ T')
    (hT' : T' ⊆ planarXYBox N) {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    planarXYRegionCorrelation N T β x y ≤ planarXYRegionCorrelation N T' β x y := by
  haveI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hk (i : Edge N) : kappa N T β i ≤ kappa N T' β i := by
    unfold kappa
    split_ifs with hs ht
    · exact le_rfl
    · exact (ht ⟨hT hs.1, hT hs.2⟩).elim
    · exact hβ
    · exact le_rfl
  have hcmp := Ginibre.xy_bond_comparison (law N) (halfTor N)
    (fun i t => C (arg N i t)) (fun i t => S (arg N i t))
    (fun i => contC.comp (cont_phase _ _ _)) (fun i => contS.comp (cont_phase _ _ _))
    (fun i u v => by rw [map_add, plus]) (fun i u v => by rw [map_sub, minus])
    (dot N x y) (fun t => S (phase N x y t))
    (contC.comp (cont_phase N x y)) (contS.comp (cont_phase N x y))
    (by intro u v; unfold dot; rw [map_sub, map_add, minus, plus]; ring)
    (kappa N T β) (kappa N T' β) (by intro i; unfold kappa; split <;> simp [hβ]) hk
  rw [region_torus, region_torus]
  simpa only [energy (hT.trans hT'), energy hT'] using hcmp

/-- The whole box is the free box. -/
theorem planarXYRegionCorrelation_box (N : ℕ) (β : ℝ) (x y : ℤ × ℤ) :
    planarXYRegionCorrelation N (planarXYBox N) β x y = planarXYCorrelation N β x y :=
  rfl

open LiebCut in
/-- A translated copy of the box of radius `m`, embedded in the box of
radius `N`, has the free box-`m` correlations. -/
theorem planarXYRegion_translate {m N : ℕ} (x0 : ℤ × ℤ)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) (β : ℝ) {a b : ℤ × ℤ}
    (ha : a ∈ planarXYBox m) (hb : b ∈ planarXYBox m) :
    planarXYRegionCorrelation N ((planarXYBox m).map (planarXYShift x0)) β (x0 + a) (x0 + b) =
      planarXYCorrelation m β a b := by
  rw [← planarXYRegionCorrelation_box, region_torus, region_torus]
  have hR := preserveShift (m := m) x0 h
  have hnum := integrate_map hR (fun t => dot m a b t * WT m (planarXYBox m) β t)
    ((contC.comp (cont_phase m a b)).mul (contWT m _ β))
  have hden := integrate_map hR (WT m (planarXYBox m) β) (contWT m _ β)
  simp only [dot_shift x0 h _ ha hb, ← weight_shift x0 h] at hnum hden
  rw [hnum, hden]

/-- The translated diamond cut inequality of CP-101, derived from the
finite Lieb–Rivasseau inequality by Ginibre monotonicity, translation and
the free infinite-volume limit. -/
theorem planarXY_cut_of_liebRivasseau {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n)
    (hm : 2 * n ≤ m) (hLR : PlanarXYLiebRivasseau β) (x y : ℤ × ℤ)
    (hxy : 2 * n < (x.1 - y.1).natAbs + (x.2 - y.2).natAbs) :
    FreeXY.freeCorrelation β x y ≤ ∑ z ∈ planarXYDiamond n,
      planarXYCorrelation m β (0, 0) z * FreeXY.freeCorrelation β (x + z) y := by
  let S := ((planarXYBox (2 * n)).filter
    (fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs ≤ 2 * n)).map (planarXYShift x)
  let B := (planarXYDiamond n).map (planarXYShift x)
  let T := (planarXYBox m).map (planarXYShift x)
  have hBox (k : ℕ) (w : ℤ × ℤ) :
      w ∈ planarXYBox k ↔ w.1.natAbs ≤ k ∧ w.2.natAbs ≤ k := by
    simp only [planarXYBox, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    omega
  have hSmem (w : ℤ × ℤ) :
      w ∈ S ↔ (w.1 - x.1).natAbs + (w.2 - x.2).natAbs ≤ 2 * n := by
    simp only [S, Finset.mem_map, Finset.mem_filter, shift_apply, hBox]
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left] using hu
    · intro hw
      refine ⟨w - x, ?_, add_sub_cancel x w⟩
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
  have hBmem (w : ℤ × ℤ) :
      w ∈ B ↔ (w.1 - x.1).natAbs + (w.2 - x.2).natAbs = 2 * n := by
    simp only [B, Finset.mem_map, shift_apply, planarXYDiamond_mem hn]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left] using hu
    · intro hw
      refine ⟨w - x, ?_, add_sub_cancel x w⟩
      simpa only [Prod.fst_sub, Prod.snd_sub] using hw
  let N0 := m + (x.1.natAbs + x.2.natAbs) + (y.1.natAbs + y.2.natAbs)
  have hFinite (N : ℕ) (hN : N0 ≤ N) :
      planarXYCorrelation N β x y ≤ ∑ z ∈ planarXYDiamond n,
        planarXYCorrelation m β (0, 0) z * planarXYCorrelation N β (x + z) y := by
    have hTbox : ∀ j ∈ planarXYBox m, x + j ∈ planarXYBox N := by
      intro j hj
      rw [hBox] at hj ⊢
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    have hyN : y ∈ planarXYBox N := by
      rw [hBox]
      omega
    have hTN : T ⊆ planarXYBox N := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hw
      exact hTbox j hj
    have hST : S ⊆ T := by
      intro w hw
      have hd := (hSmem w).mp hw
      refine Finset.mem_map.mpr ⟨w - x, ?_, add_sub_cancel x w⟩
      rw [hBox]
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    have hBS : B ⊆ S := fun w hw => (hSmem w).mpr ((hBmem w).mp hw).le
    have hxS : x ∈ S := (hSmem x).mpr (by simp)
    have hyS : y ∉ S := by
      intro hy
      have := (hSmem y).mp hy
      omega
    have hBoundary : ∀ w ∈ S, ∀ v ∈ planarXYBox N, v ∉ S →
        (v = w + (1, 0) ∨ v = w + (0, 1) ∨ w = v + (1, 0) ∨ w = v + (0, 1)) → w ∈ B := by
      intro w hw v _ hv hadj
      have hw' := (hSmem w).mp hw
      have hv' : ¬ ((v.1 - x.1).natAbs + (v.2 - x.2).natAbs ≤ 2 * n) :=
        fun h => hv ((hSmem v).mpr h)
      rw [hBmem]
      rcases hadj with rfl | rfl | rfl | rfl <;>
        simp only [Prod.fst_add, Prod.snd_add] at hw' hv' ⊢ <;> omega
    have hLRN := hLR N S B x y (hST.trans hTN) hBS hxS hyN hyS hBoundary
    refine hLRN.trans ?_
    calc
      _ ≤ ∑ z ∈ B, planarXYRegionCorrelation N T β x z * planarXYCorrelation N β z y := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact mul_le_mul_of_nonneg_right (planarXYRegion_mono hST hTN hβ x z)
          (LiebCut.corr_nonneg hβ (hTN (hST (hBS hz))) hyN)
      _ = _ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := planarXYDiamond_subset_box hn hm hu
        have h0 : ((0 : ℤ), (0 : ℤ)) ∈ planarXYBox m := by
          rw [hBox]
          simp
        have htr := planarXYRegion_translate x hTbox β h0 hu'
        have he : x + ((0 : ℤ), (0 : ℤ)) = x := by
          ext <;> simp
        rw [he] at htr
        simp only [shift_apply]
        exact congrArg (· * planarXYCorrelation N β (x + u) y) htr
  have hL := FreeXY.freeCorrelation_tendsto hβ x y
  have hRt : Tendsto (fun N => ∑ z ∈ planarXYDiamond n,
      planarXYCorrelation m β (0, 0) z * planarXYCorrelation N β (x + z) y) atTop
      (𝓝 (∑ z ∈ planarXYDiamond n,
        planarXYCorrelation m β (0, 0) z * FreeXY.freeCorrelation β (x + z) y)) :=
    tendsto_finsetSum _ fun z _ =>
      (FreeXY.freeCorrelation_tendsto hβ (x + z) y).const_mul _
  exact le_of_tendsto_of_tendsto hL hRt
    (by filter_upwards [eventually_ge_atTop N0] with N hN using hFinite N hN)

/-- CP-101 with the translated cut hypothesis replaced by the finite
Lieb–Rivasseau inequality on the free boxes. -/
theorem planarXY_exponential_of_diamond_liebRivasseau
    {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (hSubunit : planarXYDiamondSum m n β < 1) (hLR : PlanarXYLiebRivasseau β) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y) :=
  planarXY_exponential_of_diamond_cut hβ hn hm hSubunit
    (fun x y hxy => planarXY_cut_of_liebRivasseau hβ hn hm hLR x y hxy)

/-! ## Integer-current expansion (finite inequality, part 1)

Write `exp (β cos θ) = exp (β/2 · e^{iθ}) exp (β/2 · e^{-iθ})`. Expanding the
exponential of the sum over oriented bonds by the multinomial theorem and
integrating each character against the uniform torus law (orthogonality)
expresses every Fourier moment as a sum over integer currents
`a : oriented bonds → ℕ` with prescribed divergence, each weighted by
`∏ (β/2)^{a j} / (a j)!`. The sum is graded by the total size `n` of the
current; each grade is a finite sum.
-/

namespace XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

private theorem phase_lin {ι : Type*} (t : Finset ι) (c : ι → ℤ) (p : ι → V → ℤ)
    (x : V → ℝ) :
    phase (∑ j ∈ t, c j • p j) x = ∑ j ∈ t, (c j : ℝ) * phase (p j) x := by
  simp only [phase, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring

private theorem phase_neg' (p : V → ℤ) (x : V → ℝ) : phase (-p) x = -phase p x := by
  simp only [phase, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

private theorem phase_sub' (p r : V → ℤ) (x : V → ℝ) :
    phase (p - r) x = phase p x - phase r x := by
  simp only [phase, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]

private theorem phase_zero' (x : V → ℝ) : phase (0 : V → ℤ) x = 0 := by
  simp [phase]

private theorem phase_cont (p : V → ℤ) : Continuous (phase p) := by
  unfold phase
  fun_prop

private theorem two_cos (θ : ℝ) :
    Complex.exp (↑θ * Complex.I) + Complex.exp (↑(-θ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg, neg_mul]
  ring

private noncomputable def zc {s : Finset E} (D : E → V → ℤ) (j : ↥s × Bool) (x : V → ℝ) : ℂ :=
  Complex.exp (↑(phase (orientedCharge D j) x) * Complex.I)

private theorem exponent_eq (s : Finset E) (D : E → V → ℤ) (β : ℝ) (x : V → ℝ) :
    ∑ j : ↥s × Bool, ((β / 2 : ℝ) : ℂ) * zc D j x =
      ((β * ∑ e ∈ s, Real.cos (phase (D e) x) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  have hpair (e : ↥s) : ∑ b : Bool, ((β / 2 : ℝ) : ℂ) * zc D (e, b) x =
      ((β * Real.cos (phase (D e) x) : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    simp only [zc, orientedCharge, if_true, Bool.false_eq_true, if_false, phase_neg']
    rw [← mul_add, two_cos]
    push_cast
    ring
  simp_rw [hpair]
  rw [← Finset.sum_coe_sort s (fun e => Real.cos (phase (D e) x)), Finset.mul_sum]
  push_cast
  rfl

private theorem power_term [DecidableEq E] (s : Finset E) (D : E → V → ℤ) (β : ℝ)
    (x : V → ℝ) (n : ℕ) :
    (∑ j : ↥s × Bool, ((β / 2 : ℝ) : ℂ) * zc D j x) ^ n / (n.factorial : ℂ) =
      ∑ a ∈ (Finset.univ : Finset (↥s × Bool)).piAntidiag n,
        (currentWeight β a : ℂ) * ∏ j, zc D j x ^ a j := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsum := (Finset.mem_piAntidiag.mp ha).1
  have hspec := Nat.multinomial_spec Finset.univ a
  rw [hsum] at hspec
  have hn : (n.factorial : ℂ) =
      (∏ j, ((a j).factorial : ℂ)) * (Nat.multinomial Finset.univ a : ℂ) := by
    exact_mod_cast hspec.symm
  have hm : (Nat.multinomial Finset.univ a : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos _ _).ne'
  have hf : (∏ j, ((a j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have hw : (currentWeight β a : ℂ) =
      (∏ j, ((β / 2 : ℝ) : ℂ) ^ a j) / ∏ j, ((a j).factorial : ℂ) := by
    simp only [currentWeight, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, Finset.prod_div_distrib]
  rw [hn, hw]
  simp only [mul_pow, Finset.prod_mul_distrib]
  field_simp

private theorem prod_zc (s : Finset E) (D : E → V → ℤ) (a : ↥s × Bool → ℕ) (x : V → ℝ) :
    ∏ j, zc D j x ^ a j = Complex.exp (↑(phase (currentCharge D a) x) * Complex.I) := by
  simp only [zc, ← Complex.exp_natCast_mul, ← Complex.exp_sum, currentCharge, phase_lin,
    Int.cast_natCast]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem one_dim (k : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (↑(2 * Real.pi * ((k : ℝ) * t)) * Complex.I)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I ≠ 0 := by
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hk') Complex.I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have he (t : ℝ) : (↑(2 * Real.pi * ((k : ℝ) * t)) : ℂ) * Complex.I =
        (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (t : ℂ) := by
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

private theorem orthogonality (k : V → ℤ) :
    (∫ x, Complex.exp (↑(phase k x) * Complex.I) ∂turns V) = if k = 0 then 1 else 0 := by
  have hf (x : V → ℝ) : Complex.exp (↑(phase k x) * Complex.I) =
      ∏ v, Complex.exp (↑(2 * Real.pi * ((k v : ℝ) * x v)) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [phase]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hf]
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : V => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (fun v t => Complex.exp (↑(2 * Real.pi * ((k v : ℝ) * t)) * Complex.I))
  unfold turns
  rw [hprod]
  simp_rw [one_dim]
  rw [Fintype.prod_boole]
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : ¬ ∀ i, k i = 0 := fun h => hk (funext h)
    simp only [hk', hk, if_false]

private theorem turns_integrable_c {f : (V → ℝ) → ℂ} (hf : Continuous f) :
    Integrable f (turns V) := by
  have compact : IsCompact (Set.pi (Set.univ : Set V) fun _ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have integrable := hf.continuousOn.integrableOn_compact
    (μ := Measure.pi fun _ : V => volume) compact
  rw [IntegrableOn, Measure.restrict_pi_pi] at integrable
  exact integrable

/-- Integer-current expansion of a Fourier moment of the finite planar rotator:
the moment with charge `q` is the sum over all integer currents with
divergence `q`, graded by their size. -/
theorem moment_current_expansion [DecidableEq E] (s : Finset E) (D : E → V → ℤ) (β : ℝ)
    (q : V → ℤ) : HasSum (currentSum s D β q) (moment s D β q) := by
  haveI : IsFiniteMeasure (turns V) := by
    unfold turns
    infer_instance
  let X := fun x : V → ℝ => ∑ j : ↥s × Bool, ((β / 2 : ℝ) : ℂ) * zc D j x
  let ph := fun x : V → ℝ => Complex.exp (↑(-phase q x) * Complex.I)
  let F := fun (n : ℕ) (x : V → ℝ) => ph x * (X x ^ n / (n.factorial : ℂ))
  let f := fun x : V → ℝ => ph x * (weight s D β x : ℂ)
  have hzc (j : ↥s × Bool) : Continuous (zc D j) := by
    unfold zc
    have := phase_cont (orientedCharge D j)
    fun_prop
  have hX : Continuous X := continuous_finsetSum _ fun j _ => continuous_const.mul (hzc j)
  have hph : Continuous ph := by
    have := phase_cont q
    unfold ph
    fun_prop
  have hlim (x : V → ℝ) : HasSum (fun n => F n x) (f x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (X x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    have hw : (weight s D β x : ℂ) = Complex.exp (X x) := by
      rw [weight, Complex.ofReal_exp]
      exact congrArg Complex.exp (exponent_eq s D β x).symm
    simp only [f, hw]
    exact h.mul_left (ph x)
  let M : ℝ := Fintype.card (↥s × Bool) * |β|
  have hXn (x : V → ℝ) : ‖X x‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    have hj (j : ↥s × Bool) : ‖((β / 2 : ℝ) : ℂ) * zc D j x‖ ≤ |β| := by
      rw [norm_mul, zc, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_two]
      linarith [abs_nonneg β]
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    simp [M]
  have hbound (n : ℕ) (x : V → ℝ) : ‖F n x‖ ≤ M ^ n / n.factorial := by
    simp only [F, ph, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_pow,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hXn x) n)
      (Nat.cast_nonneg _)
  have hint := hasSum_integral_of_dominated_convergence (μ := turns V) (F := F) (f := f)
    (fun n _ => M ^ n / n.factorial)
    (fun n => (hph.mul ((hX.pow n).div_const _)).aestronglyMeasurable)
    (fun n => ae_of_all _ (hbound n))
    (ae_of_all _ fun _ => Real.summable_pow_div_factorial M)
    (integrable_const _) (ae_of_all _ hlim)
  have hterm (n : ℕ) : ∫ x, F n x ∂turns V = (currentSum s D β q n : ℂ) := by
    have hF (x : V → ℝ) : F n x = ∑ a ∈ (Finset.univ : Finset (↥s × Bool)).piAntidiag n,
        (currentWeight β a : ℂ) *
          Complex.exp (↑(phase (currentCharge D a - q) x) * Complex.I) := by
      simp only [F, X, ph, power_term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [prod_zc, phase_sub', mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hF]
    rw [MeasureTheory.integral_finsetSum _ (f := fun a x => (currentWeight β a : ℂ) *
        Complex.exp (↑(phase (currentCharge D a - q) x) * Complex.I))
      (fun a _ => turns_integrable_c (by have := phase_cont (currentCharge D a - q); fun_prop))]
    simp only [integral_const_mul, orthogonality, sub_eq_zero, currentSum, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have hre := Complex.reCLM.hasSum hint
  simp only [hterm, Complex.reCLM_apply, Complex.ofReal_re] at hre
  convert hre using 1
  have hfi : Integrable f (turns V) := turns_integrable_c (hph.mul (Complex.continuous_ofReal.comp
    (by unfold weight; have := fun e => phase_cont (D e); fun_prop)))
  have hre' := integral_re (𝕜 := ℂ) hfi
  simp only [RCLike.re_to_complex] at hre'
  rw [← hre']
  unfold moment
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [f, ph, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Part 2, first step: a current whose divergence is `δ_x − δ_y` contains a
directed path from `x` to `y` through oriented bonds it traverses. Each
oriented bond `j` carries `δ_{src j} − δ_{dst j}`. -/
theorem current_path {s : Finset E} (D : E → V → ℤ) (a : ↥s × Bool → ℕ)
    (src dst : ↥s × Bool → V)
    (hD : ∀ j, orientedCharge D j =
      fun v => (if v = src j then 1 else 0) - (if v = dst j then 1 else 0))
    {x y : V} (ha : currentCharge D a =
      fun v => (if v = x then 1 else 0) - (if v = y then 1 else 0)) (hxy : x ≠ y) :
    Relation.ReflTransGen (fun u v => ∃ j, 0 < a j ∧ src j = u ∧ dst j = v) x y := by
  classical
  let step := fun u v => ∃ j, 0 < a j ∧ src j = u ∧ dst j = v
  let R : Finset V := Finset.univ.filter fun v => Relation.ReflTransGen step x v
  by_contra hy
  have hyR : y ∉ R := fun h => hy (Finset.mem_filter.mp h).2
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hleft : (∑ v ∈ R, currentCharge D a v) = 1 := by
    rw [ha]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hxR, if_neg hyR]
    norm_num
  have hright : (∑ v ∈ R, currentCharge D a v) ≤ 0 := by
    have hexp : (∑ v ∈ R, currentCharge D a v) =
        ∑ j, (a j : ℤ) * ((if src j ∈ R then 1 else 0) - (if dst j ∈ R then 1 else 0)) := by
      simp only [currentCharge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hD j]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [hexp]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : a j = 0
    · simp [hj]
    · by_cases hs : src j ∈ R
      · have hd : dst j ∈ R := by
          have hsx : Relation.ReflTransGen step x (src j) := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsx.tail ⟨j, Nat.pos_of_ne_zero hj, rfl, rfl⟩⟩
        simp [hs, hd]
      · rw [if_neg hs]
        have h0 : (0 : ℤ) ≤ a j := Int.natCast_nonneg _
        split_ifs <;> linarith
  omega

/-- The induced-subgraph weight is the Fourier weight of the induced bonds. -/
theorem region_weight {N : ℕ} {T : Finset (ℤ × ℤ)} (hT : T ⊆ planarXYBox N) (β : ℝ) :
    weight (regionEdges N T) (bondCharge N) β = planarXYRegionWeight N T β := by
  ext θ
  unfold weight planarXYRegionWeight
  apply congrArg fun t : ℝ => Real.exp (β * t)
  rw [regionEdges, edges, Finset.filter_filter, Finset.sum_filter, Finset.product_eq_sprod,
    Finset.sum_product, ← Finset.sum_subset hT (fun x _ hx => by simp [hx])]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hb (b : Bool) :
      (if x + axis b ∈ planarXYBox N ∧ x ∈ T ∧ x + axis b ∈ T then
        Real.cos (phase (bondCharge N (x, b)) θ) else 0) =
      (if x + axis b ∈ T then planarXYDot N θ x (x + axis b) else 0) := by
    by_cases hy : x + axis b ∈ T
    · rw [if_pos ⟨hT hy, hx, hy⟩, if_pos hy]
      exact charge_phase (hT hx) (hT hy) θ
    · rw [if_neg (fun h => hy h.2.2), if_neg hy]
  rw [Fintype.sum_bool]
  exact congrArg₂ (· + ·) (hb true) (hb false)

/-- Integer-current expansions of the numerator and the partition function of
an induced-subgraph correlation in the box (`T = planarXYBox N` gives the
free box). -/
theorem planarXYRegion_currents {N : ℕ} {T : Finset (ℤ × ℤ)} (hT : T ⊆ planarXYBox N) (β : ℝ)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox N) (hy : y ∈ planarXYBox N) :
    HasSum (currentSum (regionEdges N T) (bondCharge N) β (charge N x y))
        (∫ θ, planarXYDot N θ x y * planarXYRegionWeight N T β θ ∂planarXYReference N) ∧
      HasSum (currentSum (regionEdges N T) (bondCharge N) β 0)
        (∫ θ, planarXYRegionWeight N T β θ ∂planarXYReference N) := by
  constructor
  · have h := moment_current_expansion (regionEdges N T) (bondCharge N) β (charge N x y)
    simp only [moment, region_weight hT, charge_phase hx hy] at h
    exact h
  · have h := moment_current_expansion (regionEdges N T) (bondCharge N) β 0
    simp only [moment, region_weight hT, phase_zero', Real.cos_zero, one_mul] at h
    exact h

/-- Induced-subgraph correlations as ratios of integer-current sums. -/
theorem planarXYRegionCorrelation_eq_currents {N : ℕ} {T : Finset (ℤ × ℤ)}
    (hT : T ⊆ planarXYBox N) (β : ℝ) {x y : ℤ × ℤ} (hx : x ∈ planarXYBox N)
    (hy : y ∈ planarXYBox N) :
    planarXYRegionCorrelation N T β x y =
      (∑' n, currentSum (regionEdges N T) (bondCharge N) β (charge N x y) n) /
        ∑' n, currentSum (regionEdges N T) (bondCharge N) β 0 n := by
  obtain ⟨h1, h2⟩ := planarXYRegion_currents hT β hx hy
  rw [h1.tsum_eq, h2.tsum_eq]
  rfl

end XYFourier

/-! ## Coloured loop representation (part 2, after van Engelenburg–Lis, Appendix A)

Proof-only machinery toward the finite Lieb–Rivasseau inequality (arXiv:2110.09465,
Appendix A, definition of coloured loop configurations, weight (17), identity (19)).
A multigraph `M` on the bonds has labelled copies `Copy B M`. A configuration
orients and colours every copy and records, by `next`, which outgoing copy
follows each incoming copy at its head. At each vertex outside `S` this pairing
is a maximal partial matching, so exactly `|φ_v|` arrows stay unmatched
(`φ_v` = outgoing minus incoming). The weight is (17),
`∏_{v∉S} |φ_v|! / ((deg v + |φ_v|)/2)! · ∏_e (β/2)^{M_e} / M_e!`;
here `(deg v + |φ_v|)/2 = max (in v) (out v)`, so the vertex factor is the
reciprocal of `(max).descFactorial (min)`, the number of maximal matchings
(`card_maxMatch`, `vertexFactor_eq`).

The matching count gives the vertex factor in (17).
-/

namespace LoopRep

private theorem maxMatch_total {α β : Type*} [Fintype α] [Fintype β]
    {f : α → Option β} (hf : IsMaxMatch f) (hcard : Fintype.card α ≤ Fintype.card β) :
    ∀ a, ∃ b, f a = some b := by
  classical
  rcases hf.2 with h | h
  · exact h
  · by_contra hne
    push_neg at hne
    obtain ⟨a0, ha0⟩ := hne
    have ha0' : f a0 = none := by
      cases hfa : f a0 with
      | none => rfl
      | some b => exact absurd hfa (ha0 b)
    choose g hg using h
    have hginj : Function.Injective g := by
      intro b₁ b₂ he
      try dsimp only at he
      have h1 := hg b₁
      rw [he, hg b₂] at h1
      exact (Option.some_injective _ h1).symm
    have hne' : ∀ b, g b ≠ a0 := by
      intro b he
      have := hg b
      rw [he, ha0'] at this
      simp at this
    have hsub := Fintype.card_le_of_injective (fun b => (⟨g b, hne' b⟩ : {a // a ≠ a0}))
      (fun b₁ b₂ he => hginj (congrArg Subtype.val he))
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hsub
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a0⟩
    omega

private theorem maxMatch_onto {α β : Type*} [Fintype α] [Fintype β]
    {f : α → Option β} (hf : IsMaxMatch f) (hcard : Fintype.card β < Fintype.card α) :
    ∀ b, ∃ a, f a = some b := by
  rcases hf.2 with h | h
  · choose g hg using h
    have hginj : Function.Injective g := by
      intro a₁ a₂ he
      have h1 := hg a₁
      rw [he] at h1
      exact hf.1 _ _ _ h1 (hg a₂)
    exact absurd (Fintype.card_le_of_injective g hginj) (by omega)
  · exact h

private theorem some_valid {α β : Type*} (g : α ↪ β) : IsMaxMatch (fun a => some (g a)) :=
  ⟨fun _ _ _ h1 h2 =>
    g.injective ((Option.some_injective _ h1).trans (Option.some_injective _ h2).symm),
    Or.inl fun a => ⟨g a, rfl⟩⟩

/-- With `card α ≤ card β`, maximal matchings are the embeddings `α ↪ β`. -/
private noncomputable def maxMatchEquivLe {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α ≤ Fintype.card β) :
    {f : α → Option β // IsMaxMatch f} ≃ (α ↪ β) where
  toFun f := ⟨fun a => Classical.choose (maxMatch_total f.2 hcard a), by
    intro a₁ a₂ he
    try dsimp only at he
    have h1 := Classical.choose_spec (maxMatch_total f.2 hcard a₁)
    have h2 := Classical.choose_spec (maxMatch_total f.2 hcard a₂)
    rw [he] at h1
    exact f.2.1 _ _ _ h1 h2⟩
  invFun g := ⟨fun a => some (g a), some_valid g⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    exact (Classical.choose_spec (maxMatch_total f.2 hcard a)).symm
  right_inv g := by
    ext a
    exact (Option.some_injective _
      (Classical.choose_spec (maxMatch_total (some_valid g) hcard a))).symm

open Classical in
/-- The partial inverse of an embedding. -/
private noncomputable def ofEmb {α β : Type*} (g : β ↪ α) (a : α) : Option β :=
  if h : ∃ b, g b = a then some (Classical.choose h) else none

private theorem ofEmb_apply {α β : Type*} (g : β ↪ α) (b : β) : ofEmb g (g b) = some b := by
  have e : ∃ b', g b' = g b := ⟨b, rfl⟩
  rw [ofEmb, dif_pos e]
  exact congrArg some (g.injective (Classical.choose_spec e))

private theorem ofEmb_eq_some {α β : Type*} {g : β ↪ α} {a : α} {b : β}
    (h : ofEmb g a = some b) : g b = a := by
  rw [ofEmb] at h
  split_ifs at h with e
  · rw [← Option.some_injective _ h]
    exact Classical.choose_spec e

private theorem ofEmb_valid {α β : Type*} (g : β ↪ α) : IsMaxMatch (ofEmb g) :=
  ⟨fun _ _ _ h1 h2 => (ofEmb_eq_some h1).symm.trans (ofEmb_eq_some h2),
    Or.inr fun b => ⟨g b, ofEmb_apply g b⟩⟩

/-- With `card β < card α`, maximal matchings are the embeddings `β ↪ α`. -/
private noncomputable def maxMatchEquivGt {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card β < Fintype.card α) :
    {f : α → Option β // IsMaxMatch f} ≃ (β ↪ α) where
  toFun f := ⟨fun b => Classical.choose (maxMatch_onto f.2 hcard b), by
    intro b₁ b₂ he
    try dsimp only at he
    have h1 := Classical.choose_spec (maxMatch_onto f.2 hcard b₁)
    have h2 := Classical.choose_spec (maxMatch_onto f.2 hcard b₂)
    rw [he, h2] at h1
    exact (Option.some_injective _ h1).symm⟩
  invFun g := ⟨ofEmb g, ofEmb_valid g⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    let g : β ↪ α := ⟨fun b => Classical.choose (maxMatch_onto f.2 hcard b), by
      intro b₁ b₂ he
      try dsimp only at he
      have h1 := Classical.choose_spec (maxMatch_onto f.2 hcard b₁)
      have h2 := Classical.choose_spec (maxMatch_onto f.2 hcard b₂)
      rw [he, h2] at h1
      exact (Option.some_injective _ h1).symm⟩
    change ofEmb g a = f.1 a
    cases hfa : f.1 a with
    | some b =>
      have hg : g b = a := f.2.1 _ _ _ (Classical.choose_spec (maxMatch_onto f.2 hcard b)) hfa
      rw [← hg, ofEmb_apply]
    | none =>
      cases hof : ofEmb g a with
      | none => rfl
      | some b =>
        have hg := ofEmb_eq_some hof
        have hb := Classical.choose_spec (maxMatch_onto f.2 hcard b)
        change f.1 (g b) = some b at hb
        rw [hg, hfa] at hb
        simp at hb
  right_inv g := by
    ext b
    exact (ofEmb_eq_some (Classical.choose_spec (maxMatch_onto (ofEmb_valid g) hcard b))).symm

/-- Number of maximal matchings: `max!/(max - min)!`. This is the per-vertex
pairing count `((deg v + |φ_v|)/2)! / |φ_v|!` of the coloured loop
representation. -/
theorem card_maxMatch (α β : Type*) [Fintype α] [Fintype β] :
    Nat.card {f : α → Option β // IsMaxMatch f} =
      (max (Fintype.card α) (Fintype.card β)).descFactorial
        (min (Fintype.card α) (Fintype.card β)) := by
  classical
  by_cases h : Fintype.card α ≤ Fintype.card β
  · rw [Nat.card_congr (maxMatchEquivLe h), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, max_eq_right h, min_eq_left h]
  · push_neg at h
    rw [Nat.card_congr (maxMatchEquivGt h), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, max_eq_left h.le, min_eq_right h.le]

/-- The vertex factor `1 / (max).descFactorial (min)` is the factor of (17),
`|φ|! / ((deg + |φ|)/2)!`, with `deg = in + out` and `φ = out - in`. -/
theorem vertexFactor_eq (i o : ℕ) :
    (1 : ℝ) / ((max i o).descFactorial (min i o) : ℝ) =
      ((Int.natAbs ((o : ℤ) - i)).factorial : ℝ) /
        ((i + o + Int.natAbs ((o : ℤ) - i)) / 2).factorial := by
  have h1 : (i + o + Int.natAbs ((o : ℤ) - i)) / 2 = max i o := by omega
  have h2 : Int.natAbs ((o : ℤ) - i) = max i o - min i o := by omega
  have hk : min i o ≤ max i o := min_le_max
  have hf := Nat.factorial_mul_descFactorial hk
  rw [h1, h2, ← hf]
  have hd : ((max i o).descFactorial (min i o) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have he : ((max i o - min i o).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

/-- Counting functions with prescribed fibre sizes: there are
`m! / ∏ (k a)!` of them (orbit–stabilizer for the permutations of `Fin m`). -/
theorem card_counts {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (k : X → ℕ)
    (hk : ∑ a, k a = m) :
    Nat.card {f : Fin m → X // ∀ a, Fintype.card {i // f i = a} = k a} *
      ∏ a, (k a).factorial = m.factorial := by
  have hcard : Fintype.card (Fin m) = Fintype.card (Σ a, Fin (k a)) := by
    simp [Fintype.card_sigma, hk]
  let e0 := Fintype.equivOfCardEq hcard
  let f0 : Fin m → X := fun i => (e0 i).1
  have hf0 (a : X) : Fintype.card {i // f0 i = a} = k a := by
    rw [Fintype.card_congr (e0.subtypeEquiv (p := fun i => f0 i = a)
      (q := fun s : (Σ a, Fin (k a)) => s.1 = a) fun i => Iff.rfl),
      Fintype.card_congr (Equiv.sigmaSubtype a), Fintype.card_fin]
  let F := {f : Fin m → X // ∀ a, Fintype.card {i // f i = a} = k a}
  let φ : Equiv.Perm (Fin m) → F := fun σ => ⟨f0 ∘ σ, fun a => by
    rw [← hf0 a]
    exact Fintype.card_congr (σ.subtypeEquiv fun i => Iff.rfl)⟩
  have hfib (f : F) : Nat.card {σ // φ σ = f} = ∏ a, (k a).factorial := by
    let e : ∀ c, {i // f.1 i = c} ≃ {i // f0 i = c} := fun c =>
      Fintype.equivOfCardEq ((f.2 c).trans (hf0 c).symm)
    let σ0 : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e
    have hσ0 (i : Fin m) : f0 (σ0 i) = f.1 i := Equiv.ofFiberEquiv_map e i
    have hiff (σ : Equiv.Perm (Fin m)) : φ σ = f ↔ f0 ∘ σ = f.1 := Subtype.ext_iff
    let E : {σ // φ σ = f} ≃ {g : Equiv.Perm (Fin m) // f0 ∘ g = f0} :=
      { toFun := fun σ => ⟨σ0.symm.trans σ.1, by
          funext i
          have h := congrFun ((hiff σ.1).mp σ.2) (σ0.symm i)
          simp only [Function.comp_apply, Equiv.trans_apply] at h ⊢
          rw [h, ← hσ0, Equiv.apply_symm_apply]⟩
        invFun := fun g => ⟨σ0.trans g.1, by
          rw [hiff]
          funext i
          have h := congrFun g.2 (σ0 i)
          simp only [Function.comp_apply, Equiv.trans_apply] at h ⊢
          rw [h, hσ0]⟩
        left_inv := fun σ => by
          apply Subtype.ext
          ext i
          simp
        right_inv := fun g => by
          apply Subtype.ext
          ext i
          simp }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
    exact Finset.prod_congr rfl fun a _ => by rw [hf0]
  have htot : Nat.card (Equiv.Perm (Fin m)) = ∑ f : F, Nat.card {σ // φ σ = f} := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm, Nat.card_sigma]
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at htot
  rw [htot, Finset.sum_congr rfl fun f _ => hfib f, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Nat.card_eq_fintype_card]

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- Labelled copies of the bonds of a multigraph `M : J → ℕ`. -/
abbrev Copy (J : Type*) (M : J → ℕ) := Σ e : J, Fin (M e)

/-- Orientation (`true`: from the first to the second end of the bond) and
colour (`true`: red) of every copy. -/
abbrev Colour (J : Type*) (M : J → ℕ) := Copy J M → Bool × Bool

/-- A coloured loop configuration: a colouring and a pairing `next`, which
names the copy that continues each copy at its head. -/
abbrev Config (J : Type*) (M : J → ℕ) := Colour J M × (Copy J M → Option (Copy J M))

variable (ends : J → V × V) {M : J → ℕ}

/-- Tail of an oriented copy; `ends e` lists the two ends of the bond `e`. -/
private def tail (col : Colour J M) (c : Copy J M) : V :=
  if (col c).1 then (ends c.1).1 else (ends c.1).2

/-- Head of an oriented copy. -/
private def head (col : Colour J M) (c : Copy J M) : V :=
  if (col c).1 then (ends c.1).2 else (ends c.1).1

/-- The pairing at `v`, as a partial map from copies entering `v` to copies
leaving `v`. -/
private def pairingAt (col : Colour J M) (nxt : Copy J M → Option (Copy J M)) (v : V)
    (c : {c : Copy J M // head ends col c = v}) : Option {c : Copy J M // tail ends col c = v} :=
  (nxt c.1).bind fun c' => if h : tail ends col c' = v then some ⟨c', h⟩ else none

/-- Validity: `next` continues each copy at its head, is not used at heads
outside `I`, and is a maximal matching at every vertex of `I`. -/
private def IsValid (I : Finset V) (col : Colour J M) (nxt : Copy J M → Option (Copy J M)) : Prop :=
  (∀ c c', nxt c = some c' → tail ends col c' = head ends col c) ∧
    (∀ c, head ends col c ∉ I → nxt c = none) ∧
    ∀ v ∈ I, IsMaxMatch (pairingAt ends col nxt v)

/-- Number of copies entering `v`. -/
private def inDeg (col : Colour J M) (v : V) : ℕ := Fintype.card {c : Copy J M // head ends col c = v}

/-- Number of copies leaving `v`. -/
private def outDeg (col : Colour J M) (v : V) : ℕ := Fintype.card {c : Copy J M // tail ends col c = v}

/-- The edge part of the weight (17). -/
private def edgeFactor (β : ℝ) (M : J → ℕ) : ℝ := ∏ e, (β / 2) ^ M e / ((M e).factorial : ℝ)

/-- The weight (17) of a coloured loop configuration, with pairings at the
vertices of `I`. -/
private def loopWeight (I : Finset V) (β : ℝ) (col : Colour J M) : ℝ :=
  (∏ v ∈ I, 1 / ((max (inDeg ends col v) (outDeg ends col v)).descFactorial
      (min (inDeg ends col v) (outDeg ends col v)) : ℝ)) * edgeFactor β M

/-- Number of copies of `e` with orientation and colour `a`. -/
private def cnt (col : Colour J M) (e : J) (a : Bool × Bool) : ℕ :=
  Fintype.card {i : Fin (M e) // col ⟨e, i⟩ = a}

/-- The red and the blue integer currents of a colouring. -/
private def cur (col : Colour J M) : (J × Bool → ℕ) × (J × Bool → ℕ) :=
  (fun j => cnt col j.1 (j.2, true), fun j => cnt col j.1 (j.2, false))

/-- The counts of a pair of currents, indexed like `cnt`. -/
private def pcnt (p : (J × Bool → ℕ) × (J × Bool → ℕ)) (e : J) (a : Bool × Bool) : ℕ :=
  if a.2 then p.1 (e, a.1) else p.2 (e, a.1)

/-- Weight of an integer current (`currentWeight` for `J = ↥s`). -/
private def weight (β : ℝ) (a : J × Bool → ℕ) : ℝ := ∏ j, (β / 2) ^ a j / ((a j).factorial : ℝ)

theorem cur_eq_iff (col : Colour J M) (p : (J × Bool → ℕ) × (J × Bool → ℕ)) :
    cur col = p ↔ ∀ e a, cnt col e a = pcnt p e a := by
  constructor
  · rintro rfl e ⟨d, r⟩
    cases r <;> rfl
  · intro h
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact h j.1 (j.2, true)
    · exact h j.1 (j.2, false)

theorem sum_cnt (col : Colour J M) (e : J) : ∑ a, cnt col e a = M e := by
  unfold cnt
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv _), Fintype.card_fin]

theorem sum_pcnt_cur (col : Colour J M) (e : J) : ∑ a, pcnt (cur col) e a = M e := by
  rw [← sum_cnt col e]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨d, r⟩ := a
  cases r <;> rfl

/-- The pairings of a coloured configuration are the families of local maximal
matchings at the vertices of `I`. -/
private def nxtOf (I : Finset V) (col : Colour J M)
    (F : ∀ v : ↥I, {f : {c : Copy J M // head ends col c = v.1} →
      Option {c : Copy J M // tail ends col c = v.1} // IsMaxMatch f})
    (c : Copy J M) : Option (Copy J M) :=
  if h : head ends col c ∈ I then ((F ⟨head ends col c, h⟩).1 ⟨c, rfl⟩).map Subtype.val
  else none

theorem pairingAt_nxtOf (I : Finset V) (col : Colour J M)
    (F : ∀ v : ↥I, {f : {c : Copy J M // head ends col c = v.1} →
      Option {c : Copy J M // tail ends col c = v.1} // IsMaxMatch f})
    (v : V) (hv : v ∈ I) :
    pairingAt ends col (nxtOf ends I col F) v = (F ⟨v, hv⟩).1 := by
  funext ⟨c, hc⟩
  subst hc
  simp only [pairingAt, nxtOf, dif_pos hv]
  cases (F ⟨head ends col c, hv⟩).1 ⟨c, rfl⟩ with
  | none => simp
  | some c' => simp [c'.2]

theorem nxtOf_valid (I : Finset V) (col : Colour J M)
    (F : ∀ v : ↥I, {f : {c : Copy J M // head ends col c = v.1} →
      Option {c : Copy J M // tail ends col c = v.1} // IsMaxMatch f}) :
    IsValid ends I col (nxtOf ends I col F) := by
  refine ⟨fun c c' h => ?_, fun c hc => by simp [nxtOf, hc], fun v hv => ?_⟩
  · unfold nxtOf at h
    split_ifs at h with hI
    revert h
    cases (F ⟨head ends col c, hI⟩).1 ⟨c, rfl⟩ with
    | none => simp
    | some d =>
      intro h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]
      exact d.2
  · rw [pairingAt_nxtOf ends I col F v hv]
    exact (F ⟨v, hv⟩).2

/-- Valid pairings ≃ families of local maximal matchings. -/
private def nxtEquiv (I : Finset V) (col : Colour J M) :
    {nxt : Copy J M → Option (Copy J M) // IsValid ends I col nxt} ≃
      ∀ v : ↥I, {f : {c : Copy J M // head ends col c = v.1} →
        Option {c : Copy J M // tail ends col c = v.1} // IsMaxMatch f} where
  toFun nxt v := ⟨pairingAt ends col nxt.1 v.1, nxt.2.2.2 v.1 v.2⟩
  invFun F := ⟨nxtOf ends I col F, nxtOf_valid ends I col F⟩
  left_inv nxt := by
    apply Subtype.ext
    funext c
    simp only [nxtOf]
    split_ifs with hI
    · simp only [pairingAt]
      cases hc : nxt.1 c with
      | none => simp
      | some c' => simp [nxt.2.1 c c' hc]
    · exact (nxt.2.2.1 c hI).symm
  right_inv F := by
    funext v
    apply Subtype.ext
    exact pairingAt_nxtOf ends I col F v.1 v.2

/-- Number of valid pairings: the product of the local counts
`((deg v + |φ_v|)/2)! / |φ_v|!` over `I`. -/
theorem card_valid (I : Finset V) (col : Colour J M) :
    Nat.card {nxt : Copy J M → Option (Copy J M) // IsValid ends I col nxt} =
      ∏ v ∈ I, (max (inDeg ends col v) (outDeg ends col v)).descFactorial
        (min (inDeg ends col v) (outDeg ends col v)) := by
  rw [Nat.card_congr (nxtEquiv ends I col), Nat.card_pi, ← Finset.prod_coe_sort I]
  exact Finset.prod_congr rfl fun v _ => card_maxMatch _ _

open Classical in
/-- Summing (17) over the valid pairings leaves the edge factor. -/
theorem sum_valid (I : Finset V) (β : ℝ) (col : Colour J M) :
    (∑ nxt : Copy J M → Option (Copy J M),
      if IsValid ends I col nxt then loopWeight ends I β col else 0) = edgeFactor β M := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter fun nxt => IsValid ends I col nxt).card : ℝ) =
      ∏ v ∈ I, ((max (inDeg ends col v) (outDeg ends col v)).descFactorial
        (min (inDeg ends col v) (outDeg ends col v)) : ℝ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_valid]
    push_cast
    rfl
  rw [hc, loopWeight, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro v _
  have : ((max (inDeg ends col v) (outDeg ends col v)).descFactorial
      (min (inDeg ends col v) (outDeg ends col v)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr min_le_max).ne'
  field_simp

/-- Colourings with prescribed currents, edge by edge. -/
theorem card_colour (p : (J × Bool → ℕ) × (J × Bool → ℕ)) :
    Nat.card {col : Colour J M // cur col = p} =
      ∏ e, Nat.card {g : Fin (M e) → Bool × Bool //
        ∀ a, Fintype.card {i // g i = a} = pcnt p e a} := by
  rw [← Nat.card_pi]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun col => cur_eq_iff col p).trans
    ((Equiv.subtypeEquiv (p := fun col : Colour J M => ∀ e a, cnt col e a = pcnt p e a)
      (q := fun G : ∀ e, Fin (M e) → Bool × Bool =>
        ∀ e a, Fintype.card {i // G e i = a} = pcnt p e a)
      (Equiv.piCurry fun e (_ : Fin (M e)) => Bool × Bool)
      fun col => Iff.rfl).trans (Equiv.subtypePiEquivPi
        (p := fun e (g : Fin (M e) → Bool × Bool) =>
          ∀ a, Fintype.card {i // g i = a} = pcnt p e a))))

theorem weight_pair (β : ℝ) (p : (J × Bool → ℕ) × (J × Bool → ℕ)) :
    weight β p.1 * weight β p.2 =
      ∏ e, ∏ a, (β / 2) ^ pcnt p e a / ((pcnt p e a).factorial : ℝ) := by
  simp only [weight, Fintype.prod_prod_type, Fintype.prod_bool, pcnt, if_true, if_false,
    Bool.false_eq_true]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  ring

open Classical in
/-- Identity (19) of van Engelenburg–Lis: the total weight (17) of the valid
coloured loop configurations with red current `r` and blue current `b` is
`w(r) w(b)`. -/
theorem loop_identity (I : Finset V) (β : ℝ) (p : (J × Bool → ℕ) × (J × Bool → ℕ))
    (hp : ∀ e, ∑ a, pcnt p e a = M e) :
    (∑ ω : Config J M, if cur ω.1 = p ∧ IsValid ends I ω.1 ω.2 then
      loopWeight ends I β ω.1 else 0) = weight β p.1 * weight β p.2 := by
  classical
  rw [Fintype.sum_prod_type]
  have hin (col : Colour J M) :
      (∑ nxt : Copy J M → Option (Copy J M), if cur col = p ∧ IsValid ends I col nxt then
        loopWeight ends I β col else 0) = if cur col = p then edgeFactor β M else 0 := by
    by_cases hc : cur col = p
    · simp only [hc, true_and, if_true]
      exact sum_valid ends I β col
    · simp [hc]
  simp only [hin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_colour, weight_pair, edgeFactor]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hce := card_counts (M e) (pcnt p e) (hp e)
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hp e]
  have hP : (∏ a, ((pcnt p e a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have hM : ((M e).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hce' : (Nat.card {g : Fin (M e) → Bool × Bool //
      ∀ a, Fintype.card {i // g i = a} = pcnt p e a} : ℝ) *
      ∏ a, ((pcnt p e a).factorial : ℝ) = (M e).factorial := by
    exact_mod_cast hce
  field_simp
  rw [← hce']
  ring

/-! ### Bridge from colourings to integer currents (checkpoint 3)

`cur col` is a pair of integer currents in the sense of `XYFourier`: for
`J = ↥s` the weight `weight β` is `XYFourier.currentWeight β`, and the
divergence of each colour is the copy count `colDiv` below. -/

/-- Divergence of the copies of colour `r` (red: `true`): leaving minus entering. -/
private def colDiv (col : Colour J M) (r : Bool) (v : V) : ℤ :=
  ∑ c, if (col c).2 = r then
    ((if tail ends col c = v then 1 else 0) - (if head ends col c = v then 1 else 0)) else 0

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem sum_comp_fibre {α X : Type*} [Fintype α] [Fintype X] [DecidableEq X]
    (g : α → X) (h : X → ℤ) :
    ∑ i, h (g i) = ∑ a, (Fintype.card {i // g i = a} : ℤ) * h a := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun i => h (g i))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, Fintype.card_subtype, nsmul_eq_mul]

theorem colDiv_total (col : Colour J M) (v : V) :
    colDiv ends col true v + colDiv ends col false v =
      (outDeg ends col v : ℤ) - inDeg ends col v := by
  simp only [colDiv, ← Finset.sum_add_distrib, outDeg, inDeg, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases (col c).2 <;> simp

theorem cur_support (col : Colour J M) (T : Finset J) :
    (∀ j : J × Bool, j.1 ∉ T → (cur col).1 j = 0) ↔ ∀ c, (col c).2 = true → c.1 ∈ T := by
  constructor
  · intro h c hc
    by_contra hT
    have h0 := h (c.1, (col c).1) hT
    simp only [cur, cnt, Fintype.card_eq_zero_iff] at h0
    exact h0.false ⟨c.2, Prod.ext rfl hc⟩
  · intro h j hj
    simp only [cur, cnt, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ => hj (h ⟨j.1, i⟩ (congrArg Prod.snd hi))⟩

omit [Fintype J] [DecidableEq J] in
/-- The divergence of each colour of a colouring is the integer-current
divergence `XYFourier.currentCharge` of its current. -/
theorem charge_colour {E : Type*} [DecidableEq E] {s : Finset E} (D : E → V → ℤ)
    (en : ↥s → V × V)
    (hD : ∀ e : ↥s, D e = fun v =>
      (if v = (en e).1 then 1 else 0) - (if v = (en e).2 then 1 else 0))
    {M : ↥s → ℕ} (col : Colour ↥s M) (r : Bool) :
    XYFourier.currentCharge D (fun j => cnt col j.1 (j.2, r)) = colDiv en col r := by
  funext v
  simp only [XYFourier.currentCharge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colDiv]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hfib := sum_comp_fibre (fun i : Fin (M e) => col ⟨e, i⟩)
    (fun a : Bool × Bool => if a.2 = r then
      ((if (if a.1 then (en e).1 else (en e).2) = v then 1 else 0) -
        (if (if a.1 then (en e).2 else (en e).1) = v then 1 else 0)) else 0)
  refine Eq.trans ?_ hfib.symm
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, XYFourier.orientedCharge, hD]
  change (cnt col e (true, r) : ℤ) * _ + (cnt col e (false, r) : ℤ) * _ =
    (cnt col e (true, true) : ℤ) * _ + (cnt col e (true, false) : ℤ) * _ +
      ((cnt col e (false, true) : ℤ) * _ + (cnt col e (false, false) : ℤ) * _)
  cases r <;> simp [eq_comm] <;> ring


/-! ### Path reversal and colour swap (checkpoint 4)

The switching of vEL Appendix A: follow the pairing from the unmatched copy
leaving `x` until it stops at a vertex outside `I`, reverse that path and swap
its colours. With pairings at every vertex of `I`, a configuration with total
divergence `δ_x` on `I` has exactly one unmatched copy leaving `x`
(`Src.start`), the path ends at a vertex `z ∉ I` (`Src.end_exists`), the
switched configuration is valid with the same weight (17), its red and blue
divergences become `δ_z − δ_x` and `δ_z − δ_y`, and switching is injective. -/

section Switching

open Classical

/-- The hypotheses on a configuration before switching: valid, with total
divergence `δ_x` on `I`. -/
structure Src (I : Finset V) (x : V) (col : Colour J M)
    (nxt : Copy J M → Option (Copy J M)) : Prop where
  valid : IsValid ends I col nxt
  mem : x ∈ I
  deg : ∀ v ∈ I, (outDeg ends col v : ℤ) - inDeg ends col v = if x = v then 1 else 0

variable {ends}

/-- `nxt` continues `a` by `b`. -/
private def Step (nxt : Copy J M → Option (Copy J M)) (a b : Copy J M) : Prop := nxt a = some b

/-- A copy leaving `x` that continues no copy. -/
private def IsStart (col : Colour J M) (nxt : Copy J M → Option (Copy J M)) (x : V)
    (c : Copy J M) : Prop :=
  tail ends col c = x ∧ ∀ d, nxt d ≠ some c

/-- The copies on the path from `x`. -/
private def OnPath (col : Colour J M) (nxt : Copy J M → Option (Copy J M)) (x : V)
    (c : Copy J M) : Prop :=
  ∃ c0, IsStart (ends := ends) col nxt x c0 ∧ Relation.ReflTransGen (Step nxt) c0 c

/-- The copy continued by `c`, if any. -/
private def prev (nxt : Copy J M → Option (Copy J M)) (c : Copy J M) : Option (Copy J M) :=
  if h : ∃ d, nxt d = some c then some h.choose else none

/-- Reverse the orientation and swap the colour. -/
private def flip (a : Bool × Bool) : Bool × Bool := (!a.1, !a.2)

/-- Path switching: reverse the path from `x` and swap its colours. -/
private def switch (x : V) (col : Colour J M) (nxt : Copy J M → Option (Copy J M)) : Config J M :=
  (fun c => if OnPath (ends := ends) col nxt x c then flip (col c) else col c,
   fun c => if OnPath (ends := ends) col nxt x c then prev nxt c else nxt c)

variable {I : Finset V} {x : V} {col : Colour J M} {nxt : Copy J M → Option (Copy J M)}

theorem tail_switch (c : Copy J M) :
    tail ends (switch (ends := ends) x col nxt).1 c =
      if OnPath (ends := ends) col nxt x c then head ends col c else tail ends col c := by
  by_cases hp : OnPath (ends := ends) col nxt x c <;>
    rcases hb : (col c).1 with _ | _ <;> simp [switch, tail, head, flip, hp, hb]

theorem head_switch (c : Copy J M) :
    head ends (switch (ends := ends) x col nxt).1 c =
      if OnPath (ends := ends) col nxt x c then tail ends col c else head ends col c := by
  by_cases hp : OnPath (ends := ends) col nxt x c <;>
    rcases hb : (col c).1 with _ | _ <;> simp [switch, tail, head, flip, hp, hb]

theorem red_switch (c : Copy J M) :
    ((switch (ends := ends) x col nxt).1 c).2 =
      if OnPath (ends := ends) col nxt x c then !(col c).2 else (col c).2 := by
  by_cases hp : OnPath (ends := ends) col nxt x c <;> simp [switch, flip, hp]

theorem nxt_switch (c : Copy J M) :
    (switch (ends := ends) x col nxt).2 c =
      if OnPath (ends := ends) col nxt x c then prev nxt c else nxt c := rfl

theorem pairingAt_some {v : V} {a : {c : Copy J M // head ends col c = v}}
    {b : {c : Copy J M // tail ends col c = v}} (hab : pairingAt ends col nxt v a = some b) :
    nxt a.1 = some b.1 := by
  unfold pairingAt at hab
  cases hn : nxt a.1 with
  | none => rw [hn] at hab; cases hab
  | some c' =>
    rw [hn] at hab
    dsimp only [Option.bind] at hab
    split_ifs at hab with ht
    cases hab
    rfl

theorem pairingAt_eq {v : V} (a : {c : Copy J M // head ends col c = v})
    (b : {c : Copy J M // tail ends col c = v}) (hn : nxt a.1 = some b.1) :
    pairingAt ends col nxt v a = some b := by
  unfold pairingAt
  rw [hn]
  dsimp only [Option.bind]
  rw [dif_pos b.2]

theorem nxt_inj (hV : IsValid ends I col nxt) {a b c : Copy J M} (ha : nxt a = some c)
    (hb : nxt b = some c) : a = b := by
  have hta := hV.1 a c ha
  have htb := hV.1 b c hb
  by_cases hI : head ends col a ∈ I
  · have hpa := pairingAt_eq (nxt := nxt) (⟨a, rfl⟩ : {d // head ends col d = head ends col a})
      ⟨c, hta⟩ ha
    have hpb := pairingAt_eq (nxt := nxt)
      (⟨b, htb.symm.trans hta⟩ : {d // head ends col d = head ends col a}) ⟨c, hta⟩ hb
    exact congrArg Subtype.val ((hV.2.2 _ hI).1 _ _ _ hpa hpb)
  · rw [hV.2.1 a hI] at ha
    cases ha

theorem prev_eq_some (hV : IsValid ends I col nxt) {c d : Copy J M} :
    prev nxt c = some d ↔ nxt d = some c := by
  unfold prev
  split_ifs with h
  · constructor
    · intro hd
      rw [← Option.some_injective _ hd]
      exact h.choose_spec
    · intro hd
      exact congrArg some (nxt_inj hV h.choose_spec hd)
  · constructor
    · intro hd
      cases hd
    · intro hd
      exact absurd ⟨d, hd⟩ h

theorem prev_eq_none {c : Copy J M} : prev nxt c = none ↔ ∀ d, nxt d ≠ some c := by
  unfold prev
  split_ifs with h
  · constructor
    · intro hc
      cases hc
    · intro hall
      exact absurd h.choose_spec (hall _)
  · exact ⟨fun _ d hd => h ⟨d, hd⟩, fun _ => rfl⟩

namespace Src

variable (h : Src ends I x col nxt)
include h

theorem matched {c : Copy J M} (hc : head ends col c ∈ I) : ∃ c', nxt c = some c' := by
  have hd := h.deg _ hc
  have hle : Fintype.card {d : Copy J M // head ends col d = head ends col c} ≤
      Fintype.card {d : Copy J M // tail ends col d = head ends col c} := by
    have h2 : (0 : ℤ) ≤ (outDeg ends col (head ends col c) : ℤ) -
        inDeg ends col (head ends col c) := by
      rw [hd]
      split_ifs <;> norm_num
    unfold outDeg inDeg at h2
    omega
  obtain ⟨b, hb⟩ := maxMatch_total (h.valid.2.2 _ hc) hle ⟨c, rfl⟩
  exact ⟨b.1, pairingAt_some hb⟩

theorem start_unique :
    ∃ s, IsStart (ends := ends) col nxt x s ∧ ∀ c, IsStart (ends := ends) col nxt x c → c = s := by
  have hm : ∀ a : {d : Copy J M // head ends col d = x}, ∃ c', nxt a.1 = some c' :=
    fun a => h.matched (by rw [a.2]; exact h.mem)
  choose g hg using hm
  let G : {d : Copy J M // head ends col d = x} → {d : Copy J M // tail ends col d = x} :=
    fun a => ⟨g a, (h.valid.1 _ _ (hg a)).trans a.2⟩
  have hGinj : Function.Injective G := by
    intro a b hab
    have he : g a = g b := congrArg Subtype.val hab
    exact Subtype.ext (nxt_inj h.valid (hg a) ((hg b).trans (congrArg some he.symm)))
  have hcard : Fintype.card {d : Copy J M // tail ends col d = x} =
      Fintype.card {d : Copy J M // head ends col d = x} + 1 := by
    have hd := h.deg x h.mem
    rw [if_pos rfl] at hd
    unfold outDeg inDeg at hd
    omega
  let img := Finset.univ.image G
  have hdiff : (Finset.univ \ img).card = 1 := by
    rw [Finset.card_univ_sdiff, Finset.card_image_of_injective _ hGinj, Finset.card_univ, hcard]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdiff
  have hstart : ∀ c, IsStart (ends := ends) col nxt x c ↔
      ∃ ht : tail ends col c = x, (⟨c, ht⟩ : {d : Copy J M // tail ends col d = x}) ∉ img := by
    intro c
    constructor
    · rintro ⟨ht, hn⟩
      refine ⟨ht, fun hm => ?_⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      exact hn a.1 ((hg a).trans (congrArg some (congrArg Subtype.val ha)))
    · rintro ⟨ht, hn⟩
      refine ⟨ht, fun d hd => hn ?_⟩
      have hdx : head ends col d = x := (h.valid.1 d c hd).symm.trans ht
      refine Finset.mem_image.mpr ⟨⟨d, hdx⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      exact Option.some_injective _ ((hg ⟨d, hdx⟩).symm.trans hd)
  refine ⟨u.1, (hstart u.1).mpr ⟨u.2, ?_⟩, fun c hc => ?_⟩
  · have hmem : u ∈ Finset.univ \ img := by
      rw [hu]
      exact Finset.mem_singleton_self u
    exact (Finset.mem_sdiff.mp hmem).2
  · obtain ⟨ht, hn⟩ := (hstart c).mp hc
    have hmem : (⟨c, ht⟩ : {d : Copy J M // tail ends col d = x}) ∈ Finset.univ \ img :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
    rw [hu] at hmem
    exact congrArg Subtype.val (Finset.mem_singleton.mp hmem)

omit h in
/-- The unmatched copy leaving `x`. -/
private noncomputable def start (h : Src ends I x col nxt) : Copy J M := h.start_unique.choose

theorem start_spec : IsStart (ends := ends) col nxt x h.start := h.start_unique.choose_spec.1

theorem start_uniq {c : Copy J M} (hc : IsStart (ends := ends) col nxt x c) : c = h.start :=
  h.start_unique.choose_spec.2 c hc

theorem onPath_iff (c : Copy J M) :
    OnPath (ends := ends) col nxt x c ↔ Relation.ReflTransGen (Step nxt) h.start c := by
  constructor
  · rintro ⟨c0, h0, hr⟩
    rw [h.start_uniq h0] at hr
    exact hr
  · intro hr
    exact ⟨h.start, h.start_spec, hr⟩

theorem start_onPath : OnPath (ends := ends) col nxt x h.start :=
  (h.onPath_iff _).mpr Relation.ReflTransGen.refl

theorem path_succ {c c' : Copy J M} (hc : OnPath (ends := ends) col nxt x c)
    (hn : nxt c = some c') : OnPath (ends := ends) col nxt x c' :=
  (h.onPath_iff _).mpr (((h.onPath_iff _).mp hc).tail hn)

theorem path_pred {c : Copy J M} (hc : OnPath (ends := ends) col nxt x c) (hs : c ≠ h.start) :
    ∃ d, OnPath (ends := ends) col nxt x d ∧ nxt d = some c := by
  rcases Relation.ReflTransGen.cases_tail ((h.onPath_iff _).mp hc) with heq | ⟨d, hd, hdc⟩
  · exact absurd heq hs
  · exact ⟨d, (h.onPath_iff _).mpr hd, hdc⟩

theorem path_tail_mem {c : Copy J M} (hc : OnPath (ends := ends) col nxt x c) :
    tail ends col c ∈ I := by
  by_cases hs : c = h.start
  · rw [hs, h.start_spec.1]
    exact h.mem
  · obtain ⟨d, _, hdc⟩ := h.path_pred hc hs
    rw [h.valid.1 d c hdc]
    by_contra hI
    rw [h.valid.2.1 d hI] at hdc
    cases hdc

theorem off_succ {c c' : Copy J M} (hc : ¬OnPath (ends := ends) col nxt x c)
    (hn : nxt c = some c') : ¬OnPath (ends := ends) col nxt x c' := by
  intro hc'
  have hne : c' ≠ h.start := fun heq => h.start_spec.2 c (heq ▸ hn)
  obtain ⟨d, hd, hdn⟩ := h.path_pred hc' hne
  rw [nxt_inj h.valid hdn hn] at hd
  exact hc hd

theorem end_exists : ∃ e, OnPath (ends := ends) col nxt x e ∧ nxt e = none := by
  by_contra hne
  push_neg at hne
  have hsome : ∀ c : {c // OnPath (ends := ends) col nxt x c}, ∃ c', nxt c.1 = some c' :=
    fun c => Option.ne_none_iff_exists'.mp (hne c.1 c.2)
  choose f hf using hsome
  let F : {c // OnPath (ends := ends) col nxt x c} → {c // OnPath (ends := ends) col nxt x c} :=
    fun c => ⟨f c, h.path_succ c.2 (hf c)⟩
  have hFinj : Function.Injective F := by
    intro a b hab
    have he : f a = f b := congrArg Subtype.val hab
    exact Subtype.ext (nxt_inj h.valid (hf a) ((hf b).trans (congrArg some he.symm)))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hFinj ⟨h.start, h.start_onPath⟩
  exact h.start_spec.2 a.1 ((hf a).trans (congrArg some (congrArg Subtype.val ha)))

theorem end_unique {e e' : Copy J M} (he : OnPath (ends := ends) col nxt x e) (hne : nxt e = none)
    (he' : OnPath (ends := ends) col nxt x e') (hne' : nxt e' = none) : e = e' := by
  have hU : Relator.RightUnique (Step nxt) := fun a b c hab hac =>
    Option.some_injective _ (hab.symm.trans hac)
  rcases Relation.ReflTransGen.total_of_right_unique hU ((h.onPath_iff _).mp he)
    ((h.onPath_iff _).mp he') with hr | hr
  · rcases hr.cases_head with heq | ⟨c, hc, _⟩
    · exact heq
    · rw [Step, hne] at hc
      cases hc
  · rcases hr.cases_head with heq | ⟨c, hc, _⟩
    · exact heq.symm
    · rw [Step, hne'] at hc
      cases hc

theorem end_head {e : Copy J M} (he : OnPath (ends := ends) col nxt x e) (hne : nxt e = none) :
    head ends col e ∉ I := by
  intro hI
  obtain ⟨c', hc'⟩ := h.matched hI
  rw [hne] at hc'
  cases hc'

theorem path_sum {e : Copy J M} (he : OnPath (ends := ends) col nxt x e) (hne : nxt e = none)
    (v : V) :
    ∑ c ∈ Finset.univ.filter (OnPath (ends := ends) col nxt x),
      ((if tail ends col c = v then 1 else 0) - (if head ends col c = v then 1 else 0) : ℤ) =
      (if x = v then 1 else 0) - (if head ends col e = v then 1 else 0) := by
  set P := Finset.univ.filter (OnPath (ends := ends) col nxt x)
  have hsP : h.start ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.start_onPath⟩
  have heP : e ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hsucc : ∀ d ∈ P.erase e, ∃ c', nxt d = some c' := by
    intro d hd
    obtain ⟨hde, hdP⟩ := Finset.mem_erase.mp hd
    exact Option.ne_none_iff_exists'.mp
      (fun hn => hde (h.end_unique (Finset.mem_filter.mp hdP).2 hn he hne))
  have hbij : ∑ d ∈ P.erase e, (if head ends col d = v then (1 : ℤ) else 0) =
      ∑ c ∈ P.erase h.start, (if tail ends col c = v then (1 : ℤ) else 0) := by
    refine Finset.sum_nbij (fun d => (nxt d).getD d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨c', hc'⟩ := hsucc d hd
      have hdon := (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2
      simp only [hc', Option.getD_some]
      exact Finset.mem_erase.mpr ⟨fun hcs => h.start_spec.2 d (hcs ▸ hc'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.path_succ hdon hc'⟩⟩
    · intro d1 hd1 d2 hd2 heq
      obtain ⟨c1, hc1⟩ := hsucc d1 (Finset.mem_coe.mp hd1)
      obtain ⟨c2, hc2⟩ := hsucc d2 (Finset.mem_coe.mp hd2)
      simp only [hc1, hc2, Option.getD_some] at heq
      exact nxt_inj h.valid hc1 (heq ▸ hc2)
    · intro c hc
      obtain ⟨hcs, hcP⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hc)
      obtain ⟨d, hdon, hd⟩ := h.path_pred (Finset.mem_filter.mp hcP).2 hcs
      refine ⟨d, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hde => ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdon⟩⟩), ?_⟩
      · rw [hde, hne] at hd
        cases hd
      · simp [hd]
    · intro d hd
      obtain ⟨c', hc'⟩ := hsucc d hd
      simp only [hc', Option.getD_some, h.valid.1 d c' hc']
  rw [Finset.sum_sub_distrib,
    ← Finset.add_sum_erase P (fun c => if tail ends col c = v then (1 : ℤ) else 0) hsP,
    ← Finset.add_sum_erase P (fun c => if head ends col c = v then (1 : ℤ) else 0) heP,
    ← hbij, h.start_spec.1]
  ring

theorem inDeg_switch {e : Copy J M} (he : OnPath (ends := ends) col nxt x e)
    (hne : nxt e = none) (v : V) :
    (inDeg ends (switch (ends := ends) x col nxt).1 v : ℤ) =
      inDeg ends col v + ((if x = v then 1 else 0) - (if head ends col e = v then 1 else 0)) := by
  rw [← h.path_sum he hne v, Finset.sum_filter]
  simp only [inDeg, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [head_switch]
  by_cases hp : OnPath (ends := ends) col nxt x c
  · simp only [hp, if_true]
    ring
  · simp only [hp, if_false, add_zero]

theorem outDeg_switch {e : Copy J M} (he : OnPath (ends := ends) col nxt x e)
    (hne : nxt e = none) (v : V) :
    (outDeg ends (switch (ends := ends) x col nxt).1 v : ℤ) =
      outDeg ends col v - ((if x = v then 1 else 0) - (if head ends col e = v then 1 else 0)) := by
  rw [← h.path_sum he hne v, Finset.sum_filter]
  simp only [outDeg, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tail_switch]
  by_cases hp : OnPath (ends := ends) col nxt x c
  · simp only [hp, if_true]
    ring
  · simp only [hp, if_false, sub_zero]

theorem degs_switch {v : V} (hv : v ∈ I) :
    max (inDeg ends (switch (ends := ends) x col nxt).1 v)
        (outDeg ends (switch (ends := ends) x col nxt).1 v) =
      max (inDeg ends col v) (outDeg ends col v) ∧
    min (inDeg ends (switch (ends := ends) x col nxt).1 v)
        (outDeg ends (switch (ends := ends) x col nxt).1 v) =
      min (inDeg ends col v) (outDeg ends col v) := by
  obtain ⟨e, he, hne⟩ := h.end_exists
  have hev : head ends col e ≠ v := fun hh => h.end_head he hne (by rw [hh]; exact hv)
  have hin := h.inDeg_switch he hne v
  have hout := h.outDeg_switch he hne v
  have hd := h.deg v hv
  rw [if_neg hev] at hin hout
  generalize inDeg ends (switch (ends := ends) x col nxt).1 v = a at hin ⊢
  generalize outDeg ends (switch (ends := ends) x col nxt).1 v = b at hout ⊢
  generalize inDeg ends col v = c at hin hout hd ⊢
  generalize outDeg ends col v = d at hin hout hd ⊢
  by_cases hxv : x = v
  · rw [if_pos hxv] at hin hout hd
    have e1 : a = d := by omega
    have e2 : b = c := by omega
    rw [e1, e2]
    exact ⟨max_comm d c, min_comm d c⟩
  · rw [if_neg hxv] at hin hout
    have e1 : a = c := by omega
    have e2 : b = d := by omega
    rw [e1, e2]
    exact ⟨rfl, rfl⟩

/-- Switching preserves the weight (17). -/
theorem weight_switch (β : ℝ) :
    loopWeight ends I β (switch (ends := ends) x col nxt).1 = loopWeight ends I β col := by
  unfold loopWeight
  rw [Finset.prod_congr rfl fun v hv => by rw [(h.degs_switch hv).1, (h.degs_switch hv).2]]

/-- Switching moves `δ_x − δ_z` out of each colour. -/
theorem colDiv_switch {e : Copy J M} (he : OnPath (ends := ends) col nxt x e)
    (hne : nxt e = none) (r : Bool) (v : V) :
    colDiv ends (switch (ends := ends) x col nxt).1 r v =
      colDiv ends col r v - ((if x = v then 1 else 0) - (if head ends col e = v then 1 else 0)) := by
  rw [← h.path_sum he hne v, Finset.sum_filter]
  unfold colDiv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tail_switch, head_switch, red_switch]
  by_cases hp : OnPath (ends := ends) col nxt x c
  · simp only [hp, if_true]
    cases hcr : (col c).2 <;> cases r <;> simp <;> ring
  · simp only [hp, if_false, sub_zero]

theorem prev_onPath {c d : Copy J M} (hc : OnPath (ends := ends) col nxt x c)
    (hp : prev nxt c = some d) : OnPath (ends := ends) col nxt x d ∧ nxt d = some c := by
  have hn := (prev_eq_some h.valid).mp hp
  refine ⟨?_, hn⟩
  by_contra hd
  exact h.off_succ hd hn hc

/-- The switched configuration is valid. -/
theorem valid_switch :
    IsValid ends I (switch (ends := ends) x col nxt).1 (switch (ends := ends) x col nxt).2 := by
  have h1 : ∀ c c', (switch (ends := ends) x col nxt).2 c = some c' →
      tail ends (switch (ends := ends) x col nxt).1 c' =
        head ends (switch (ends := ends) x col nxt).1 c := by
    intro c c' hcc
    rw [nxt_switch] at hcc
    rw [tail_switch, head_switch]
    by_cases hc : OnPath (ends := ends) col nxt x c
    · rw [if_pos hc] at hcc ⊢
      obtain ⟨hd, hn⟩ := h.prev_onPath hc hcc
      rw [if_pos hd]
      exact (h.valid.1 _ _ hn).symm
    · rw [if_neg hc] at hcc ⊢
      rw [if_neg (h.off_succ hc hcc)]
      exact h.valid.1 _ _ hcc
  have hinj : ∀ a b c, (switch (ends := ends) x col nxt).2 a = some c →
      (switch (ends := ends) x col nxt).2 b = some c → a = b := by
    intro a b c ha hb
    rw [nxt_switch] at ha hb
    by_cases hpa : OnPath (ends := ends) col nxt x a <;>
      by_cases hpb : OnPath (ends := ends) col nxt x b
    · rw [if_pos hpa] at ha
      rw [if_pos hpb] at hb
      have na := (prev_eq_some h.valid).mp ha
      have nb := (prev_eq_some h.valid).mp hb
      exact Option.some_injective _ (na.symm.trans nb)
    · rw [if_pos hpa] at ha
      rw [if_neg hpb] at hb
      exact absurd (h.prev_onPath hpa ha).1 (h.off_succ hpb hb)
    · rw [if_neg hpa] at ha
      rw [if_pos hpb] at hb
      exact absurd (h.prev_onPath hpb hb).1 (h.off_succ hpa ha)
    · rw [if_neg hpa] at ha
      rw [if_neg hpb] at hb
      exact nxt_inj h.valid ha hb
  refine ⟨h1, fun c hc => ?_, fun v hv => ⟨fun a1 a2 b hb1 hb2 =>
    Subtype.ext (hinj _ _ _ (pairingAt_some hb1) (pairingAt_some hb2)), ?_⟩⟩
  · rw [head_switch] at hc
    rw [nxt_switch]
    by_cases hp : OnPath (ends := ends) col nxt x c
    · rw [if_pos hp] at hc
      exact absurd (h.path_tail_mem hp) hc
    · rw [if_neg hp] at hc ⊢
      exact h.valid.2.1 c hc
  · by_cases hxv : x = v
    · subst hxv
      right
      intro b
      have hsome : ∃ a, (switch (ends := ends) x col nxt).2 a = some b.1 := by
        have hb := b.2
        rw [tail_switch] at hb
        by_cases hp : OnPath (ends := ends) col nxt x b.1
        · rw [if_pos hp] at hb
          obtain ⟨c, hc⟩ := h.matched (by rw [hb]; exact h.mem)
          refine ⟨c, ?_⟩
          rw [nxt_switch, if_pos (h.path_succ hp hc)]
          exact (prev_eq_some h.valid).mpr hc
        · rw [if_neg hp] at hb
          have hpred : ∃ d, nxt d = some b.1 := by
            by_contra hnone
            push_neg at hnone
            rw [h.start_uniq ⟨hb, hnone⟩] at hp
            exact hp h.start_onPath
          obtain ⟨d, hd⟩ := hpred
          have hdoff : ¬OnPath (ends := ends) col nxt x d := fun hdon => hp (h.path_succ hdon hd)
          exact ⟨d, by rw [nxt_switch, if_neg hdoff]; exact hd⟩
      obtain ⟨a, ha⟩ := hsome
      exact ⟨⟨a, (h1 a b.1 ha).symm.trans b.2⟩, pairingAt_eq _ b ha⟩
    · left
      intro a
      have hsome : ∃ c', (switch (ends := ends) x col nxt).2 a.1 = some c' := by
        have ha := a.2
        rw [head_switch] at ha
        rw [nxt_switch]
        by_cases hp : OnPath (ends := ends) col nxt x a.1
        · rw [if_pos hp] at ha ⊢
          have hs : a.1 ≠ h.start := by
            intro heq
            rw [heq, h.start_spec.1] at ha
            exact hxv ha
          obtain ⟨d, _, hd⟩ := h.path_pred hp hs
          exact ⟨d, (prev_eq_some h.valid).mpr hd⟩
        · rw [if_neg hp] at ha ⊢
          exact h.matched (by rw [ha]; exact hv)
      obtain ⟨c', hc'⟩ := hsome
      exact ⟨⟨c', (h1 a.1 c' hc').trans a.2⟩, pairingAt_eq a _ hc'⟩

theorem red_switch_mem (T : Finset J)
    (hT : ∀ e, (ends e).1 ∈ I ∨ (ends e).2 ∈ I → e ∈ T)
    (hred : ∀ c, (col c).2 = true → c.1 ∈ T) :
    ∀ c, ((switch (ends := ends) x col nxt).1 c).2 = true → c.1 ∈ T := by
  intro c hc
  rw [red_switch] at hc
  by_cases hp : OnPath (ends := ends) col nxt x c
  · have ht := h.path_tail_mem hp
    apply hT
    unfold tail at ht
    split_ifs at ht
    · exact Or.inl ht
    · exact Or.inr ht
  · rw [if_neg hp] at hc
    exact hred c hc

theorem end_mem (T : Finset J) (Bs : Finset V)
    (hT : ∀ e, (ends e).1 ∈ I ∨ (ends e).2 ∈ I → e ∈ T)
    (hB : ∀ e ∈ T, (ends e).1 ∈ I ∪ Bs ∧ (ends e).2 ∈ I ∪ Bs)
    {e : Copy J M} (he : OnPath (ends := ends) col nxt x e) (hne : nxt e = none) :
    head ends col e ∈ Bs := by
  have ht := h.path_tail_mem he
  have hhe := h.end_head he hne
  have hT' : e.1 ∈ T := by
    apply hT
    unfold tail at ht
    split_ifs at ht
    · exact Or.inl ht
    · exact Or.inr ht
  obtain ⟨h1, h2⟩ := hB e.1 hT'
  unfold head at hhe ⊢
  split_ifs at hhe ⊢
  · exact (Finset.mem_union.mp h2).resolve_left hhe
  · exact (Finset.mem_union.mp h1).resolve_left hhe

theorem start_char (c : Copy J M) :
    (head ends (switch (ends := ends) x col nxt).1 c = x ∧
      (switch (ends := ends) x col nxt).2 c = none) ↔ c = h.start := by
  constructor
  · rintro ⟨hh, hn⟩
    rw [head_switch] at hh
    rw [nxt_switch] at hn
    by_cases hp : OnPath (ends := ends) col nxt x c
    · rw [if_pos hp] at hh hn
      exact h.start_uniq ⟨hh, prev_eq_none.mp hn⟩
    · rw [if_neg hp] at hh hn
      obtain ⟨c', hc'⟩ := h.matched (by rw [hh]; exact h.mem)
      rw [hn] at hc'
      cases hc'
  · rintro rfl
    rw [head_switch, nxt_switch, if_pos h.start_onPath, if_pos h.start_onPath]
    exact ⟨h.start_spec.1, prev_eq_none.mpr h.start_spec.2⟩

theorem onPath_char (c : Copy J M) :
    OnPath (ends := ends) col nxt x c ↔ Relation.ReflTransGen
      (fun a b => (switch (ends := ends) x col nxt).2 b = some a) h.start c := by
  rw [h.onPath_iff]
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hab hstep ih =>
      refine ih.tail ?_
      have hb : OnPath (ends := ends) col nxt x b := (h.onPath_iff _).mpr (hab.tail hstep)
      rw [nxt_switch, if_pos hb]
      exact (prev_eq_some h.valid).mpr hstep
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hab hq ih =>
      have ha : OnPath (ends := ends) col nxt x a := (h.onPath_iff _).mpr ih
      rw [nxt_switch] at hq
      by_cases hb : OnPath (ends := ends) col nxt x b
      · rw [if_pos hb] at hq
        exact ih.tail ((prev_eq_some h.valid).mp hq)
      · rw [if_neg hb] at hq
        exact absurd ha (h.off_succ hb hq)

theorem nxt_char {c : Copy J M} (hc : OnPath (ends := ends) col nxt x c) (d : Copy J M) :
    nxt c = some d ↔ (switch (ends := ends) x col nxt).2 d = some c := by
  rw [nxt_switch]
  constructor
  · intro hn
    rw [if_pos (h.path_succ hc hn)]
    exact (prev_eq_some h.valid).mpr hn
  · intro hq
    by_cases hd : OnPath (ends := ends) col nxt x d
    · rw [if_pos hd] at hq
      exact (prev_eq_some h.valid).mp hq
    · rw [if_neg hd] at hq
      exact absurd hc (h.off_succ hd hq)

end Src

theorem flip_flip (a : Bool × Bool) : flip (flip a) = a := by
  simp [flip]

/-- Path switching is injective on the configurations it acts on. -/
theorem switch_injective {col₁ col₂ : Colour J M} {nxt₁ nxt₂ : Copy J M → Option (Copy J M)}
    (h₁ : Src ends I x col₁ nxt₁) (h₂ : Src ends I x col₂ nxt₂)
    (heq : switch (ends := ends) x col₁ nxt₁ = switch (ends := ends) x col₂ nxt₂) :
    col₁ = col₂ ∧ nxt₁ = nxt₂ := by
  have hs : h₁.start = h₂.start := by
    have := (h₁.start_char h₁.start).mpr rfl
    rw [heq] at this
    exact (h₂.start_char _).mp this
  have hP (c : Copy J M) :
      OnPath (ends := ends) col₁ nxt₁ x c ↔ OnPath (ends := ends) col₂ nxt₂ x c := by
    rw [h₁.onPath_char, h₂.onPath_char, heq, hs]
  have hcol := congrArg Prod.fst heq
  have hnxt := congrArg Prod.snd heq
  constructor
  · funext c
    have hc := congrFun hcol c
    simp only [switch] at hc
    by_cases hp : OnPath (ends := ends) col₁ nxt₁ x c
    · rw [if_pos hp, if_pos ((hP c).mp hp)] at hc
      rw [← flip_flip (col₁ c), hc, flip_flip]
    · rw [if_neg hp, if_neg (fun h' => hp ((hP c).mpr h'))] at hc
      exact hc
  · funext c
    by_cases hp : OnPath (ends := ends) col₁ nxt₁ x c
    · apply Option.ext
      intro d
      rw [h₁.nxt_char hp d, h₂.nxt_char ((hP c).mp hp) d, heq]
    · have hc := congrFun hnxt c
      simp only [switch] at hc
      rw [if_neg hp, if_neg (fun h' => hp ((hP c).mpr h'))] at hc
      exact hc

/-- `δ_a − δ_b`. -/
private def dirac (a b : V) (v : V) : ℤ := (if a = v then 1 else 0) - (if b = v then 1 else 0)

/-- Configurations before switching: valid, red current divergence-free and
on `T`, blue current from `x` to `y`. -/
private def SrcCfg (I : Finset V) (T : Finset J) (x y : V) (ω : Config J M) : Prop :=
  IsValid ends I ω.1 ω.2 ∧ colDiv ends ω.1 true = 0 ∧ colDiv ends ω.1 false = dirac x y ∧
    ∀ c, (ω.1 c).2 = true → c.1 ∈ T

/-- Configurations after switching at `z`: red current from `z` to `x` on `T`,
blue current from `z` to `y`. -/
private def TgtCfg (I : Finset V) (T : Finset J) (x y z : V) (ω : Config J M) : Prop :=
  IsValid ends I ω.1 ω.2 ∧ colDiv ends ω.1 true = dirac z x ∧
    colDiv ends ω.1 false = dirac z y ∧ ∀ c, (ω.1 c).2 = true → c.1 ∈ T

theorem src_of_cfg {T : Finset J} {y : V} (hx : x ∈ I) (hy : y ∉ I) {ω : Config J M}
    (hω : SrcCfg (ends := ends) I T x y ω) : Src ends I x ω.1 ω.2 := by
  refine ⟨hω.1, hx, fun v hv => ?_⟩
  rw [← colDiv_total, hω.2.1, hω.2.2.1]
  have hyv : y ≠ v := fun h' => hy (by rw [h']; exact hv)
  simp [dirac, hyv]

theorem loopWeight_nonneg {I : Finset V} {β : ℝ} (hβ : 0 ≤ β) (col : Colour J M) :
    0 ≤ loopWeight ends I β col := by
  unfold loopWeight edgeFactor
  refine mul_nonneg (Finset.prod_nonneg fun v _ => by positivity)
    (Finset.prod_nonneg fun e _ => div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))

/-- Per multigraph, the switching inequality: the configurations of
`Z_H · Z_G⟨σ_x σ̄_y⟩` inject, weight-preservingly, into those of
`Σ_{z ∈ Bs} Z_H⟨σ_z σ̄_x⟩ Z_G⟨σ_z σ̄_y⟩`. -/
theorem switch_le (I Bs : Finset V) (T : Finset J)
    (hT : ∀ e, (ends e).1 ∈ I ∨ (ends e).2 ∈ I → e ∈ T)
    (hB : ∀ e ∈ T, (ends e).1 ∈ I ∪ Bs ∧ (ends e).2 ∈ I ∪ Bs)
    (hBI : ∀ z ∈ Bs, z ∉ I) {x y : V} (hx : x ∈ I) (hy : y ∉ I) {β : ℝ} (hβ : 0 ≤ β) :
    (∑ ω : Config J M, if SrcCfg (ends := ends) I T x y ω then loopWeight ends I β ω.1 else 0) ≤
      ∑ z ∈ Bs, ∑ ω : Config J M,
        if TgtCfg (ends := ends) I T x y z ω then loopWeight ends I β ω.1 else 0 := by
  let sw : Config J M → Config J M := fun ω => switch (ends := ends) x ω.1 ω.2
  have hone (ω : Config J M) (hω : SrcCfg (ends := ends) I T x y ω) :
      (∑ z ∈ Bs, if TgtCfg (ends := ends) I T x y z (sw ω) then
        loopWeight ends I β (sw ω).1 else 0) = loopWeight ends I β ω.1 := by
    have h := src_of_cfg hx hy hω
    obtain ⟨e, he, hne⟩ := h.end_exists
    have hz := h.end_mem T Bs hT hB he hne
    have htgt : TgtCfg (ends := ends) I T x y (head ends ω.1 e) (sw ω) := by
      refine ⟨h.valid_switch, funext fun v => ?_, funext fun v => ?_,
        h.red_switch_mem T hT hω.2.2.2⟩
      · rw [h.colDiv_switch he hne, hω.2.1]
        simp only [dirac, Pi.zero_apply]
        ring
      · rw [h.colDiv_switch he hne, hω.2.2.1]
        simp only [dirac]
        ring
    rw [Finset.sum_eq_single_of_mem _ hz, if_pos htgt, h.weight_switch]
    intro z hzB hzne
    rw [if_neg]
    intro ht
    apply hzne
    have h1 := congrFun ht.2.1 z
    have h2 := congrFun htgt.2.1 z
    have hxz : x ≠ z := fun h' => hBI z hzB (by rw [← h']; exact hx)
    simp only [dirac, if_true, if_neg hxz] at h1 h2
    rw [h1] at h2
    by_contra hne'
    rw [if_neg (fun h' => hne' h'.symm)] at h2
    norm_num at h2
  calc (∑ ω : Config J M, if SrcCfg (ends := ends) I T x y ω then loopWeight ends I β ω.1 else 0)
      = ∑ ω : Config J M, ∑ z ∈ Bs, if SrcCfg (ends := ends) I T x y ω ∧
          TgtCfg (ends := ends) I T x y z (sw ω) then loopWeight ends I β (sw ω).1 else 0 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : SrcCfg (ends := ends) I T x y ω
        · rw [if_pos hω, ← hone ω hω]
          simp only [hω, true_and]
        · simp [hω]
    _ = ∑ z ∈ Bs, ∑ ω : Config J M, if SrcCfg (ends := ends) I T x y ω ∧
          TgtCfg (ends := ends) I T x y z (sw ω) then loopWeight ends I β (sw ω).1 else 0 :=
        Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        rw [← Finset.sum_image (g := sw) (f := fun ω => loopWeight ends I β ω.1)]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => loopWeight_nonneg hβ _
          intro ω' hω'
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hω'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.2⟩
        · intro ω₁ h₁ ω₂ h₂ heq
          have s₁ := src_of_cfg hx hy (Finset.mem_filter.mp h₁).2.1
          have s₂ := src_of_cfg hx hy (Finset.mem_filter.mp h₂).2.1
          obtain ⟨hc, hn⟩ := switch_injective s₁ s₂ heq
          exact Prod.ext hc hn

end Switching


/-! ### From integer currents to loop configurations (checkpoint 5) -/

section Assembly

open Classical

/-- Total number of copies of each bond carried by a pair of currents. -/
private def mult (p : (J × Bool → ℕ) × (J × Bool → ℕ)) (e : J) : ℕ := ∑ a, pcnt p e a

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem tsum_fibre {α β : Type*} (g : α → β) (f : α → ENNReal) :
    ∑' a, f a = ∑' b, ∑' a, if g a = b then f a else 0 := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a) fun b hb => if_neg fun h' => hb h'.symm, if_pos rfl]

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem weight_nonneg {β : ℝ} (hβ : 0 ≤ β) (a : J × Bool → ℕ) : 0 ≤ weight β a :=
  Finset.prod_nonneg fun _ _ => div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)

/-- Grouping the pairs of currents by their multigraph and applying (19). -/
theorem config_sum (I : Finset V) {β : ℝ} (hβ : 0 ≤ β) (M : J → ℕ)
    (Φ : (J × Bool → ℕ) × (J × Bool → ℕ) → Prop) :
    (∑' p, if mult p = M ∧ Φ p then ENNReal.ofReal (weight β p.1 * weight β p.2) else 0) =
      ∑ ω : Config J M, if IsValid ends I ω.1 ω.2 ∧ Φ (cur ω.1) then
        ENNReal.ofReal (loopWeight ends I β ω.1) else 0 := by
  have h1 (ω : Config J M) : (if IsValid ends I ω.1 ω.2 ∧ Φ (cur ω.1) then
      ENNReal.ofReal (loopWeight ends I β ω.1) else 0) =
      ∑' p, if Φ p then ENNReal.ofReal (if cur ω.1 = p ∧ IsValid ends I ω.1 ω.2 then
        loopWeight ends I β ω.1 else 0) else 0 := by
    rw [tsum_eq_single (cur ω.1)]
    · by_cases hv : IsValid ends I ω.1 ω.2 <;> by_cases hΦ : Φ (cur ω.1) <;> simp [hv, hΦ]
    · intro p hp
      have hne : ¬(cur ω.1 = p) := fun h' => hp h'.symm
      simp [hne]
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun p => ?_
  by_cases hΦ : Φ p
  · simp only [hΦ, and_true, if_true]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => by
      split_ifs
      · exact loopWeight_nonneg hβ _
      · exact le_rfl]
    by_cases hm : mult p = M
    · rw [if_pos hm, loop_identity ends I β p fun e => congrFun hm e]
    · rw [if_neg hm, Finset.sum_eq_zero fun ω _ => if_neg fun hc => hm ?_]
      · simp
      · rw [← hc.1]
        funext e
        exact sum_pcnt_cur ω.1 e
  · simp [hΦ]

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem prod_pairs {β : ℝ} (hβ : 0 ≤ β) (P₁ P₂ : (J × Bool → ℕ) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    (∑' a, if P₁ a then ENNReal.ofReal (weight β a) else 0) *
      (∑' b, if P₂ b then ENNReal.ofReal (weight β b) else 0) =
      ∑' p : (J × Bool → ℕ) × (J × Bool → ℕ),
        if P₁ p.1 ∧ P₂ p.2 then ENNReal.ofReal (weight β p.1 * weight β p.2) else 0 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  refine tsum_congr fun p => ?_
  by_cases h₁ : P₁ p.1 <;> by_cases h₂ : P₂ p.2 <;>
    simp [h₁, h₂, ENNReal.ofReal_mul (weight_nonneg hβ p.1)]

omit [Fintype J] [DecidableEq J] in
/-- The real partition sum of the integer currents as an `ℝ≥0∞` sum over all
currents. -/
theorem ofReal_partition {E : Type*} [DecidableEq E] (s : Finset E) (D : E → V → ℤ)
    {β : ℝ} (hβ : 0 ≤ β) (q : V → ℤ) :
    ENNReal.ofReal (∑' n, XYFourier.currentSum s D β q n) =
      ∑' a : ↥s × Bool → ℕ, if XYFourier.currentCharge D a = q then
        ENNReal.ofReal (weight β a) else 0 := by
  have hcs : ∀ n, 0 ≤ XYFourier.currentSum s D β q n :=
    fun n => Finset.sum_nonneg fun a _ => weight_nonneg hβ a
  rw [ENNReal.ofReal_tsum_of_nonneg hcs (XYFourier.moment_current_expansion s D β q).summable,
    tsum_fibre (fun a : ↥s × Bool → ℕ => ∑ j, a j)]
  refine tsum_congr fun n => ?_
  rw [XYFourier.currentSum, ENNReal.ofReal_sum_of_nonneg
      (f := fun a => XYFourier.currentWeight β a) (fun a _ => weight_nonneg hβ a),
    Finset.sum_filter, tsum_eq_sum (s := (Finset.univ : Finset (↥s × Bool)).piAntidiag n)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_pos (Finset.mem_piAntidiag.mp ha).1]
    rfl
  · intro a ha
    rw [if_neg]
    intro hs
    exact ha (Finset.mem_piAntidiag.mpr ⟨hs, fun i _ => Finset.mem_univ i⟩)

omit [Fintype J] [DecidableEq J] in
/-- The same for a sub-bond-set `t ⊆ s`: currents on `t` are the currents on `s`
vanishing off `t`. -/
theorem ofReal_partition_sub {E : Type*} [DecidableEq E] {s t : Finset E} (hts : t ⊆ s)
    (D : E → V → ℤ) {β : ℝ} (hβ : 0 ≤ β) (q : V → ℤ) :
    ENNReal.ofReal (∑' n, XYFourier.currentSum t D β q n) =
      ∑' a : ↥s × Bool → ℕ, if (∀ j : ↥s × Bool, j.1.1 ∉ t → a j = 0) ∧
        XYFourier.currentCharge D a = q then ENNReal.ofReal (weight β a) else 0 := by
  rw [ofReal_partition t D hβ q]
  let emb : ↥t × Bool → ↥s × Bool := fun j => (⟨j.1.1, hts j.1.2⟩, j.2)
  have hemb : Function.Injective emb := by
    intro i j hij
    simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at hij
    exact Prod.ext (Subtype.ext hij.1) hij.2
  let ext : (↥t × Bool → ℕ) → ↥s × Bool → ℕ := fun a j =>
    if h : j.1.1 ∈ t then a (⟨j.1.1, h⟩, j.2) else 0
  have hext (a : ↥t × Bool → ℕ) (j : ↥t × Bool) : ext a (emb j) = a j := by
    simp only [ext, emb, dif_pos j.1.2]
  have hoff (a : ↥t × Bool → ℕ) (j : ↥s × Bool) (hj : j.1.1 ∉ t) : ext a j = 0 := dif_neg hj
  have hrange (j : ↥s × Bool) (hj : j ∉ Set.range emb) : j.1.1 ∉ t :=
    fun h => hj ⟨(⟨j.1.1, h⟩, j.2), rfl⟩
  have hch (a : ↥t × Bool → ℕ) :
      XYFourier.currentCharge D (ext a) = XYFourier.currentCharge D a := by
    unfold XYFourier.currentCharge
    refine (Fintype.sum_of_injective emb hemb _ _ (fun j hj => ?_) (fun j => ?_)).symm
    · rw [hoff a j (hrange j hj), Nat.cast_zero, zero_smul]
    · rw [hext]
      rfl
  have hwt (a : ↥t × Bool → ℕ) : weight β (ext a) = weight β a := by
    unfold weight
    refine (Fintype.prod_of_injective emb hemb _ _ (fun j hj => ?_) (fun j => ?_)).symm
    · rw [hoff a j (hrange j hj)]
      simp
    · rw [hext]
  have hinj : Function.Injective ext := fun a b hab => funext fun j => by
    rw [← hext a j, ← hext b j, hab]
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun a => ?_
    simp only [iff_true_intro (hoff a), true_and, hch, hwt]
  · intro a ha
    rw [Function.mem_support] at ha
    have hsupp : ∀ j : ↥s × Bool, j.1.1 ∉ t → a j = 0 := by
      by_contra hc
      exact ha (if_neg fun h => hc h.1)
    refine ⟨fun j => a (emb j), funext fun j => ?_⟩
    by_cases hj : j.1.1 ∈ t
    · simp only [ext, emb, dif_pos hj]
    · simp only [ext, dif_neg hj]
      exact (hsupp j hj).symm

/-- The condition on a pair of currents in `Z_t(q₁) · Z_s(q₂)`. -/
private def PairCond {E : Type*} {s : Finset E} (t : Finset E) (D : E → V → ℤ) (q₁ q₂ : V → ℤ)
    (p : (↥s × Bool → ℕ) × (↥s × Bool → ℕ)) : Prop :=
  ((∀ j : ↥s × Bool, j.1.1 ∉ t → p.1 j = 0) ∧ XYFourier.currentCharge D p.1 = q₁) ∧
    XYFourier.currentCharge D p.2 = q₂

/-- The finite-graph Lieb–Rivasseau inequality in integer currents
(vEL Lemma 20 with partition functions cleared): for a bond set `s` with a
sub-bond-set `t`, interior vertices `I` (every bond of `s` touching `I` lies in
`t`) and boundary `Bs`,
`Z_t · Z_s(δ_x − δ_y) ≤ Σ_{z ∈ Bs} Z_t(δ_z − δ_x) · Z_s(δ_z − δ_y)`. -/
theorem current_switching {E : Type*} [DecidableEq E] {s t : Finset E} (hts : t ⊆ s)
    (D : E → V → ℤ) (en : ↥s → V × V)
    (hD : ∀ e : ↥s, D e = fun v =>
      (if v = (en e).1 then 1 else 0) - (if v = (en e).2 then 1 else 0))
    (I Bs : Finset V) (hT : ∀ e : ↥s, (en e).1 ∈ I ∨ (en e).2 ∈ I → e.1 ∈ t)
    (hB : ∀ e : ↥s, e.1 ∈ t → (en e).1 ∈ I ∪ Bs ∧ (en e).2 ∈ I ∪ Bs)
    (hBI : ∀ z ∈ Bs, z ∉ I) {x y : V} (hx : x ∈ I) (hy : y ∉ I) {β : ℝ} (hβ : 0 ≤ β) :
    (∑' n, XYFourier.currentSum t D β 0 n) * (∑' n, XYFourier.currentSum s D β (dirac x y) n) ≤
      ∑ z ∈ Bs, (∑' n, XYFourier.currentSum t D β (dirac z x) n) *
        (∑' n, XYFourier.currentSum s D β (dirac z y) n) := by
  let T : Finset ↥s := Finset.univ.filter fun e => e.1 ∈ t
  have hT' : ∀ e, (en e).1 ∈ I ∨ (en e).2 ∈ I → e ∈ T :=
    fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT e he⟩
  have hB' : ∀ e ∈ T, (en e).1 ∈ I ∪ Bs ∧ (en e).2 ∈ I ∪ Bs :=
    fun e he => hB e (Finset.mem_filter.mp he).2
  have hnn (t' : Finset E) (q : V → ℤ) : 0 ≤ ∑' n, XYFourier.currentSum t' D β q n :=
    tsum_nonneg fun n => Finset.sum_nonneg fun a _ => weight_nonneg hβ a
  have hTiff (a : ↥s × Bool → ℕ) :
      (∀ j : ↥s × Bool, j.1.1 ∉ t → a j = 0) ↔ ∀ j : ↥s × Bool, j.1 ∉ T → a j = 0 := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpair (q₁ q₂ : V → ℤ) :
      ENNReal.ofReal ((∑' n, XYFourier.currentSum t D β q₁ n) *
        (∑' n, XYFourier.currentSum s D β q₂ n)) =
        ∑' M : ↥s → ℕ, ∑ ω : Config ↥s M, if IsValid en I ω.1 ω.2 ∧ PairCond (s := s) t D q₁ q₂ (cur ω.1) then
          ENNReal.ofReal (loopWeight en I β ω.1) else 0 := by
    rw [ENNReal.ofReal_mul (hnn t q₁), ofReal_partition_sub hts D hβ q₁, ofReal_partition s D hβ q₂]
    refine (prod_pairs hβ _ _).trans ?_
    rw [tsum_fibre mult]
    refine tsum_congr fun M => ?_
    rw [← config_sum en I hβ M (PairCond (s := s) t D q₁ q₂)]
    refine tsum_congr fun p => ?_
    by_cases hm : mult p = M <;> simp [hm, PairCond]
  have hsrc (M : ↥s → ℕ) (ω : Config ↥s M) :
      (IsValid en I ω.1 ω.2 ∧ PairCond (s := s) t D 0 (dirac x y) (cur ω.1)) ↔ SrcCfg (ends := en) I T x y ω := by
    have h1 : XYFourier.currentCharge D (cur ω.1).1 = colDiv en ω.1 true :=
      charge_colour D en hD ω.1 true
    have h2 : XYFourier.currentCharge D (cur ω.1).2 = colDiv en ω.1 false :=
      charge_colour D en hD ω.1 false
    simp only [PairCond, SrcCfg, h1, h2, hTiff, cur_support]
    tauto
  have htgt (M : ↥s → ℕ) (z : V) (ω : Config ↥s M) :
      (IsValid en I ω.1 ω.2 ∧ PairCond (s := s) t D (dirac z x) (dirac z y) (cur ω.1)) ↔
        TgtCfg (ends := en) I T x y z ω := by
    have h1 : XYFourier.currentCharge D (cur ω.1).1 = colDiv en ω.1 true :=
      charge_colour D en hD ω.1 true
    have h2 : XYFourier.currentCharge D (cur ω.1).2 = colDiv en ω.1 false :=
      charge_colour D en hD ω.1 false
    simp only [PairCond, TgtCfg, h1, h2, hTiff, cur_support]
    tauto
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun z _ => mul_nonneg (hnn t _) (hnn s _)),
    ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (hnn t _) (hnn s _))]
  simp only [hpair]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun M => ?_
  have hL : (∑ ω : Config ↥s M, if IsValid en I ω.1 ω.2 ∧ PairCond (s := s) t D 0 (dirac x y) (cur ω.1) then
      ENNReal.ofReal (loopWeight en I β ω.1) else 0) =
      ENNReal.ofReal (∑ ω : Config ↥s M, if SrcCfg (ends := en) I T x y ω then
        loopWeight en I β ω.1 else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => by
      split_ifs
      · exact loopWeight_nonneg hβ _
      · exact le_rfl]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : SrcCfg (ends := en) I T x y ω
    · rw [if_pos ((hsrc M ω).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((hsrc M ω).mp h')), if_neg h, ENNReal.ofReal_zero]
  have hR (z : V) : (∑ ω : Config ↥s M, if IsValid en I ω.1 ω.2 ∧
      PairCond (s := s) t D (dirac z x) (dirac z y) (cur ω.1) then ENNReal.ofReal (loopWeight en I β ω.1) else 0) =
      ENNReal.ofReal (∑ ω : Config ↥s M, if TgtCfg (ends := en) I T x y z ω then
        loopWeight en I β ω.1 else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => by
      split_ifs
      · exact loopWeight_nonneg hβ _
      · exact le_rfl]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : TgtCfg (ends := en) I T x y z ω
    · rw [if_pos ((htgt M z ω).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((htgt M z ω).mp h')), if_neg h, ENNReal.ofReal_zero]
  rw [hL, Finset.sum_congr rfl fun z _ => hR z,
    ← ENNReal.ofReal_sum_of_nonneg fun z _ => Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact loopWeight_nonneg hβ _
      · exact le_rfl]
  exact ENNReal.ofReal_le_ofReal (switch_le (M := M) I Bs T hT' hB' hBI hx hy hβ)

end Assembly


end LoopRep

/-! ## The finite Lieb–Rivasseau inequality (CP-101.5) and CP-101 without `hCut` -/

namespace LiebBox

open XYFourier

private theorem cs_nonneg {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]
    (s : Finset E) (D : E → V → ℤ) {β : ℝ} (hβ : 0 ≤ β) (q : V → ℤ) (n : ℕ) :
    0 ≤ currentSum s D β q n :=
  Finset.sum_nonneg fun a _ => LoopRep.weight_nonneg hβ a

private theorem partition_pos {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]
    (s : Finset E) (D : E → V → ℤ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < ∑' n, currentSum s D β 0 n := by
  have h := moment_current_expansion s D β 0
  have h0 : currentSum s D β 0 0 = 1 := by
    rw [currentSum, Finset.piAntidiag_zero, Finset.filter_singleton,
      if_pos (by simp [currentCharge]), Finset.sum_singleton]
    simp [currentWeight]
  have hle := le_hasSum h 0 fun j _ => cs_nonneg s D hβ 0 j
  rw [h.tsum_eq]
  linarith

private theorem partition_symm {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]
    (s : Finset E) (D : E → V → ℤ) (β : ℝ) (q : V → ℤ) :
    ∑' n, currentSum s D β (-q) n = ∑' n, currentSum s D β q n := by
  rw [(moment_current_expansion s D β (-q)).tsum_eq, (moment_current_expansion s D β q).tsum_eq]
  unfold moment
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
  simp only [XYFourier.phase_neg', Real.cos_neg]

private theorem charge_swap (N : ℕ) (x z : ℤ × ℤ) : charge N z x = -charge N x z := by
  funext i
  simp only [charge, Pi.neg_apply]
  ring

private theorem dirac_charge (N : ℕ) (a b : ↥(planarXYBox N)) :
    LoopRep.dirac a b = charge N a.1 b.1 := by
  funext v
  simp only [LoopRep.dirac, charge, Subtype.ext_iff]

end LiebBox

/-- **CP-101.5.** The finite-graph Lieb–Rivasseau inequality on the free
boxes at every `β ≥ 0` (van Engelenburg–Lis, Lemma 20): for the subgraph
induced on `S` and a set `B ⊆ S` containing every vertex of `S` with a box
neighbour outside `S`,
`⟨σ_x σ̄_y⟩_box ≤ Σ_{z ∈ B} ⟨σ_x σ̄_z⟩_S ⟨σ_z σ̄_y⟩_box`. Proof: the
integer-current expansion, the coloured loop representation with identity
(19), and the path switching of vEL Appendix A. -/
theorem planarXY_liebRivasseau {β : ℝ} (hβ : 0 ≤ β) : PlanarXYLiebRivasseau β := by
  intro N S B x y hS hBS hx hy hyS hbd
  have hxN : x ∈ planarXYBox N := hS hx
  let s := XYFourier.regionEdges N (planarXYBox N)
  let t := XYFourier.regionEdges N S
  have hcorr (u v : ℤ × ℤ) (hu : u ∈ planarXYBox N) (hv : v ∈ planarXYBox N) :
      planarXYCorrelation N β u v =
        (∑' n, XYFourier.currentSum s (XYFourier.bondCharge N) β (XYFourier.charge N u v) n) /
          ∑' n, XYFourier.currentSum s (XYFourier.bondCharge N) β 0 n := by
    rw [← planarXYRegionCorrelation_box]
    exact XYFourier.planarXYRegionCorrelation_eq_currents (Finset.Subset.refl _) β hu hv
  have hreg (u v : ℤ × ℤ) (hu : u ∈ planarXYBox N) (hv : v ∈ planarXYBox N) :
      planarXYRegionCorrelation N S β u v =
        (∑' n, XYFourier.currentSum t (XYFourier.bondCharge N) β (XYFourier.charge N u v) n) /
          ∑' n, XYFourier.currentSum t (XYFourier.bondCharge N) β 0 n :=
    XYFourier.planarXYRegionCorrelation_eq_currents hS β hu hv
  have hG0 := LiebBox.partition_pos s (XYFourier.bondCharge N) hβ
  have hT0 := LiebBox.partition_pos t (XYFourier.bondCharge N) hβ
  have hnn (r : Finset ((ℤ × ℤ) × Bool)) (q : ↥(planarXYBox N) → ℤ) :
      0 ≤ ∑' n, XYFourier.currentSum r (XYFourier.bondCharge N) β q n :=
    tsum_nonneg fun n => LiebBox.cs_nonneg r _ hβ q n
  by_cases hxB : x ∈ B
  · have hself : planarXYRegionCorrelation N S β x x = 1 := by
      have h0 : XYFourier.charge N x x = 0 := by
        funext i
        simp [XYFourier.charge]
      rw [hreg x x hxN hxN, h0, div_self hT0.ne']
    calc planarXYCorrelation N β x y
        = planarXYRegionCorrelation N S β x x * planarXYCorrelation N β x y := by
          rw [hself, one_mul]
      _ ≤ ∑ z ∈ B, planarXYRegionCorrelation N S β x z * planarXYCorrelation N β z y := by
          refine Finset.single_le_sum (f := fun z =>
            planarXYRegionCorrelation N S β x z * planarXYCorrelation N β z y)
            (fun z hz => mul_nonneg ?_ (LiebCut.corr_nonneg hβ (hS (hBS hz)) hy)) hxB
          rw [hreg x z hxN (hS (hBS hz))]
          exact div_nonneg (hnn t _) (hnn t _)
  · let V := ↥(planarXYBox N)
    have hmem (e : ↥s) : e.1.1 ∈ planarXYBox N ∧ e.1.1 + XYFourier.axis e.1.2 ∈ planarXYBox N :=
      (Finset.mem_filter.mp e.2).2
    let en : ↥s → V × V := fun e => (⟨e.1.1, (hmem e).1⟩, ⟨e.1.1 + XYFourier.axis e.1.2, (hmem e).2⟩)
    let I : Finset V := (S \ B).subtype (· ∈ planarXYBox N)
    let Bs : Finset V := B.subtype (· ∈ planarXYBox N)
    have hts : t ⊆ s := by
      intro e he
      obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heE, hS h1, hS h2⟩
    have hD : ∀ e : ↥s, XYFourier.bondCharge N e = fun v =>
        (if v = (en e).1 then 1 else 0) - (if v = (en e).2 then 1 else 0) := by
      intro e
      funext v
      simp only [XYFourier.bondCharge, XYFourier.charge]
      congr 1 <;> refine if_congr ⟨fun h => Subtype.ext h.symm,
        fun h => (congrArg Subtype.val h).symm⟩ rfl rfl
    have hadj (w : ℤ × ℤ) (b : Bool) :
        (w + XYFourier.axis b = w + (1, 0) ∨ w + XYFourier.axis b = w + (0, 1) ∨
          w = w + XYFourier.axis b + (1, 0) ∨ w = w + XYFourier.axis b + (0, 1)) ∧
        (w = w + XYFourier.axis b + (1, 0) ∨ w = w + XYFourier.axis b + (0, 1) ∨
          w + XYFourier.axis b = w + (1, 0) ∨ w + XYFourier.axis b = w + (0, 1)) := by
      cases b <;> simp [XYFourier.axis]
    have hT : ∀ e : ↥s, (en e).1 ∈ I ∨ (en e).2 ∈ I → e.1 ∈ t := by
      intro e he
      obtain ⟨heE, hw, hw'⟩ := Finset.mem_filter.mp e.2
      rcases he with h1 | h1
      · have h1' := Finset.mem_sdiff.mp (Finset.mem_subtype.mp h1)
        refine Finset.mem_filter.mpr ⟨heE, h1'.1, ?_⟩
        by_contra hn
        exact h1'.2 (hbd _ h1'.1 _ hw' hn (hadj e.1.1 e.1.2).1)
      · have h1' := Finset.mem_sdiff.mp (Finset.mem_subtype.mp h1)
        refine Finset.mem_filter.mpr ⟨heE, ?_, h1'.1⟩
        by_contra hn
        exact h1'.2 (hbd _ h1'.1 _ hw hn (hadj e.1.1 e.1.2).2)
    have hIB (v : V) (hv : v.1 ∈ S) : v ∈ I ∪ Bs := by
      by_cases hvB : v.1 ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_subtype.mpr hvB)
      · exact Finset.mem_union_left _ (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hv, hvB⟩))
    have hB : ∀ e : ↥s, e.1 ∈ t → (en e).1 ∈ I ∪ Bs ∧ (en e).2 ∈ I ∪ Bs := by
      intro e he
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
      exact ⟨hIB _ h1, hIB _ h2⟩
    have hBI : ∀ z ∈ Bs, z ∉ I := by
      intro z hz hzI
      exact (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hzI)).2 (Finset.mem_subtype.mp hz)
    have hxI : (⟨x, hxN⟩ : V) ∈ I :=
      Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
    have hyI : (⟨y, hy⟩ : V) ∉ I :=
      fun h => hyS (Finset.mem_sdiff.mp (Finset.mem_subtype.mp h)).1
    have key := LoopRep.current_switching hts (XYFourier.bondCharge N) en hD I Bs hT hB hBI
      hxI hyI hβ
    simp only [LiebBox.dirac_charge] at key
    have hsym (z : V) : ∑' n, XYFourier.currentSum t (XYFourier.bondCharge N) β
        (XYFourier.charge N z.1 x) n =
        ∑' n, XYFourier.currentSum t (XYFourier.bondCharge N) β (XYFourier.charge N x z.1) n := by
      rw [LiebBox.charge_swap, LiebBox.partition_symm]
    simp only [hsym] at key
    rw [← Finset.sum_subtype_of_mem (p := (· ∈ planarXYBox N))
      (fun z => planarXYRegionCorrelation N S β x z * planarXYCorrelation N β z y)
      (fun z hz => hS (hBS hz))]
    rw [hcorr x y hxN hy, div_le_iff₀ hG0, Finset.sum_mul]
    have hterm (z : V) : z ∈ Bs →
        planarXYRegionCorrelation N S β x z.1 * planarXYCorrelation N β z.1 y *
          ∑' n, XYFourier.currentSum s (XYFourier.bondCharge N) β 0 n =
        (∑' n, XYFourier.currentSum t (XYFourier.bondCharge N) β (XYFourier.charge N x z.1) n) *
          (∑' n, XYFourier.currentSum s (XYFourier.bondCharge N) β (XYFourier.charge N z.1 y) n) /
          ∑' n, XYFourier.currentSum t (XYFourier.bondCharge N) β 0 n := by
      intro _
      rw [hreg x z.1 hxN z.2, hcorr z.1 y z.2 hy]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, le_div_iff₀ hT0]
    linarith [key]

/-- CP-101 without the cut hypothesis: exponential decay of the free planar XY
correlation whenever the diamond sum is below one. -/
theorem planarXY_exponential_of_subunit_diamond
    {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (hSubunit : planarXYDiamondSum m n β < 1) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y) :=
  planarXY_exponential_of_diamond_liebRivasseau hβ hn hm hSubunit (planarXY_liebRivasseau hβ)


end Coelestis.CriticalPhenomena
