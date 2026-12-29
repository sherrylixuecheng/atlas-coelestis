import Mathlib
import Coelestis.AMOPhysics.DiscreteGrossPitaevskii
import Coelestis.AMOPhysics.GroundStateLatticePositivity

/-!
# AM-27 · Existence of the positive finite-lattice Gross–Pitaevskii ground state

Setting: a nonempty finite lattice `ι`, real amplitudes `u : ι → ℝ` of unit squared mass,
an arbitrary real site potential `V`, a symmetric nonnegative hopping matrix `w`, and the
energy `discreteGPEnergy` of AM-42 (on-site quartic term `g / 2 * u ^ 4`).

AM-42 starts from a *supplied* strictly positive stationary state (`hu`, `hStationary`) and
AM-59 promotes a *supplied* nonnegative stationary state to strict positivity. This module
removes the supplied state:

* `discrete_gp_sphere_min_stationary`: a minimizer of the energy on the unit sphere solves the
  stationary discrete GP equation with a Lagrange multiplier `μ` (first variation along the
  normalized curve `(u + t h) / ‖u + t h‖`).
* `discrete_gp_positive_ground_state_exists`: if the hopping graph is connected, a strictly
  positive normalized stationary minimizer exists (compactness of the sphere, `|v|` lowers the
  hopping energy, then AM-59). No sign of `g` is needed.
* `discrete_gp_ground_state_unique`: with positive hopping between every pair of distinct
  sites and repulsive `g > 0`, AM-42 then shows that every normalized real minimizer is this
  state or its negative.

Proof sketch of the first variation: for a sphere minimizer `u` and any direction `h`,
`F(t) = Q(u + t h) N(t) + q(u + t h) - E(u) N(t)^2 ≥ 0` for all `t`, where `Q` is the quadratic
part, `q` the quartic part and `N(t) = ∑ (u + t h)^2`; `F(0) = 0`, so `F'(0) = 0`.

Not covered: the continuum harmonic-trap problem of AM-27 (existence in `H¹(ℝ³)`, positivity,
uniqueness up to phase, regularity), complex amplitudes (uniqueness is up to a real sign only),
and the dilute many-body limit.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The unit sphere of real lattice amplitudes is compact. -/
private lemma gp_unit_sphere_isCompact : IsCompact {v : ι → ℝ | ∑ i, v i ^ 2 = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hle : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
        (Finset.mem_univ i)
    change ∑ j, v j ^ 2 = 1 at hv
    rw [hv] at hle
    exact (sq_le_one_iff_abs_le_one _).mp hle

private lemma discreteGPEnergy_continuous (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) :
    Continuous (discreteGPEnergy V w g) := by
  unfold discreteGPEnergy
  refine (continuous_finsetSum _ fun i _ => ?_).sub
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  · exact (continuous_const.mul ((continuous_apply i).pow 2)).add
      (continuous_const.mul ((continuous_apply i).pow 4))
  · exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

/-- Replacing amplitudes by their absolute values does not raise the energy. -/
private lemma discreteGPEnergy_abs_le (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (v : ι → ℝ) :
    discreteGPEnergy V w g (fun i => |v i|) ≤ discreteGPEnergy V w g v := by
  simp only [discreteGPEnergy]
  have h1 : ∑ i, (V i * |v i| ^ 2 + g / 2 * |v i| ^ 4) =
      ∑ i, (V i * v i ^ 2 + g / 2 * v i ^ 4) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : |v i| ^ 4 = v i ^ 4 := by
      rw [← abs_pow]
      exact abs_of_nonneg (by positivity)
    rw [sq_abs, h4]
  have h2 : ∑ i, ∑ j, w i j * v i * v j ≤ ∑ i, ∑ j, w i j * |v i| * |v j| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw i j)
    rw [← abs_mul]
    exact le_abs_self _
  linarith

/-- Normalizing a nonzero amplitude lands on the unit sphere. -/
private lemma gp_normalize_mem (x : ι → ℝ) (hpos : 0 < ∑ j, x j ^ 2) :
    ∑ i, (x i / √(∑ j, x j ^ 2)) ^ 2 = 1 := by
  set N := ∑ j, x j ^ 2 with hNdef
  have hs : √N ^ 2 = N := Real.sq_sqrt hpos.le
  simp_rw [div_pow, hs]
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

/-- Energy of the normalized amplitude, cleared of the normalization. -/
private lemma gp_energy_normalize (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (x : ι → ℝ)
    (hpos : 0 < ∑ j, x j ^ 2) :
    discreteGPEnergy V w g (fun i => x i / √(∑ j, x j ^ 2)) * (∑ j, x j ^ 2) ^ 2 =
      ((∑ i, V i * x i ^ 2) - ∑ i, ∑ j, w i j * x i * x j) * (∑ j, x j ^ 2) +
        ∑ i, g / 2 * x i ^ 4 := by
  set N := ∑ j, x j ^ 2 with hNdef
  have hN0 : N ≠ 0 := hpos.ne'
  have hs : √N ^ 2 = N := Real.sq_sqrt hpos.le
  have hs4 : √N ^ 4 = N ^ 2 := by
    calc √N ^ 4 = (√N ^ 2) ^ 2 := by ring
      _ = N ^ 2 := by rw [hs]
  have e1 : ∀ i, V i * (x i / √N) ^ 2 + g / 2 * (x i / √N) ^ 4 =
      V i * x i ^ 2 / N + g / 2 * x i ^ 4 / N ^ 2 := by
    intro i
    rw [div_pow, div_pow, hs, hs4]
    ring
  have e2 : ∀ i j, w i j * (x i / √N) * (x j / √N) = w i j * x i * x j / N := by
    intro i j
    rw [show w i j * (x i / √N) * (x j / √N) = w i j * x i * x j / √N ^ 2 by ring, hs]
  simp only [discreteGPEnergy, e1, e2, Finset.sum_add_distrib, ← Finset.sum_div]
  field_simp
  ring

/-- Along any direction, the cleared second-order energy comparison is nonnegative. -/
private lemma gp_sphere_variation_nonneg (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (u h : ι → ℝ)
    (hmin : IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1} u) (t : ℝ) :
    0 ≤ ((∑ i, V i * (u i + t * h i) ^ 2) -
          ∑ i, ∑ j, w i j * (u i + t * h i) * (u j + t * h j)) *
          (∑ i, (u i + t * h i) ^ 2) + ∑ i, g / 2 * (u i + t * h i) ^ 4 -
        discreteGPEnergy V w g u *
          ((∑ i, (u i + t * h i) ^ 2) * (∑ i, (u i + t * h i) ^ 2)) := by
  by_cases hpos : 0 < ∑ i, (u i + t * h i) ^ 2
  · have hid := gp_energy_normalize V w g (fun i => u i + t * h i) hpos
    have hy := gp_normalize_mem (fun i => u i + t * h i) hpos
    have hle := (isMinOn_iff.mp hmin) _ hy
    beta_reduce at hid hle
    have key := mul_nonneg (sub_nonneg.mpr hle)
      (sq_nonneg (∑ i, (u i + t * h i) ^ 2))
    nlinarith [key, hid]
  · have hN0 : ∑ i, (u i + t * h i) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hx : ∀ i, u i + t * h i = 0 := fun i =>
      (pow_eq_zero_iff two_ne_zero).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hN0 i
          (Finset.mem_univ i))
    simp [hx]

/-- First variation: a sphere minimizer satisfies `dE(u) h = (Q(u) + 2 q(u)) dN(u) h`. -/
private lemma gp_sphere_first_variation (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (u h : ι → ℝ)
    (hu : ∑ i, u i ^ 2 = 1)
    (hmin : IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1} u) :
    (∑ i, V i * (2 * u i * h i)) - (∑ i, ∑ j, w i j * (h i * u j + u i * h j)) +
        ∑ i, g / 2 * (4 * u i ^ 3 * h i) =
      ((∑ i, V i * u i ^ 2) - (∑ i, ∑ j, w i j * u i * u j) + 2 * ∑ i, g / 2 * u i ^ 4) *
        ∑ i, 2 * u i * h i := by
  have hx : ∀ i, HasDerivAt (fun t : ℝ => u i + t * h i) (h i) 0 := fun i => by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (h i) |>.const_add (u i)
  have hsq : ∀ i, HasDerivAt (fun t : ℝ => (u i + t * h i) ^ 2) (2 * u i * h i) 0 :=
    fun i => by
      convert (hx i).pow 2 using 1
      norm_num
  have hq4 : ∀ i, HasDerivAt (fun t : ℝ => (u i + t * h i) ^ 4) (4 * u i ^ 3 * h i) 0 :=
    fun i => by
      convert (hx i).pow 4 using 1
      norm_num
  have hcross : ∀ i j, HasDerivAt (fun t : ℝ => w i j * (u i + t * h i) * (u j + t * h j))
      (w i j * (h i * u j + u i * h j)) 0 := fun i j => by
    convert ((hx i).const_mul (w i j)).mul (hx j) using 1
    simp only [zero_mul, add_zero]
    ring
  have hN : HasDerivAt (fun t : ℝ => ∑ i, (u i + t * h i) ^ 2) (∑ i, 2 * u i * h i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hsq i
  have hA : HasDerivAt (fun t : ℝ => ∑ i, V i * (u i + t * h i) ^ 2)
      (∑ i, V i * (2 * u i * h i)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hsq i).const_mul (V i)
  have hB : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, w i j * (u i + t * h i) * (u j + t * h j))
      (∑ i, ∑ j, w i j * (h i * u j + u i * h j)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hcross i j
  have hQ : HasDerivAt (fun t : ℝ => ∑ i, g / 2 * (u i + t * h i) ^ 4)
      (∑ i, g / 2 * (4 * u i ^ 3 * h i)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hq4 i).const_mul (g / 2)
  have hF := (((hA.sub hB).mul hN).add hQ).sub
    ((hN.mul hN).const_mul (discreteGPEnergy V w g u))
  have hall : ∀ t : ℝ,
      (fun t : ℝ => ((∑ i, V i * (u i + t * h i) ^ 2) -
          ∑ i, ∑ j, w i j * (u i + t * h i) * (u j + t * h j)) *
          (∑ i, (u i + t * h i) ^ 2) + ∑ i, g / 2 * (u i + t * h i) ^ 4 -
        discreteGPEnergy V w g u *
          ((∑ i, (u i + t * h i) ^ 2) * (∑ i, (u i + t * h i) ^ 2))) 0 ≤
      (fun t : ℝ => ((∑ i, V i * (u i + t * h i) ^ 2) -
          ∑ i, ∑ j, w i j * (u i + t * h i) * (u j + t * h j)) *
          (∑ i, (u i + t * h i) ^ 2) + ∑ i, g / 2 * (u i + t * h i) ^ 4 -
        discreteGPEnergy V w g u *
          ((∑ i, (u i + t * h i) ^ 2) * (∑ i, (u i + t * h i) ^ 2))) t := by
    intro t
    have h0 : ((∑ i, V i * (u i + 0 * h i) ^ 2) -
          ∑ i, ∑ j, w i j * (u i + 0 * h i) * (u j + 0 * h j)) *
          (∑ i, (u i + 0 * h i) ^ 2) + ∑ i, g / 2 * (u i + 0 * h i) ^ 4 -
        discreteGPEnergy V w g u *
          ((∑ i, (u i + 0 * h i) ^ 2) * (∑ i, (u i + 0 * h i) ^ 2)) = 0 := by
      simp only [zero_mul, add_zero, hu, mul_one, discreteGPEnergy, Finset.sum_add_distrib]
      ring
    show _ ≤ _
    beta_reduce
    rw [h0]
    exact gp_sphere_variation_nonneg V w g u h hmin t
  have hz := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hall) hF
  simp only [Pi.sub_apply, zero_mul, add_zero, hu, mul_one, one_mul] at hz
  have hm : discreteGPEnergy V w g u =
      (∑ i, V i * u i ^ 2) - (∑ i, ∑ j, w i j * u i * u j) + ∑ i, g / 2 * u i ^ 4 := by
    simp only [discreteGPEnergy, Finset.sum_add_distrib]
    ring
  rw [hm] at hz
  linear_combination hz

/-- A minimizer of the finite-lattice GP energy on the unit sphere solves the stationary
discrete GP equation with a real Lagrange multiplier. -/
theorem discrete_gp_sphere_min_stationary (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (u : ι → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hmin : IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1} u) :
    ∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i := by
  classical
  refine ⟨(∑ i, V i * u i ^ 2) - (∑ i, ∑ j, w i j * u i * u j) + 2 * ∑ i, g / 2 * u i ^ 4,
    fun k => ?_⟩
  let e : ι → ℝ := fun i => if i = k then 1 else 0
  have hfo := gp_sphere_first_variation V w g u e hu hmin
  have hA1 : ∑ i, V i * (2 * u i * e i) = V k * (2 * u k) := by
    rw [Fintype.sum_eq_single k (fun i hi => by simp [e, hi])]
    simp [e]
  have hQ1 : ∑ i, g / 2 * (4 * u i ^ 3 * e i) = g / 2 * (4 * u k ^ 3) := by
    rw [Fintype.sum_eq_single k (fun i hi => by simp [e, hi])]
    simp [e]
  have hN1 : ∑ i, 2 * u i * e i = 2 * u k := by
    rw [Fintype.sum_eq_single k (fun i hi => by simp [e, hi])]
    simp [e]
  have h1 : ∑ i, ∑ j, w i j * (e i * u j) = ∑ j, w k j * u j := by
    rw [Fintype.sum_eq_single k (fun i hi => by simp [e, hi])]
    simp [e]
  have h2 : ∑ i, ∑ j, w i j * (u i * e j) = ∑ j, w k j * u j := by
    rw [Finset.sum_comm, Fintype.sum_eq_single k (fun j hj => by simp [e, hj])]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e, hsymm i k]
  have hB1 : ∑ i, ∑ j, w i j * (e i * u j + u i * e j) =
      2 * ∑ j, w k j * u j := by
    simp only [mul_add, Finset.sum_add_distrib, h1, h2]
    ring
  rw [hA1, hQ1, hN1, hB1] at hfo
  linear_combination hfo / 2

/-- On a connected finite lattice with symmetric nonnegative hopping, a strictly positive
normalized minimizer of the discrete GP energy exists and solves the stationary equation. -/
theorem discrete_gp_positive_ground_state_exists [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1} u ∧
      ∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i := by
  classical
  have hne : ({v : ι → ℝ | ∑ i, v i ^ 2 = 1}).Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty ι›
    let e : ι → ℝ := fun i => if i = a then 1 else 0
    refine ⟨e, ?_⟩
    show ∑ i, e i ^ 2 = 1
    rw [Fintype.sum_eq_single a (fun i hi => by simp [e, hi])]
    simp [e]
  obtain ⟨v, hv, hvmin⟩ := gp_unit_sphere_isCompact.exists_isMinOn hne
    (discreteGPEnergy_continuous V w g).continuousOn
  have hv' : ∑ i, v i ^ 2 = 1 := hv
  have hu : ∑ i, (fun i => |v i|) i ^ 2 = 1 := by
    simpa [sq_abs] using hv'
  have humin : IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1}
      (fun i => |v i|) := by
    rw [isMinOn_iff] at hvmin ⊢
    intro y hy
    exact (discreteGPEnergy_abs_le V w g hw v).trans (hvmin y hy)
  obtain ⟨μ, hstat⟩ := discrete_gp_sphere_min_stationary V w g hsymm _ hu humin
  have hmass : ∃ i, 0 < (fun i => |v i|) i := by
    by_contra hcon
    have hzero : ∀ i, |v i| = 0 := fun i =>
      le_antisymm (le_of_not_gt fun hi => hcon ⟨i, hi⟩) (abs_nonneg _)
    simp only [hzero] at hu
    norm_num at hu
  have hpos := discrete_gp_stationary_strict_pos V w g μ (fun i => |v i|) hw
    (fun i => abs_nonneg _) hmass hconnected hstat
  exact ⟨fun i => |v i|, hpos, hu, humin, μ, hstat⟩

/-- With positive hopping between all distinct sites and repulsive on-site coupling, the
finite-lattice GP ground state exists, is strictly positive and stationary, and every
normalized real minimizer equals it up to an overall sign. -/
theorem discrete_gp_ground_state_unique [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hHop : ∀ i j, i ≠ j → 0 < w i j) (hg : 0 < g) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ v : ι → ℝ, ∑ i, v i ^ 2 = 1 →
        discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
          (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  have hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (hHop i j hij)
  obtain ⟨u, hpos, hu, -, μ, hstat⟩ :=
    discrete_gp_positive_ground_state_exists V w g hsymm hw hconnected
  refine ⟨u, hpos, hu, ⟨μ, hstat⟩, fun v hv => ?_⟩
  exact discrete_gp_minimizer V w g μ u v hsymm hw hHop hg hpos (by rw [hv, hu]) hstat

end Coelestis.AMOPhysics
