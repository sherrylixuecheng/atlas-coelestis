import Coelestis.CriticalPhenomena.GHSInteraction
import Coelestis.CriticalPhenomena.GHSReplicaIdentity
import Coelestis.CriticalPhenomena.GHSResponseCurve

/-!
# CP-20 · Griffiths–Hurst–Sherman inequality on arbitrary finite graphs

The log weight is ∑ᵢⱼ Jᵢⱼ σᵢ σⱼ + ∑ᵢ (hᵢ+t dᵢ) σᵢ. All coefficients
are nonnegative. No translation invariance, positive lower bound on the
fields, or restriction on repeated sites is required. Transform the
three signed observables into mixed moments of the interacting replica
measure. Their sign controls the curvature of the magnetization.
On a finite ferromagnetic graph the third truncated correlation of any three
spins is nonpositive. Along a nonnegative field direction each site
magnetization, and every nonnegative weighted sum of them, is concave.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonnegative linear combination of one-site coordinates. -/
theorem ghs_probe (p : GHSCell → ℝ) (hp : ghsLocalPower p)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ghsPreserves (fun q => ∑ i, a i * p (q i)) :=
  ghs_sum (fun i q => a i * p (q i)) fun i =>
    ghs_mul (ghs_const _ (ha i)) (ghs_site i p hp)

/-- All third mixed cumulants in nonnegative spin directions have the GHS sign. -/
theorem ghs_finite_third (J : V → V → ℝ) (h d x y z : V → ℝ) (t : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) (ht : 0 ≤ t) :
    ghsThird (ghsLogWeight J h) (ghsField d) t (ghsField x) (ghsField y) (ghsField z) ≤ 0 := by
  let L := fun s => ghsLogWeight J h s + t * ghsField d s
  let w := fun s => Real.exp (L s)
  have hZ : 0 < ∑ s, w s := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hu := ghs_probe ghsU ⟨0,1,0,0,fun _ => by simp⟩ x hx
  have hv := ghs_probe ghsV ⟨0,0,1,0,fun _ => by simp⟩ y hy
  have hw := ghs_probe ghsW ⟨0,0,0,1,fun _ => by simp⟩ z hz
  have hn := ghs_sum_nonneg (ghs_mul (ghs_mul (ghs_mul hu hv) hw)
    (ghs_weight_multiplier J h d t hJ hh hd ht))
  rw [← (ghsPack (V := V)).sum_comp] at hn
  have key : 0 ≤ -4 * (∑ s, w s) ^ 4 *
      ghsThird (ghsLogWeight J h) (ghsField d) t (ghsField x) (ghsField y) (ghsField z) := by
    refine hn.trans_eq ?_
    have H := ghs_four_replica_identity w (ghsField x) (ghsField y) (ghsField z) hZ
    refine Eq.trans ?_ (H.trans ?_)
    · apply Finset.sum_congr rfl
      intro q _
      simp only [ghsPack, Equiv.coe_fn_mk, ghsU, ghsV, ghsW, ghsFour, w, L,
        Real.exp_add, ghsField, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;> ring
    · dsimp only [ghsThird, ghsMean, w, L]
      ring
  by_contra! hpos
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-4:ℝ) < 0)
    (pow_pos hZ 4)) hpos).not_ge key

/-- In particular, no condition on which of the three sites coincide is needed. -/
theorem ghs_three_sites (J : V → V → ℝ) (h : V → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (i j k : V) :
    ghsThird (ghsLogWeight J h) (ghsField (fun _ => 0)) 0
      (fun s => ghsSpin (s i)) (fun s => ghsSpin (s j)) (fun s => ghsSpin (s k)) ≤ 0 := by
  let δ := fun a b : V => if a = b then (1 : ℝ) else 0
  have hd (a b : V) : 0 ≤ δ a b := by unfold δ; split <;> norm_num
  have field (a : V) : ghsField (δ a) = fun s => ghsSpin (s a) := by
    funext s
    simp [ghsField, δ]
  simpa only [field] using ghs_finite_third J h (fun _ => 0) (δ i) (δ j) (δ k) 0
    hJ hh (fun _ => le_rfl) (hd i) (hd j) (hd k) le_rfl

/-- Magnetization in any nonnegative probe is concave along every nonnegative field ray. -/
theorem ghs_magnetization_concave (J : V → V → ℝ) (h d x : V → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i)
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) :
    ConcaveOn ℝ (Set.Ici 0) (fun t => ghsMean (ghsLogWeight J h) (ghsField d) t (ghsField x)) :=
  ghs_concave_of_third_nonpos _ _ _ fun t ht =>
    ghs_finite_third J h d x d d t hJ hh hd hx hd hd ht

end Coelestis.CriticalPhenomena
