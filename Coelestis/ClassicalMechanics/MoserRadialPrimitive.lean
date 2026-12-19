import Mathlib

/-!
# CM-25 · A primitive for a closed two-form on Euclidean space

The radial homotopy of ℝⁿ gives αⱼ(x) = ∫₀¹ t Σᵢ xᵢ ωᵢⱼ(tx) dt.
Differentiate under the compact parameter integral. Alternation and
closedness combine the antisymmetric derivative of α into the derivative
of t²ωₖⱼ(tx), so dα = ω. The data are a C¹ two-form in coordinates,
expressed by its continuous partials and the line differentiation rule.
This constructs the primitive used in Moser's argument. The local
time-dependent flow and the resulting manifold Darboux chart are separate.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter Set MeasureTheory
open scoped Topology

/-- A coordinate vector in ℝⁿ. -/
def moserCoordinateVector {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  fun i => if i = k then 1 else 0

/-- Integration of contraction with the radial vector along dilations. -/
noncomputable def moserRadialPrimitive {n : ℕ}
    (ω : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * ∑ i, x i * ω (fun k => t * x k) i j

set_option maxHeartbeats 800000 in
private theorem moser_radial_primitive_line {n : ℕ}
    (ω : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (D : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (hc : ∀ i j, Continuous (fun p => ω p i j))
    (hDc : ∀ i j k, Continuous (fun p => D p i j k))
    (hω : ∀ (x v : Fin n → ℝ) (i j : Fin n) (a : ℝ),
      HasDerivAt (fun s : ℝ => ω (fun k => x k + s * v k) i j)
        (∑ k, v k * D (fun l => x l + a * v l) i j k) a)
    (x v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun s : ℝ => moserRadialPrimitive ω (fun k => x k + s * v k) j)
      (∫ t in (0 : ℝ)..1, t * ((∑ i, v i * ω (fun k => t * x k) i j) +
        ∑ i, x i * (∑ k, (t * v k) * D (fun l => t * x l) i j k))) 0 := by
  let F (a t : ℝ) : ℝ :=
    t * ∑ i, (x i + a * v i) * ω (fun k => t * (x k + a * v k)) i j
  let F' (a t : ℝ) : ℝ :=
    t * ((∑ i, v i * ω (fun k => t * (x k + a * v k)) i j) +
      ∑ i, (x i + a * v i) * (∑ k, (t * v k) * D (fun l => t * (x l + a * v l)) i j k))
  have hCoordinate (a t : ℝ) (i : Fin n) :
      HasDerivAt (fun s => ω (fun k => t * (x k + s * v k)) i j)
        (∑ k, (t * v k) * D (fun l => t * (x l + a * v l)) i j k) a := by
    simpa only [mul_add, mul_left_comm t] using hω (fun k => t * x k) (fun k => t * v k) i j a
  have hd (a t : ℝ) : HasDerivAt (fun s => F s t) (F' a t) a := by
    have hTerm (i : Fin n) :
        HasDerivAt (fun s => (x i + s * v i) * ω (fun k => t * (x k + s * v k)) i j)
          (v i * ω (fun k => t * (x k + a * v k)) i j +
            (x i + a * v i) * (∑ k, (t * v k) * D (fun l => t * (x l + a * v l)) i j k)) a := by
      simpa only [one_mul] using
        ((((hasDerivAt_id' a).mul_const (v i)).const_add (x i)).fun_mul (hCoordinate a t i))
    have hSum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)).const_mul t
    simpa only [F, F', Finset.sum_add_distrib] using hSum
  have hF (a : ℝ) : Continuous (F a) := by
    unfold F
    apply Continuous.mul continuous_id
    refine continuous_finsetSum (f := fun i t =>
      (x i + a * v i) * ω (fun k => t * (x k + a * v k)) i j) Finset.univ ?_
    intro i _
    exact continuous_const.mul ((hc i j).comp
      (continuous_pi fun k => continuous_id.mul continuous_const))
  have hParam : Continuous (fun p : ℝ × ℝ => fun k : Fin n => p.2 * (x k + p.1 * v k)) :=
    continuous_pi fun k => continuous_snd.mul (continuous_const.add (continuous_fst.mul continuous_const))
  have hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    unfold F'
    apply Continuous.mul continuous_snd
    apply Continuous.add
    · refine continuous_finsetSum (f := fun i (p : ℝ × ℝ) =>
        v i * ω (fun k => p.2 * (x k + p.1 * v k)) i j) Finset.univ ?_
      intro i _
      exact continuous_const.mul ((hc i j).comp hParam)
    · refine continuous_finsetSum (f := fun i (p : ℝ × ℝ) =>
        (x i + p.1 * v i) * ∑ k, p.2 * v k * D (fun l => p.2 * (x l + p.1 * v l)) i j k)
        Finset.univ ?_
      intro i _
      apply Continuous.mul (continuous_const.add (continuous_fst.mul continuous_const))
      refine continuous_finsetSum (f := fun k (p : ℝ × ℝ) =>
        p.2 * v k * D (fun l => p.2 * (x l + p.1 * v l)) i j k) Finset.univ ?_
      intro k _
      exact (continuous_snd.mul continuous_const).mul ((hDc i j k).comp hParam)
  have hCompact := (isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hF'.continuousOn
  have hF'0 : Continuous (F' 0) := by
    let edge (t : ℝ) : ℝ × ℝ := (0, t)
    have hEdge : Continuous edge := by unfold edge; fun_prop
    change Continuous ((fun p : ℝ × ℝ => F' p.1 p.2) ∘ edge)
    exact hF'.comp hEdge
  have hNeighborhood : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 0 :=
    Metric.closedBall_mem_nhds 0 one_pos
  have hBound (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1)
      (a : ℝ) (ha : a ∈ Metric.closedBall (0 : ℝ) 1) : ‖F' a t‖ ≤ C := by
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le zero_le_one] at ht'
    exact hC (a, t) ⟨ha, ht'⟩
  have hInt := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := F) (F' := F') (x₀ := 0) (bound := fun _ => C)
    hNeighborhood
    (Eventually.of_forall fun a => (hF a).aestronglyMeasurable)
    ((hF 0).intervalIntegrable _ _) hF'0.aestronglyMeasurable
    (ae_of_all _ hBound) intervalIntegrable_const
    (ae_of_all _ fun t _ a _ => hd a t)
  simpa only [moserRadialPrimitive, F, F', zero_mul, add_zero] using hInt.2
/-- Exterior differentiation of the radial primitive recovers the closed form. -/
theorem moser_radial_primitive_exterior {n : ℕ}
    (ω : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (D : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (hc : ∀ i j, Continuous (fun p => ω p i j))
    (hDc : ∀ i j k, Continuous (fun p => D p i j k))
    (hω : ∀ (x v : Fin n → ℝ) (i j : Fin n) (a : ℝ),
      HasDerivAt (fun s : ℝ => ω (fun k => x k + s * v k) i j)
        (∑ k, v k * D (fun l => x l + a * v l) i j k) a)
    (hAlt : ∀ p i j, ω p i j = -ω p j i)
    (hClosed : ∀ p i j k, D p i j k - D p i k j = D p k j i)
    (x : Fin n → ℝ) (k j : Fin n) :
    deriv (fun s : ℝ => moserRadialPrimitive ω (fun i => x i + s * moserCoordinateVector k i) j) 0 -
      deriv (fun s : ℝ => moserRadialPrimitive ω (fun i => x i + s * moserCoordinateVector j i) k) 0 =
      ω x k j := by
  have hBasis (a : Fin n) (g : Fin n → ℝ) :
      (∑ i, moserCoordinateVector a i * g i) = g a := by
    classical
    simp only [moserCoordinateVector, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  let p := fun t : ℝ => fun i : Fin n => t * x i
  let B (i l : Fin n) (t : ℝ) :=
    t * (ω (p t) i l + ∑ a, x a * (t * D (p t) a l i))
  have hPartial (i l : Fin n) :
      deriv (fun s : ℝ => moserRadialPrimitive ω
        (fun a => x a + s * moserCoordinateVector i a) l) 0 =
        ∫ t in (0 : ℝ)..1, B i l t := by
    rw [(moser_radial_primitive_line ω D hc hDc hω x (moserCoordinateVector i) l).deriv]
    apply intervalIntegral.integral_congr
    intro t _
    have hInner (a : Fin n) :
        (∑ b, (t * moserCoordinateVector i b) * D (p t) a l b) = t * D (p t) a l i := by
      calc
        _ = ∑ b, moserCoordinateVector i b * (t * D (p t) a l b) := by
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := hBasis i (fun b => t * D (p t) a l b)
    change t * ((∑ a, moserCoordinateVector i a * ω (p t) a l) +
        ∑ a, x a * (∑ b, (t * moserCoordinateVector i b) * D (p t) a l b)) = B i l t
    simp only [B, hBasis, hInner]
  have hp : Continuous p := continuous_pi fun i => continuous_id.mul continuous_const
  have hB (i l : Fin n) : Continuous (B i l) := by
    unfold B
    apply Continuous.mul continuous_id
    apply Continuous.add ((hc i l).comp hp)
    refine continuous_finsetSum (f := fun a t => x a * (t * D (p t) a l i)) Finset.univ ?_
    intro a _
    exact continuous_const.mul (continuous_id.mul ((hDc a l i).comp hp))
  rw [hPartial k j, hPartial j k,
    ← intervalIntegral.integral_sub (hB k j |>.intervalIntegrable _ _) (hB j k |>.intervalIntegrable _ _)]
  have hDilation (t : ℝ) :
      HasDerivAt (fun s => s ^ 2 * ω (p s) k j) (B k j t - B j k t) t := by
    have hLine : HasDerivAt (fun s => ω (p s) k j) (∑ a, x a * D (p t) k j a) t := by
      simpa only [p, Pi.zero_apply, zero_add] using hω (0 : Fin n → ℝ) x k j t
    refine (((hasDerivAt_id' t).pow 2).fun_mul hLine).congr_deriv ?_
    have hDifference :
        (∑ a, x a * (t * D (p t) a j k)) - ∑ a, x a * (t * D (p t) a k j) =
          t * ∑ a, x a * D (p t) k j a := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [show x a * (t * D (p t) a j k) - x a * (t * D (p t) a k j) =
        t * (x a * (D (p t) a j k - D (p t) a k j)) by ring, hClosed]
    dsimp [B]
    rw [show ω (p t) j k = -ω (p t) k j from hAlt _ _ _]
    calc
      _ = t * (2 * ω (p t) k j + t * ∑ a, x a * D (p t) k j a) := by ring
      _ = _ := by rw [← hDifference]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDilation t)
    (((hB k j).sub (hB j k)).intervalIntegrable _ _)]
  simp [p]

end Coelestis.ClassicalMechanics
