import Mathlib
import Coelestis.GeneralRelativity.ConformalADMBoxFlux

/-!
# GR-58 · Removing the conformal boundary weight in the ADM mass limit (part of GR-16)

For each coordinate boundary, use a finite collection of signed outward
gradient densities, integrated against a shared face measure. Assume the
absolute flux sums stay bounded and the weight u³ converges uniformly to
one on these faces. The exact u³-weighted mass flux and its linearized
counterpart then have the same limit. This is the boundary-error step;
asymptotic estimates, the geometric curvature identity and nonconformal
metrics lie outside it.
-/

section

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter MeasureTheory
open scoped Topology
/-- Quantitative control of one weighted flux error by its absolute flux. -/
theorem conformal_weighted_face_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w f : X → ℝ) (η : ℝ)
    (hf : Integrable f μ) (hwf : Integrable (fun x => w x * f x) μ)
    (hWeight : ∀ᵐ x ∂μ, |w x - 1| ≤ η) :
    |(∫ x, w x * f x ∂μ) - (∫ x, f x ∂μ)| ≤ η * ∫ x, |f x| ∂μ := by
  rw [← integral_sub hwf hf, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae
    (hwf.sub hf).abs (hf.abs.const_mul η) ?_)
  filter_upwards [hWeight] with x hx
  change |w x * f x - f x| ≤ η * |f x|
  rw [show w x * f x - f x = (w x - 1) * f x by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- A uniform boundary error tending to zero transfers the ADM flux limit. -/
theorem conformal_weighted_flux_limit (exactFlux linearFlux η : ℕ → ℝ) (C mass : ℝ)
    (hWeight : Tendsto η atTop (𝓝 0))
    (hError : ∀ n, |exactFlux n - linearFlux n| ≤ η n * C)
    (hLinear : Tendsto linearFlux atTop (𝓝 mass)) :
    Tendsto exactFlux atTop (𝓝 mass) := by
  have hUpper : Tendsto (fun n => η n * C) atTop (𝓝 0) := by
    simpa using hWeight.mul (tendsto_const_nhds (x := C))
  have hErrorZero : Tendsto (fun n => exactFlux n - linearFlux n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hUpper
    simpa [Real.norm_eq_abs] using hError n
  simpa only [zero_add, sub_add_cancel] using hErrorZero.add hLinear

end Coelestis.GeneralRelativity

end

/-!
# GR-58 · Nonnegative exact ADM cube-flux limit for a conformal metric (part of GR-16)

For the Cartesian metric u⁴δ the exact ADM integrand is −8u³∂ᵢu.
Here u is differentiable, its partial derivatives are differentiable,
and its Euclidean Laplacian is integrable and nonpositive. Assume u³
tends uniformly to one on the expanding cube faces and the gradient
there is O((1+n)⁻²). The actual weighted cube flux converges to the
nonnegative integral of −Δu/(2π). The general positive mass theorem,
its rigidity, and conversion from geometric scalar curvature and from
spherical ADM fluxes are separate.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter Set MeasureTheory
open scoped Topology

/-- Exact conformal ADM boundary integral on a cube of radius n. -/
noncomputable def conformalCubeAdmMass (u : (Fin 3 → ℝ) → ℝ) (n : ℕ) : ℝ :=
  -conformalBoxFlux (fun i x => (u x) ^ 3 * conformalPartial u i x)
    (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) / (2 * Real.pi)
/-- The exact conformal cube flux has a nonnegative limit under Cartesian decay. -/
theorem conformal_cartesian_positive_mass (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hSuper : ∀ x, conformalLaplacian u x ≤ 0)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) ∧
    Tendsto (conformalCubeAdmMass u) atTop (𝓝 (-(∫ x, conformalLaplacian u x) / (2 * Real.pi))) := by
  obtain ⟨hPos, hLinear⟩ := conformal_linearized_mass_limit u hDiff hInt hSuper
  refine ⟨hPos, ?_⟩
  apply conformal_weighted_flux_limit (conformalCubeAdmMass u) _ η (12 * A / Real.pi)
    _ hLimit _ hLinear
  intro n
  let r : ℝ := n
  let Q : Set (Fin 2 → ℝ) := Icc (fun _ => -r) (fun _ => r)
  have hr : 0 ≤ r := Nat.cast_nonneg n
  have hside : (fun _ : Fin 2 => -r) ≤ (fun _ => r) := fun _ => by linarith
  have hvol : volume.real Q = (2 * r) ^ 2 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal hside]
    simp [Fin.prod_univ_two] <;> ring
  have hfin : volume Q < ⊤ := by
    simp [Q, Real.volume_Icc_pi, ENNReal.ofReal_lt_top]
  let F := conformalPartial u
  let G : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x => (u x) ^ 3 * F i x
  let E : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x => G i x - F i x
  have hContFace (i : Fin 3) (s : ℝ) :
      Continuous (fun y : Fin 2 → ℝ => (i.insertNth s y : Fin 3 → ℝ)) :=
    continuous_const.finInsertNth (A := fun _ => ℝ) i continuous_id
  have hFaceSub (i : Fin 3) (s : ℝ) :
      (∫ y in Q, G i (i.insertNth s y)) -
          (∫ y in Q, F i (i.insertNth s y)) =
        ∫ y in Q, E i (i.insertNth s y) := by
    symm
    have hFc : Continuous (F i) := (hDiff i).continuous
    have hGc : Continuous (G i) := (hu.continuous.pow 3).mul hFc
    apply integral_sub
    · exact (hGc.comp (hContFace i s)).continuousOn.integrableOn_compact isCompact_Icc
    · exact (hFc.comp (hContFace i s)).continuousOn.integrableOn_compact isCompact_Icc
  have hFaceError (i : Fin 3) (s : ℝ) (hs : |s| = r) :
      |∫ y in Q, E i (i.insertNth s y)| ≤ 4 * A * η n := by
    have hPoint (y : Fin 2 → ℝ) (hy : y ∈ Q) :
        ‖E i (i.insertNth s y)‖ ≤ η n * (A / (1 + r) ^ 2) := by
      obtain ⟨hWeight, hGrad⟩ := hFace n i s hs y hy
      dsimp [E, G]
      rw [show (u (i.insertNth s y)) ^ 3 * F i (i.insertNth s y) -
          F i (i.insertNth s y) =
          ((u (i.insertNth s y)) ^ 3 - 1) * F i (i.insertNth s y) by ring,
        abs_mul]
      exact mul_le_mul hWeight hGrad (abs_nonneg _) (hη n)
    have hSet := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := Q) hfin
      (f := fun y => E i (i.insertNth s y)) (Eventually.of_forall hPoint)
    rw [Real.norm_eq_abs, hvol] at hSet
    refine hSet.trans ?_
    have hR : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    have hDen : 0 < (1 + r) ^ 2 := by positivity
    calc
      _ = (4 * A * η n) * (r ^ 2 / (1 + r) ^ 2) := by ring
      _ ≤ (4 * A * η n) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hDen).2 (by simpa using hR))
          (mul_nonneg (mul_nonneg (by norm_num) hA) (hη n))
      _ = _ := mul_one _
  have hFlux :
      |conformalBoxFlux G (fun _ => -r) (fun _ => r) -
        conformalBoxFlux F (fun _ => -r) (fun _ => r)| ≤ 24 * A * η n := by
    unfold conformalBoxFlux
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin 3, 8 * A * η n := by
        apply Finset.sum_le_sum
        intro i _
        change |((∫ y in Q, G i (i.insertNth r y)) - (∫ y in Q, G i (i.insertNth (-r) y))) -
            ((∫ y in Q, F i (i.insertNth r y)) - (∫ y in Q, F i (i.insertNth (-r) y)))| ≤
            8 * A * η n
        have hplus := hFaceError i r (abs_of_nonneg hr)
        have hminus := hFaceError i (-r) (by rw [abs_neg, abs_of_nonneg hr])
        rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring,
          hFaceSub, hFaceSub]
        exact (abs_sub _ _).trans (by linarith)
      _ = _ := by simp [Fin.sum_univ_three] <;> ring
  change |(-conformalBoxFlux G (fun _ => -r) (fun _ => r)) / (2 * Real.pi) -
    (-conformalBoxFlux F (fun _ => -r) (fun _ => r)) / (2 * Real.pi)| ≤
      η n * (12 * A / Real.pi)
  rw [← sub_div, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring,
    abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact (div_le_div_of_nonneg_right hFlux (by positivity)).trans_eq (by ring)

end Coelestis.GeneralRelativity
