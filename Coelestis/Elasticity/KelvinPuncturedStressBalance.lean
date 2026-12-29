import Coelestis.Elasticity.KelvinExactTraction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# EA-21 · Kelvin Lamé stress and punctured-domain weak balance

The Lamé stress is formed from Fréchet derivatives of the actual Kelvin
displacement in three-dimensional Euclidean space. Its radial trace agrees
with the previously computed traction. Off the pole, the stress row has
zero divergence under the Lamé relation. Consequently the stress integrates
to zero against the arbitrary gradient of a compactly supported C¹ test
whose support avoids the pole.

The two-boundary formula for general tests on a sharp annulus
requires a separate limiting argument with cutoffs at both radii.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => ({0}ᶜ : Set E₃)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

/-- Cartesian Lamé stress computed from Fréchet derivatives of the Kelvin displacement. -/
noncomputable def kelvinFrechetStress (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (x : E₃) (i j : Fin 3) : ℝ :=
  let D (k l : Fin 3) := fderiv ℝ
    (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) k) x (e₃ l)
  (lam * delta i j) * (∑ k, D k k) + μ * (D i j + D j i)

open Filter
open scoped Topology

private lemma isOpen_punctured : IsOpen P₃ := isClosed_singleton.isOpen_compl

private lemma positive_coordinate_square_sum (x : E₃) (hx : x ≠ 0) : 0 < ∑ j, x j ^ 2 := by
  simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma kelvin_displacement_contDiffOn (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    ContDiffOn ℝ 2 (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) i) P₃ := by
  have hc (j : Fin 3) : ContDiff ℝ 2 (fun y : E₃ => y j) := by
    let c : E₃ →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) j
    exact c.contDiff
  have hs : ContDiff ℝ 2 (fun y : E₃ => ∑ j, y j ^ 2) :=
    ContDiff.sum fun j _ => (hc j).pow 2
  have hpos (y : E₃) (hy : y ∈ P₃) : 0 < ∑ j, y j ^ 2 :=
    positive_coordinate_square_sum y hy
  have hw : ContDiffOn ℝ 2 (fun y : E₃ => kelvinInvRadius (fun p => y p)) P₃ :=
    (hs.contDiffOn.sqrt fun y hy => (hpos y hy).ne').inv
      (fun y hy => (Real.sqrt_pos.2 (hpos y hy)).ne')
  have hd : ContDiff ℝ 2 (fun y : E₃ => ∑ j, y j * F j) :=
    ContDiff.sum fun j _ => (hc j).mul contDiff_const
  simp only [kelvinDisplacement, div_eq_mul_inv]
  exact (((contDiffOn_const.mul hw).add
    (((hc i).contDiffOn.mul hd.contDiffOn).mul (hw.pow 3))).mul contDiffOn_const)

private lemma kelvin_component_partial_contDiffOn (μ ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun x : E₃ => fderiv ℝ
      (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) i) x (e₃ j)) P₃ :=
  ((kelvin_displacement_contDiffOn μ ν F i).fderiv_of_isOpen isOpen_punctured (by norm_num)).clm_apply
    contDiffOn_const

private lemma kelvin_stress_contDiffOn (μ lam ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun x : E₃ => kelvinFrechetStress μ lam ν F x i j) P₃ := by
  unfold kelvinFrechetStress
  exact (contDiffOn_const.mul (ContDiffOn.sum fun k _ =>
    kelvin_component_partial_contDiffOn μ ν F k k)).add
      (contDiffOn_const.mul ((kelvin_component_partial_contDiffOn μ ν F i j).add
        (kelvin_component_partial_contDiffOn μ ν F j i)))

private lemma fderiv_coordinate_eq_kelvinPartial (f : (Fin 3 → ℝ) → ℝ) (x : E₃) (j : Fin 3)
    (hf : DifferentiableAt ℝ (fun y : E₃ => f (fun k => y k)) x) :
    fderiv ℝ (fun y : E₃ => f (fun k => y k)) x (e₃ j) =
      kelvinPartial f j (fun k => x k) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • e₃ j) (e₃ j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e₃ j)).const_add x
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have heq : (fun y : E₃ => f (fun k => y k)) ∘ (fun t : ℝ => x + t • e₃ j) =
      fun t => f (kelvinTranslate (fun k => x k) j t) := by
    funext t
    change f (fun k => (x + t • e₃ j) k) = f (kelvinTranslate (fun k => x k) j t)
    apply congrArg f
    funext k
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      kelvinTranslate, mul_ite, mul_one, mul_zero]
  rw [heq] at hd
  exact hd.deriv.symm

private lemma kelvin_first_partial_at (μ ν : ℝ) (F : Fin 3 → ℝ)
    (x : E₃) (hx : x ≠ 0) (i j : Fin 3) :
    fderiv ℝ (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) i) x (e₃ j) =
      kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j (fun p => x p) :=
  fderiv_coordinate_eq_kelvinPartial (fun y => kelvinDisplacement μ ν F y i) x j
    ((kelvin_displacement_contDiffOn μ ν F i).differentiableOn (by norm_num) x hx
      |>.differentiableAt (isOpen_punctured.mem_nhds hx))

private lemma kelvin_second_partial_at (μ ν : ℝ) (F : Fin 3 → ℝ)
    (x : E₃) (hx : x ≠ 0) (i j k : Fin 3) :
    fderiv ℝ (fun z : E₃ => fderiv ℝ
        (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) i) z (e₃ j)) x (e₃ k) =
      kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) k
        (fun p => x p) := by
  have hEq : (fun z : E₃ => fderiv ℝ
      (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) i) z (e₃ j)) =ᶠ[𝓝 x]
      (fun z : E₃ => kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j (fun p => z p)) := by
    filter_upwards [isOpen_punctured.mem_nhds hx] with z hz
    exact kelvin_first_partial_at μ ν F z hz i j
  have hd := ((kelvin_component_partial_contDiffOn μ ν F i j).differentiableOn (by norm_num) x hx
    |>.differentiableAt (isOpen_punctured.mem_nhds hx)).congr_of_eventuallyEq hEq.symm
  rw [hEq.fderiv_eq]
  exact fderiv_coordinate_eq_kelvinPartial _ x k hd

private lemma kelvin_mixed_partial_commute (μ ν : ℝ) (F x : Fin 3 → ℝ)
    (hx : 0 < ∑ j, x j ^ 2) (i j k : Fin 3) :
    kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) k x =
      kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) k) j x := by
  rw [kelvin_displacement_mixed_partial μ ν F x i j k hx,
    kelvin_displacement_mixed_partial μ ν F x i k j hx]
  congr 1
  simp only [kelvinHessianJet, show delta k j = delta j k by simp only [delta, eq_comm]]
  ring

/-- Contracting the Fréchet-defined Lamé stress with the outward sphere normal
gives the Kelvin traction. -/
theorem kelvin_frechet_stress_radial_trace (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hr : 0 < r) (n : sphere (0 : E₃) 1) (i : Fin 3) :
    (∑ j, kelvinFrechetStress μ lam ν F (r • n.val) i j * n.val j) =
      kelvinSphereTraction μ lam ν r F (fun j => n.val j) i := by
  have hn : ‖n.val‖ = 1 := by
    have hn' := n.property
    simpa only [mem_sphere, dist_zero_right] using hn'
  have hx : r • n.val ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  let D (k l : Fin 3) := kelvinPartial (fun y => kelvinDisplacement μ ν F y k) l
    (fun p => r * n.val p)
  simp only [kelvinFrechetStress, kelvin_first_partial_at μ ν F (r • n.val) hx,
    PiLp.smul_apply, smul_eq_mul, kelvinSphereTraction]
  change (∑ j, ((lam * delta i j) * (∑ k, D k k) + μ * (D i j + D j i)) * n.val j) =
    lam * (∑ k, D k k) * n.val i + μ * ((∑ j, D i j * n.val j) + ∑ j, D j i * n.val j)
  calc
    _ = ∑ j, ((lam * (∑ k, D k k)) * (delta i j * n.val j) +
      μ * (D i j * n.val j + D j i * n.val j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, delta, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The divergence of each Kelvin stress row vanishes at each nonzero point. -/
theorem kelvin_frechet_stress_divergence (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (x : E₃) (hx : x ≠ 0) (i : Fin 3) :
    (∑ j, fderiv ℝ (fun y : E₃ => kelvinFrechetStress μ lam ν F y i j) x (e₃ j)) = 0 := by
  let D (k l : Fin 3) (z : E₃) := fderiv ℝ
    (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) k) z (e₃ l)
  let H (k a b : Fin 3) := kelvinPartial (kelvinPartial
    (fun y => kelvinDisplacement μ ν F y k) a) b (fun p => x p)
  have hD (k l : Fin 3) : DifferentiableAt ℝ (D k l) x :=
    ((kelvin_component_partial_contDiffOn μ ν F k l).differentiableOn (by norm_num) x hx
      |>.differentiableAt (isOpen_punctured.mem_nhds hx))
  have htraceFun : (fun z : E₃ => ∑ k, D k k z) = ∑ k, D k k := by
    funext z
    simp only [Finset.sum_apply]
  have htrace : DifferentiableAt ℝ (fun z : E₃ => ∑ k, D k k z) x := by
    rw [htraceFun]
    exact DifferentiableAt.sum fun k _ => hD k k
  have htraceDeriv : fderiv ℝ (fun z : E₃ => ∑ k, D k k z) x =
      ∑ k, fderiv ℝ (D k k) x := by
    rw [htraceFun]
    exact fderiv_sum fun k _ => hD k k
  have hH (k a b : Fin 3) : fderiv ℝ (D k a) x (e₃ b) = H k a b :=
    kelvin_second_partial_at μ ν F x hx k a b
  have hcomponent (j : Fin 3) :
      fderiv ℝ (fun y : E₃ => kelvinFrechetStress μ lam ν F y i j) x (e₃ j) =
        (lam * delta i j) * (∑ k, H k k j) + μ * (H i j j + H j i j) := by
    change fderiv ℝ (fun y : E₃ => (lam * delta i j) * (∑ k, D k k y) +
      μ * (D i j y + D j i y)) x (e₃ j) = _
    have hl := htrace.hasFDerivAt.const_mul (lam * delta i j)
    have hr := ((hD i j).hasFDerivAt.add (hD j i).hasFDerivAt).const_mul μ
    have ht : HasFDerivAt (fun y : E₃ => (lam * delta i j) * (∑ k, D k k y) +
        μ * (D i j y + D j i y))
        ((lam * delta i j) • fderiv ℝ (fun z => ∑ k, D k k z) x +
          μ • (fderiv ℝ (D i j) x + fderiv ℝ (D j i) x)) x := hl.add hr
    rw [ht.fderiv, htraceDeriv]
    simp only [add_apply, smul_apply, smul_eq_mul, sum_apply, hH]
  have hsq := positive_coordinate_square_sum x hx
  have hcomm (j : Fin 3) : H j i j = H j j i :=
    kelvin_mixed_partial_commute μ ν F _ hsq j i j
  have hNav : (1 - 2 * ν) * (∑ j, H i j j) + (∑ j, H j j i) = 0 :=
    kelvin_off_pole_navier μ ν F _ hsq i
  have hcoeff : (lam + μ) * (1 - 2 * ν) = μ := by
    linear_combination hLam
  have hdelta : (∑ j, (lam * delta i j) * ∑ k, H k k j) = lam * ∑ k, H k k i := by
    simp only [mul_assoc, ← Finset.mul_sum, delta, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hcomponent, hcomm, Finset.sum_add_distrib, ← Finset.mul_sum, hdelta]
  calc
    _ = μ * (∑ j, H i j j) + (lam + μ) * (∑ j, H j j i) := by ring
    _ = ((lam + μ) * (1 - 2 * ν)) * (∑ j, H i j j) +
        (lam + μ) * (∑ j, H j j i) := by rw [hcoeff]
    _ = 0 := by linear_combination (lam + μ) * hNav

private lemma integrable_mul_of_supported_away {f g : E₃ → ℝ}
    (hf : ContinuousOn f P₃) (hg : Continuous g)
    (hcomp : HasCompactSupport g) (haway : (0 : E₃) ∉ tsupport g) :
    Integrable (fun x => f x * g x) := by
  have hc : Continuous (fun x => f x * g x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have hg0 := notMem_tsupport_iff_eventuallyEq.mp haway
      have heq : (fun x => f x * g x) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
        filter_upwards [hg0] with x hx
        change g x = (0 : ℝ) at hx
        rw [hx, mul_zero]
      exact continuousAt_const.congr heq.symm
    · exact ((hf x hx).continuousAt (isOpen_punctured.mem_nhds hx)).mul hg.continuousAt
  exact hc.integrable_of_hasCompactSupport hcomp.mul_left

/-- Weak balance for arbitrary compactly supported C¹ scalar tests off the pole. -/
theorem kelvin_punctured_stress_weak_balance (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcompact : HasCompactSupport φ) (haway : (0 : E₃) ∉ tsupport φ) (i : Fin 3) :
    (∫ x : E₃, ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) = 0 := by
  let σ (j : Fin 3) (x : E₃) := kelvinFrechetStress μ lam ν F x i j
  let g (j : Fin 3) (x : E₃) := fderiv ℝ φ x (e₃ j)
  let dσ (j : Fin 3) (x : E₃) := fderiv ℝ (σ j) x (e₃ j)
  have hσ (j : Fin 3) : ContDiffOn ℝ 1 (σ j) P₃ := kelvin_stress_contDiffOn μ lam ν F i j
  have hg (j : Fin 3) : Continuous (g j) :=
    ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const)
  have hdσ (j : Fin 3) : ContinuousOn (dσ j) P₃ :=
    ((hσ j).fderiv_of_isOpen isOpen_punctured
      (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn.clm_apply continuous_const.continuousOn
  have hleft (j : Fin 3) : Integrable (fun x : E₃ => σ j x * g j x) :=
    integrable_mul_of_supported_away (hσ j).continuousOn (hg j)
      (hcompact.fderiv_apply ℝ (e₃ j))
      (fun h => haway (tsupport_fderiv_apply_subset ℝ (e₃ j) h))
  have hright (j : Fin 3) : Integrable (fun x : E₃ => dσ j x * φ x) :=
    integrable_mul_of_supported_away (hdσ j) hφ.continuous hcompact haway
  have hIBP (j : Fin 3) : (∫ x : E₃, σ j x * g j x) = -∫ x : E₃, dσ j x * φ x := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright j) (hleft j)
      (integrable_mul_of_supported_away (hσ j).continuousOn hφ.continuous hcompact haway)
      (fun x hx => by
        have hx0 : x ≠ 0 := fun e => haway (e ▸ hx)
        exact ((hσ j).differentiableOn (by norm_num) x hx0).differentiableAt
          (isOpen_punctured.mem_nhds hx0))
      (fun x _ => hφ.differentiable (by norm_num) x)
  change (∫ x : E₃, ∑ j, σ j x * g j x) = 0
  rw [integral_finsetSum _ (fun j _ => hleft j)]
  simp_rw [hIBP, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun j _ => hright j), neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change (∑ j, dσ j x * φ x) = (0 : ℝ)
  rw [← Finset.sum_mul]
  by_cases hx : x = 0
  · have hφ0 : φ 0 = 0 := (notMem_tsupport_iff_eventuallyEq.mp haway).eq_of_nhds
    rw [hx, hφ0, mul_zero]
  · exact mul_eq_zero_of_left (kelvin_frechet_stress_divergence μ lam ν F hLam x hx i) _

end Coelestis.Elasticity
