import Coelestis.Elasticity.DislocationPileUpExteriorStress
import Coelestis.Elasticity.DislocationPileUpWeakContinuum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# EA-13 · Exterior stress in the continuum limit of an equilibrated pile-up

At distance `A N s / (2 τ)` ahead of a pinned leader with `N` mobile
dislocations, the resolved shear relative to the applied shear converges to
`√(1 + 4 / s)` at every fixed `s > 0`. Separating the pin gives a finite
correction `2 / (N s)`. The mobile sum converges by the bounded continuous
test theorem, and a rational substitution evaluates the continuum integral.
This is a fixed-scaled-distance limit on the original slip line.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.Elasticity

private noncomputable def exteriorSubstitution (t : ℝ) : ℝ := 4 * t ^ 2 / (1 + t ^ 2)

private lemma exteriorSubstitution_image :
    exteriorSubstitution '' Ioi 0 = Ioo 0 4 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : 0 < t := ht
    unfold exteriorSubstitution
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 1 + t ^ 2)).2 ?_⟩
    linarith
  · intro hu
    have hu' : 0 < u ∧ u < 4 := hu
    have hden : 0 < 4 - u := sub_pos.mpr hu'.2
    have hq : 0 < u / (4 - u) := div_pos hu'.1 hden
    refine ⟨Real.sqrt (u / (4 - u)), Real.sqrt_pos.2 hq, ?_⟩
    unfold exteriorSubstitution
    rw [Real.sq_sqrt hq.le]
    have hn : 1 + u / (4 - u) ≠ 0 := by positivity
    field_simp [hden.ne', hn] <;> ring

private lemma exteriorSubstitution_inj : InjOn exteriorSubstitution (Ioi 0) := by
  intro t ht w hw heq
  have ht' : 0 < t := ht
  have hw' : 0 < w := hw
  have htden : 0 < 1 + t ^ 2 := by positivity
  have hwden : 0 < 1 + w ^ 2 := by positivity
  unfold exteriorSubstitution at heq
  have hcross := (div_eq_div_iff htden.ne' hwden.ne').1 heq
  have hsq : t ^ 2 = w ^ 2 := by linarith only [hcross]
  exact (sq_eq_sq₀ ht'.le hw'.le).mp hsq

private lemma exteriorSubstitution_deriv (t : ℝ) :
    HasDerivAt exteriorSubstitution (8 * t / (1 + t ^ 2) ^ 2) t := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have ht : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    simpa only [Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one] using
      hasDerivAt_pow 2 t
  refine ((ht.const_mul 4).div (ht.const_add 1) hden.ne').congr_deriv ?_
  ring

private lemma exteriorSubstitution_density (t : ℝ) (ht : 0 < t) :
    pileUpDensity 4 (exteriorSubstitution t) = t⁻¹ := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsub : 0 < 4 * t ^ 2 / (1 + t ^ 2) := by positivity
  unfold pileUpDensity exteriorSubstitution
  rw [show (4 - 4 * t ^ 2 / (1 + t ^ 2)) / (4 * t ^ 2 / (1 + t ^ 2)) =
      (t⁻¹) ^ 2 by
    field_simp [ht.ne', hden.ne', hsub.ne'] <;> ring]
  exact Real.sqrt_sq (inv_nonneg.mpr ht.le)

/-- The normalized continuum density applied to the reciprocal exterior kernel. -/
theorem pileUp_continuum_exterior_kernel (s : ℝ) (hs : 0 < s) :
    pileUpContinuumTest (fun u => (s + max u 0)⁻¹) =
      (Real.sqrt (1 + 4 / s) - 1) / 2 := by
  let c : ℝ := Real.sqrt (1 + 4 / s)
  have hcarg : 0 < 1 + 4 / s := by positivity
  have hc : 0 < c := Real.sqrt_pos.2 hcarg
  have hc2 : s * c ^ 2 = s + 4 := by
    dsimp [c]
    rw [Real.sq_sqrt hcarg.le]
    field_simp
  let f : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  have hf : Integrable f := integrable_inv_one_add_sq
  have hfc : Integrable (fun t => f (c * t)) :=
    (integrable_comp_mul_left_iff f hc.ne').2 hf
  have hfi : (∫ t in Ioi (0 : ℝ), f t) = Real.pi / 2 := by
    simp [f]
  have hfci : (∫ t in Ioi (0 : ℝ), f (c * t)) = c⁻¹ * (Real.pi / 2) := by
    simpa only [mul_zero, smul_eq_mul, hfi] using integral_comp_mul_left_Ioi f 0 hc
  have hsub :
      (∫ u in Ioo (0 : ℝ) 4, (s + max u 0)⁻¹ * pileUpDensity 4 u) =
        ∫ t in Ioi (0 : ℝ), (-2 : ℝ) * f t + (2 * c ^ 2) * f (c * t) := by
    rw [← exteriorSubstitution_image, integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (fun t _ => (exteriorSubstitution_deriv t).hasDerivWithinAt)
      exteriorSubstitution_inj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have htden : 0 < 1 + t ^ 2 := by positivity
    have hcden : 0 < 1 + (c * t) ^ 2 := by positivity
    have hjac : 0 < 8 * t / (1 + t ^ 2) ^ 2 := by positivity
    have hp : 0 < exteriorSubstitution t := by
      unfold exteriorSubstitution
      positivity
    dsimp only
    rw [abs_of_pos hjac, smul_eq_mul, exteriorSubstitution_density t ht',
      max_eq_left hp.le]
    have hfactor : s + exteriorSubstitution t = s * (1 + (c * t) ^ 2) / (1 + t ^ 2) := by
      unfold exteriorSubstitution
      field_simp [htden.ne']
      linear_combination -t ^ 2 * hc2
    rw [hfactor]
    dsimp only [f]
    let denominator : ℝ := s * (1 + t ^ 2) * (1 + (c * t) ^ 2)
    have hnum : (8 : ℝ) = 2 * s * c ^ 2 - 2 * s := by linarith only [hc2]
    calc
      _ = 8 / denominator := by
        dsimp only [denominator]
        field_simp [ht'.ne', htden.ne', hcden.ne', hs.ne']
      _ = (2 * s * c ^ 2 - 2 * s) / denominator := by rw [← hnum]
      _ = _ := by
        dsimp only [denominator]
        field_simp [htden.ne', hcden.ne', hs.ne'] <;> ring
  unfold pileUpContinuumTest
  rw [hsub, integral_add (hf.integrableOn.const_mul _) (hfc.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, hfi, hfci]
  change (1 / (2 * Real.pi)) * (-2 * (Real.pi / 2) +
    2 * c ^ 2 * (c⁻¹ * (Real.pi / 2))) = (c - 1) / 2
  field_simp [Real.pi_ne_zero, hc.ne'] <;> ring

/-- Finite resolved shear at the scaled exterior probe, with the pin separated. -/
theorem discretePileUp_exterior_scaled_eq {n : ℕ} (x : Fin (n + 2) → ℝ)
    (A τ s : ℝ) (hA : 0 < A) (hτ : 0 < τ) (hs : 0 < s) (hx : StrictMono x) :
    discretePileUpExteriorStress x A τ (A * ((n : ℝ) + 1) * s / (2 * τ)) / τ =
      1 + 2 / (((n : ℝ) + 1) * s) +
        2 * pileUpEmpiricalTest x A τ (fun u => (s + max u 0)⁻¹) := by
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := A * N / (2 * τ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hNscale : (A / τ) * L⁻¹ = 2 / N := by
    dsimp [L]
    field_simp [hN.ne', hA.ne', hτ.ne']
  have hdist : A * N * s / (2 * τ) = L * s := by dsimp [L]; ring
  have hcoord (i : Fin (n + 1)) :
      x i.succ - x 0 = L * pileUpNormalizedPosition x A τ i := by
    unfold L pileUpNormalizedPosition pileUpScaledPosition
    change _ = A * N / (2 * τ) * ((2 * τ / A * (x i.succ - x 0)) / N)
    field_simp [hN.ne', hA.ne', hτ.ne']
  have hncoord (i : Fin (n + 1)) : 0 ≤ pileUpNormalizedPosition x A τ i := by
    apply nonneg_of_mul_nonneg_right _ hL
    rw [← hcoord]
    exact sub_nonneg.mpr (hx.monotone (Fin.zero_le _))
  have hterm (i : Fin (n + 1)) :
      (L * s + (x i.succ - x 0))⁻¹ =
        L⁻¹ * (s + max (pileUpNormalizedPosition x A τ i) 0)⁻¹ := by
    rw [hcoord, max_eq_left (hncoord i), ← mul_add, mul_inv_rev, mul_comm]
  unfold discretePileUpExteriorStress pileUpEmpiricalTest
  change (τ + A * ∑ i : Fin (n + 2),
    (A * N * s / (2 * τ) + (x i - x 0))⁻¹) / τ =
      1 + 2 / (N * s) + 2 * ((∑ i : Fin (n + 1),
        (s + max (pileUpNormalizedPosition x A τ i) 0)⁻¹) / N)
  rw [hdist, Fin.sum_univ_succ]
  simp only [sub_self, add_zero, hterm, ← Finset.mul_sum, mul_inv_rev]
  calc
    _ = 1 + ((A / τ) * L⁻¹) *
        (s⁻¹ + ∑ i : Fin (n + 1), (s + max (pileUpNormalizedPosition x A τ i) 0)⁻¹) := by
      field_simp [hτ.ne']
    _ = _ := by rw [hNscale]; field_simp [hN.ne', hs.ne'] <;> ring

/-- The actual equilibrated discrete exterior stress has the square-root continuum profile. -/
theorem discretePileUp_exterior_stress_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ s : ℝ) (hA : 0 < A) (hτ : 0 < τ) (hs : 0 < s)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0) :
    Tendsto (fun n => discretePileUpExteriorStress (x n) A τ
      (A * ((n : ℝ) + 1) * s / (2 * τ)) / τ) atTop (𝓝 (Real.sqrt (1 + 4 / s))) := by
  have hpos (u : ℝ) : 0 < s + max u 0 := add_pos_of_pos_of_nonneg hs (le_max_right _ _)
  have hf : Continuous (fun u : ℝ => (s + max u 0)⁻¹) :=
    (continuous_const.add (continuous_id.max continuous_const)).inv₀ fun u => (hpos u).ne'
  have hb (u : ℝ) : |(s + max u 0)⁻¹| ≤ s⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hpos u).le)]
    exact inv_anti₀ hs (le_add_of_nonneg_right (le_max_right u 0))
  have hweak :=
    discretePileUp_bounded_continuous_test_tendsto x A τ hA hτ hx hbal _ hf (s⁻¹) hb
  rw [pileUp_continuum_exterior_kernel s hs] at hweak
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpin : Tendsto (fun n : ℕ => 2 / (((n : ℝ) + 1) * s)) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp hN).const_mul (2 / s)
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn, hs.ne']
  have hlim := (hpin.const_add 1).add (hweak.const_mul 2)
  rw [show 1 + 0 + 2 * ((Real.sqrt (1 + 4 / s) - 1) / 2) =
    Real.sqrt (1 + 4 / s) by ring] at hlim
  exact hlim.congr fun n => (discretePileUp_exterior_scaled_eq (x n) A τ s hA hτ hs (hx n)).symm

end Coelestis.Elasticity
