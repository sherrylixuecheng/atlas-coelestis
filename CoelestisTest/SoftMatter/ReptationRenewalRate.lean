import Coelestis.SoftMatter.ReptationRenewalRate

/-! PS-11 · a deterministic renewal process on a one-point probability space:
every tube renewal takes time `1/2` and carries squared-step reward `1`, so
the completed count at time `t` is `⌊2t⌋`. With `N = a = b = ζ = θ = 1` the
midpoint exit mean is `u 1 = 1/2`, and the long-time rate is `1/3`. -/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private noncomputable def u (i : ℕ) : ℝ := (1 / 2) * (i : ℝ) * (2 - i)

private theorem testExit : IsTubeExitMean 2 (1 ^ 2 * 1 * (1 : ℝ) / (2 * 1)) u := by
  apply (tubeExitMean_iff 2 (by omega) _ _).mpr
  intro i _
  norm_num [u]

/-- Successive epochs `k/2` bracket every nonnegative time with `k = ⌊2t⌋`. -/
private theorem halfClock : ∀ᵐ _ω ∂(Measure.dirac ()), (∀ _i : ℕ, (0 : ℝ) ≤ 1 / 2) ∧
    ∀ᶠ t : ℝ in atTop, (∑ _i ∈ Finset.range ⌊2 * t⌋₊, (1 / 2 : ℝ)) ≤ t ∧
      t < ∑ _i ∈ Finset.range (⌊2 * t⌋₊ + 1), (1 / 2 : ℝ) := by
  refine ae_of_all _ (fun _ => ⟨fun _ => by norm_num, ?_⟩)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hle := Nat.floor_le (show (0 : ℝ) ≤ 2 * t by linarith)
  have hlt := Nat.lt_floor_add_one (2 * t)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  constructor <;> linarith

/-- Witness for the renewal-reward theorem; known answer `1 / (6 · 1/2) = 1/3`. -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun t : ℝ =>
      (∑ _i ∈ Finset.range ⌊2 * t⌋₊, (1 : ℝ)) / (6 * t)) atTop (𝓝 (1 / 3)) := by
  have h := tube_renewal_reward_rate (μ := Measure.dirac ())
    (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 : ℝ))
    (fun (t : ℝ) (_ : Unit) => ⌊2 * t⌋₊)
    (integrable_const _) (integrable_const _)
    (fun _ _ _ => indepFun_const_left (1 / 2 : ℝ) (fun _ : Unit => (1 / 2 : ℝ)))
    (fun _ _ _ => indepFun_const_left (1 : ℝ) (fun _ : Unit => (1 : ℝ)))
    (fun _ => IdentDistrib.refl aemeasurable_const)
    (fun _ => IdentDistrib.refl aemeasurable_const)
    (by norm_num [integral_dirac]) halfClock
  refine h.mono fun _ hω => ?_
  convert hω using 2 <;> norm_num [integral_dirac]

/-- Witness for the inverse-square law: the deterministic clock is matched to
the fixed-tube exit mean `u 1 = 1/2` and the one-step ideal coil `b² = 1`;
known answer `θ b² / (3 a² ζ N²) = 1/3`. -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun t : ℝ =>
      (∑ _i ∈ Finset.range ⌊2 * t⌋₊, (1 : ℝ)) / (6 * t)) atTop (𝓝 (1 / 3)) := by
  have h := reptation_long_time_inverse_square (μ := Measure.dirac ()) (E := ℝ) (N := 1)
    (by omega) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) u testExit
    (fun (_ : Fin 1) (_ : Unit) => (1 : ℝ))
    (by intro i j; simp)
    (by
      intro i j
      have hij : i = j := Subsingleton.elim i j
      simp [hij, real_inner_self_eq_norm_sq])
    (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 : ℝ))
    (fun (t : ℝ) (_ : Unit) => ⌊2 * t⌋₊)
    (integrable_const _) (integrable_const _)
    (fun _ _ _ => indepFun_const_left (1 / 2 : ℝ) (fun _ : Unit => (1 / 2 : ℝ)))
    (fun _ _ _ => indepFun_const_left (1 : ℝ) (fun _ : Unit => (1 : ℝ)))
    (fun _ => IdentDistrib.refl aemeasurable_const)
    (fun _ => IdentDistrib.refl aemeasurable_const)
    (by norm_num [integral_dirac, u])
    (by norm_num [integral_dirac])
    halfClock
  refine h.mono fun _ hω => ?_
  convert hω using 2 <;> norm_num

end CoelestisTest.SoftMatter
