import Coelestis.Thermodynamics.CoolingParentResourceAssembly

/-!
# TH-35 · Resource divergence for a family of finite Gibbs cooling protocols

The parent assembly `CoolingParentResourceAssembly` proves that a cooling time or a work
budget diverges as the target temperature `T → 0⁺`, but it takes the pointwise floor
`(Δ/T - βΔ)/(β·rate) ≤ t T` (resp. the work floor) as a hypothesis on an abstract function.
Here that floor hypothesis is removed: it is derived for a family of protocols, one for each
target temperature, from the finite Gibbs cooling data themselves.

Setting. A two-level system with gap `Δ > 0` and a finite bath, initially a joint Gibbs state at
inverse temperature `β > 0`. For each target temperature `T` (eventually as `T → 0⁺`) the bath
type `ι T`, its energies `E T`, and the doubly stochastic joint transition `P T` may all change;
the protocol brings the system's excited population exactly to the Gibbs value at `T`.

Results (all as `T → 0⁺`):
* `cooling_family_bandwidth_diverges`: any window `[lo T, hi T]` containing the bath energies
  has width tending to `+∞` (reuses TH-30.2);
* `cooling_family_time_diverges`: under linear access `hi T - lo T ≤ rate · t T`, the cooling time
  diverges (reuses TH-30.1 and the parent's `cooling_parent_unattainability_of_time_floor`);
* `cooling_family_bath_size_diverges`: for an additive bath of `N T` terms of width at most `J`,
  the number of terms `N T` diverges;
* `cooling_family_work_diverges`: the cap `W T` on joint energy exchanged along allowed
  transitions diverges (reuses TH-36.1 and `cooling_parent_unattainability_of_work_floor`);
* `cooling_family_time_work_diverges`: the sum of time and work caps diverges.

Not covered: d-level targets with degenerate ground spaces, baths with sublinear entropy in a
volume, general CPTP protocols, a physical derivation of the linear-access rate, and the
Masanes–Oppenheim time power law. Source: Masanes and Oppenheim, Nat. Commun. 8, 14538 (2017),
doi 10.1038/ncomms14538. Catalogue id: TH-35.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.Thermodynamics

/-- The finite Gibbs work bound `Δ/T ≤ βW + log(1 + e^{βΔ})` for an arbitrary finite bath
energy function (TH-36.1 followed by a logarithm). -/
theorem cooling_gap_over_temperature_le_work
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {β Δ W T : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 → coolingJointEnergy Δ E x - coolingJointEnergy Δ E y ≤ W)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / T ≤ β * W + Real.log (1 + Real.exp (β * Δ)) := by
  have hpop := cooling_work_population β Δ W E P hβ hP hw
  rw [hG, mul_one_div] at hpop
  have htarget :
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)) ≤ Real.exp (-Δ / T) := by
    apply div_le_self (Real.exp_pos _).le
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hlog := Real.log_le_log (by positivity) (hpop.trans htarget)
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_exp,
    neg_div] at hlog
  linarith

/-- The explicit bandwidth floor `Δ/(βT) - Δ` diverges as `T → 0⁺`. -/
theorem cooling_bandwidth_floor_diverges {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) :
    Tendsto (fun T : ℝ => Δ / (β * T) - Δ) (𝓝[>] (0 : ℝ)) atTop := by
  have h := tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-Δ)
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (div_pos hΔ hβ))
  refine h.congr fun T => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

section Family

variable {ι : ℝ → Type*} [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)]

/-- Bath bandwidth diverges: every energy window containing the bath energies of a family of
finite Gibbs cooling protocols reaching temperature `T` has width tending to `+∞`. -/
theorem cooling_family_bandwidth_diverges {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (E : ∀ T, ι T → ℝ) (P : ∀ T, Matrix (Bool × ι T) (Bool × ι T) ℝ) (lo hi : ℝ → ℝ)
    (hWindow : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ b, lo T ≤ E T b ∧ E T b ≤ hi T)
    (hP : ∀ᶠ T in 𝓝[>] (0 : ℝ), IsCoolingTransition (P T))
    (hG : ∀ᶠ T in 𝓝[>] (0 : ℝ), coolingExcitedPopulation β Δ (E T) (P T) =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Tendsto (fun T => hi T - lo T) (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (cooling_bandwidth_floor_diverges hβ hΔ)
  filter_upwards [eventually_mem_nhdsWithin, hWindow, hP, hG] with T hT hW hPT hGT
  have hT' : (0 : ℝ) < T := hT
  have h := cooling_gap_over_temperature_le (E T) (P T) hβ hΔ hW hPT hT' hGT
  have key : Δ / T / β ≤ Δ + (hi T - lo T) :=
    (div_le_iff₀ hβ).2 (by rw [mul_comm]; exact h)
  have hrw : Δ / (β * T) = Δ / T / β := by rw [div_div, mul_comm]
  linarith

/-- Cooling time diverges under linear bandwidth access, for a family of protocols. The parent's
time floor hypothesis is discharged by TH-30.1 at each target temperature. -/
theorem cooling_family_time_diverges {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hr : 0 < rate)
    (E : ∀ T, ι T → ℝ) (P : ∀ T, Matrix (Bool × ι T) (Bool × ι T) ℝ) (lo hi t : ℝ → ℝ)
    (hWindow : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ b, lo T ≤ E T b ∧ E T b ≤ hi T)
    (hP : ∀ᶠ T in 𝓝[>] (0 : ℝ), IsCoolingTransition (P T))
    (hG : ∀ᶠ T in 𝓝[>] (0 : ℝ), coolingExcitedPopulation β Δ (E T) (P T) =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hAccess : ∀ᶠ T in 𝓝[>] (0 : ℝ), hi T - lo T ≤ rate * t T) :
    Tendsto t (𝓝[>] (0 : ℝ)) atTop := by
  apply cooling_parent_unattainability_of_time_floor hβ hΔ hr t
  filter_upwards [eventually_mem_nhdsWithin, hWindow, hP, hG, hAccess]
    with T hT hW hPT hGT hA
  exact cooling_time_lower_bound (E T) (P T) hβ hΔ hW hPT hT hGT hr hA

/-- Bath size diverges: for an additive bath of `N T` contributions, each ranging over an
interval of width at most `J`, the number of contributions tends to `+∞`. -/
theorem cooling_family_bath_size_diverges {β Δ J : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (hJ : 0 < J)
    (N : ℝ → ℕ) (e : ∀ T, Fin (N T) → ι T → ℝ) (lo : ∀ T, Fin (N T) → ℝ)
    (P : ∀ T, Matrix (Bool × ι T) (Bool × ι T) ℝ)
    (he : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ j i, lo T j ≤ e T j i ∧ e T j i ≤ lo T j + J)
    (hP : ∀ᶠ T in 𝓝[>] (0 : ℝ), IsCoolingTransition (P T))
    (hG : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      coolingExcitedPopulation β Δ (fun i => ∑ j, e T j i) (P T) =
        Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Tendsto N (𝓝[>] (0 : ℝ)) atTop := by
  have hWindow : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ i,
      ∑ j, lo T j ≤ ∑ j, e T j i ∧ ∑ j, e T j i ≤ ∑ j, lo T j + (N T : ℝ) * J := by
    filter_upwards [he] with T heT i
    refine ⟨Finset.sum_le_sum fun j _ => (heT j i).1, ?_⟩
    calc
      ∑ j, e T j i ≤ ∑ j, (lo T j + J) := Finset.sum_le_sum fun j _ => (heT j i).2
      _ = _ := by simp [Finset.sum_add_distrib]
  have hband := cooling_family_bandwidth_diverges hβ hΔ (fun T i => ∑ j, e T j i) P
    (fun T => ∑ j, lo T j) (fun T => ∑ j, lo T j + (N T : ℝ) * J) hWindow hP hG
  have hNJ : Tendsto (fun T => (N T : ℝ) * J) (𝓝[>] (0 : ℝ)) atTop :=
    hband.congr fun T => add_sub_cancel_left _ _
  have hN : Tendsto (fun T => (N T : ℝ)) (𝓝[>] (0 : ℝ)) atTop :=
    (hNJ.atTop_div_const hJ).congr fun T => mul_div_cancel_right₀ _ hJ.ne'
  exact tendsto_natCast_atTop_iff.mp hN

/-- Work diverges: the cap `W T` on the joint energy exchanged along every allowed transition of
a family of finite Gibbs cooling protocols tends to `+∞`. The parent's work floor hypothesis is
discharged by TH-36.1 at each target temperature. -/
theorem cooling_family_work_diverges {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (E : ∀ T, ι T → ℝ) (P : ∀ T, Matrix (Bool × ι T) (Bool × ι T) ℝ) (W : ℝ → ℝ)
    (hP : ∀ᶠ T in 𝓝[>] (0 : ℝ), IsCoolingTransition (P T))
    (hw : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ y x, P T y x ≠ 0 →
      coolingJointEnergy Δ (E T) x - coolingJointEnergy Δ (E T) y ≤ W T)
    (hG : ∀ᶠ T in 𝓝[>] (0 : ℝ), coolingExcitedPopulation β Δ (E T) (P T) =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Tendsto W (𝓝[>] (0 : ℝ)) atTop := by
  apply cooling_parent_unattainability_of_work_floor hβ hΔ W
  filter_upwards [hP, hw, hG] with T hPT hwT hGT
  apply (div_le_iff₀ hβ).2
  have h := cooling_gap_over_temperature_le_work (E T) (P T) hβ hPT hwT hGT
  linarith

/-- Time plus work diverges for one family of protocols satisfying both the linear-access and
the work-cap constraints (the parent's joint theorem with both floors discharged). -/
theorem cooling_family_time_work_diverges {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hr : 0 < rate)
    (E : ∀ T, ι T → ℝ) (P : ∀ T, Matrix (Bool × ι T) (Bool × ι T) ℝ) (lo hi t W : ℝ → ℝ)
    (hWindow : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ b, lo T ≤ E T b ∧ E T b ≤ hi T)
    (hP : ∀ᶠ T in 𝓝[>] (0 : ℝ), IsCoolingTransition (P T))
    (hG : ∀ᶠ T in 𝓝[>] (0 : ℝ), coolingExcitedPopulation β Δ (E T) (P T) =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hAccess : ∀ᶠ T in 𝓝[>] (0 : ℝ), hi T - lo T ≤ rate * t T)
    (hw : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ y x, P T y x ≠ 0 →
      coolingJointEnergy Δ (E T) x - coolingJointEnergy Δ (E T) y ≤ W T) :
    Tendsto (fun T => t T + W T) (𝓝[>] (0 : ℝ)) atTop := by
  apply cooling_parent_joint_time_work_unattainability hβ hΔ hr t W
  · filter_upwards [eventually_mem_nhdsWithin, hWindow, hP, hG, hAccess]
      with T hT hWT hPT hGT hA
    exact cooling_time_lower_bound (E T) (P T) hβ hΔ hWT hPT hT hGT hr hA
  · filter_upwards [hP, hw, hG] with T hPT hwT hGT
    apply (div_le_iff₀ hβ).2
    have h := cooling_gap_over_temperature_le_work (E T) (P T) hβ hPT hwT hGT
    linarith

end Family

end Coelestis.Thermodynamics
