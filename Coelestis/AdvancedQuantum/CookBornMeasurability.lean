import Coelestis.AdvancedQuantum.CookDistortedPacket

/-!
# QA-15 · Measurability from outgoing Born iteration

For a Borel integrable potential, finite Born iterates are jointly
measurable in momentum and position. Above the cutoff their error is
exactly a power of a strict contraction applied to the outgoing solution.
This supplies the energy measurability needed for the L² time estimate
without assuming that the plane waves vary continuously in supremum norm.
-/

set_option autoImplicit false
open MeasureTheory Real FourierTransform Filter
open scoped BoundedContinuousFunction Topology
namespace Coelestis.AdvancedQuantum

noncomputable def cookIterate (V : ℝ → ℝ) (right : Bool) : ℕ → ℝ → ℝ → ℂ
  | 0 => fun _ _ => 0
  | n+1 => fun k x => cookPlaneWave right k x +
      ∫ y, cookOutgoing k x y * (V y : ℂ) * cookIterate V right n k y

theorem cook_iterate_measurable {V : ℝ → ℝ} (hm : Measurable V) (right : Bool) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => cookIterate V right n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let args (p : (ℝ × ℝ) × ℝ) := (p.1.1, p.2)
    have argsMeas : Measurable args := measurable_fst.fst.prodMk measurable_snd
    have potential : Measurable (fun p : (ℝ × ℝ) × ℝ => (V p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hm.comp measurable_snd)
    have kernel : Measurable (fun p : (ℝ × ℝ) × ℝ => cookOutgoing p.1.1 p.1.2 p.2) := by
      unfold cookOutgoing
      fun_prop
    have contribution := ((kernel.mul potential).mul
      (ih.comp argsMeas)).stronglyMeasurable.integral_prod_right' (ν := volume)
    refine Measurable.add ?_ contribution.measurable
    change Measurable (fun z : ℝ × ℝ => Complex.exp
      (((2 * π * (if right then z.1 else -z.1) * z.2 : ℝ) : ℂ) * Complex.I))
    cases right <;> simp <;> fun_prop

theorem cook_iterate_tendsto {V : ℝ → ℝ} (hv : Integrable V)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k) (hweak : π * (∫ y, |V y|) < a)
    (right : Bool) (u : ℝ →ᵇ ℂ)
    (hu : ∀ x, u x = cookPlaneWave right k x + cookInteraction V k u x) (x : ℝ) :
    Tendsto (fun n => cookIterate V right n k x) atTop (𝓝 (u x)) := by
  have positive := ha.trans_le hak
  obtain ⟨T, evaluate, estimate⟩ := cook_interaction_operator hv positive
  have contraction : ‖T‖ < 1 := estimate.trans_lt (by
    rw [div_mul_eq_mul_div, div_lt_one positive]
    exact hweak.trans_le hak)
  have error (n : ℕ) : (fun y => u y - cookIterate V right n k y) = fun y => (T^n) u y := by
    induction n with
    | zero => simp [cookIterate]
    | succ n ih =>
      have iterateEq : cookIterate V right n k = fun y => (u - (T^n) u) y := by
        funext y
        have recurrence : u y - cookIterate V right n k y = (T^n) u y := congrFun ih y
        calc
          _ = u y - (u y - cookIterate V right n k y) := (sub_sub_cancel _ _).symm
          _ = _ := congrArg (u y - ·) recurrence
      funext y
      rw [cookIterate]
      dsimp only
      rw [iterateEq]
      change u y - (cookPlaneWave right k y + cookInteraction V k (u - (T^n) u) y) = _
      rw [← evaluate, map_sub, pow_succ']
      change u y - (cookPlaneWave right k y + (T u y - T ((T^n) u) y)) = T ((T^n) u) y
      have fixed := hu y
      rw [← evaluate] at fixed
      linear_combination fixed
  have evaluation : Continuous (fun S : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ) => S u x) := by fun_prop
  have tendsZero : Tendsto (fun n : ℕ => (T^n) u x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (evaluation.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one contraction)
  have convergence := (tendsto_const_nhds (x := u x)).sub tendsZero
  rw [sub_zero] at convergence
  refine convergence.congr fun n => ?_
  rw [← congrFun (error n) x, sub_sub_cancel]

theorem cook_borel_packet_bound {V : ℝ → ℝ} (hv : Integrable V) (hm : Measurable V)
    {a : ℝ} (ha : 0 < a) (hweak : π * (∫ y, |V y|) < a) (right : Bool)
    (u : ℝ → ℝ →ᵇ ℂ)
    (hu : ∀ k, a ≤ k → ∀ x, u k x = cookPlaneWave right k x + cookInteraction V k (u k) x)
    (x : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume) (hcut : ∀ E < a^2, φ E = 0) :
    ∃ hg : MemLp (fun E => u (√E) x * φ E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤ a / (a - π * (∫ y, |V y|)) * ‖hφ.toLp φ‖ := by
  let safeMomentum (E : ℝ) := max a (√E)
  have within (E : ℝ) : a ≤ safeMomentum E := le_max_left _ _
  have measurableSection : Measurable (fun E => u (safeMomentum E) x) := by
    have args : Measurable (fun E : ℝ => (safeMomentum E, x)) := by
      unfold safeMomentum
      fun_prop
    have pointwiseLimit (E : ℝ) : Tendsto (fun n => cookIterate V right n (safeMomentum E) x)
        atTop (𝓝 (u (safeMomentum E) x)) :=
      cook_iterate_tendsto hv ha (within E) hweak right _ (hu _ (within E)) x
    exact measurable_of_tendsto_metrizable (fun n => (cook_iterate_measurable hm right n).comp args)
      (tendsto_pi_nhds.mpr pointwiseLimit)
  have relation : (fun E => u (safeMomentum E) x * φ E) = fun E => u (√E) x * φ E := by
    funext E
    rcases lt_or_ge E (a^2) with outside | inside
    · simp [hcut E outside]
    · have above := (Real.sqrt_sq ha.le).symm.le.trans (Real.sqrt_le_sqrt inside)
      simp [safeMomentum, max_eq_right above]
  have measurable : AEStronglyMeasurable (fun E => u (safeMomentum E) x * φ E) volume :=
    measurableSection.aestronglyMeasurable.mul hφ.aestronglyMeasurable
  rw [relation] at measurable
  exact cook_distorted_packet_bound hv ha hweak right u hu x φ hφ hcut measurable

end Coelestis.AdvancedQuantum
