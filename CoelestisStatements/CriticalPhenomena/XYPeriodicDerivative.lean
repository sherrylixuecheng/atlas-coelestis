import Mathlib

/-!
# CP-22 · Periodic integration by parts for finite XY Fourier modes

Resample one site independently under the uniform product law. The integral
of a derivative along this coordinate then vanishes by periodicity. Applying
this to a sine character times the Gibbs weight gives the exact charge-shift
identity, without taking a thermodynamic limit.
-/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace Coelestis.CriticalPhenomena.XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

noncomputable def turns (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Icc 0 1))

theorem turns_integrable {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (turns V) := by
  have compact : IsCompact (Set.pi (Set.univ : Set V) fun _ => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have integrable := hf.continuousOn.integrableOn_compact (μ := Measure.pi fun _ : V => volume) compact
  rw [IntegrableOn, Measure.restrict_pi_pi] at integrable
  exact integrable

theorem turns_update (i : V) :
    MeasurePreserving (fun z : (V → ℝ) × ℝ => Function.update z.1 i z.2)
      ((turns V).prod (volume.restrict (Icc 0 1))) (turns V) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let U := fun z : (V → ℝ) × ℝ => Function.update z.1 i z.2
  have hm : Measurable U := measurable_update'
  refine ⟨hm, ?_⟩
  change Measure.map U ((turns V).prod ν) = Measure.pi (fun _ : V => ν)
  symm
  apply Measure.pi_eq
  intro s hs
  have factor : U ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (Function.update s i Set.univ) ×ˢ s i := by
    ext ⟨x,t⟩
    simp only [mem_preimage, U, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      exact ⟨fun j => by
        by_cases hji : j = i
        · simp [hji]
        · simpa only [Function.update_of_ne hji] using h j,
        by simpa only [Function.update_self] using h i⟩
    · rintro ⟨h, ht⟩ j
      by_cases hji : j = i
      · subst j; simpa only [Function.update_self] using ht
      · simpa only [Function.update_of_ne hji] using h j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), factor, Measure.prod_prod]
  change (Measure.pi (fun _ : V => ν)) (Set.pi Set.univ (Function.update s i Set.univ)) *
    ν (s i) = _
  have hsUpdated : (fun j => ν (Function.update s i Set.univ j)) =
      Function.update (fun j => ν (s j)) i 1 := by
    funext j
    by_cases hji : j = i
    · simp [hji, ν, Real.volume_Icc]
    · simp only [Function.update_of_ne hji]
  rw [Measure.pi_pi, hsUpdated, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.sdiff_singleton_eq_erase,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem periodic_derivative_zero (i : V) (F G : (V → ℝ) → ℝ) (hg : Continuous G)
    (hd : ∀ x t, HasDerivAt (fun s => F (Function.update x i s)) (G (Function.update x i t)) t)
    (hp : ∀ x, F (Function.update x i 1) = F (Function.update x i 0)) :
    (∫ x, G x ∂turns V) = 0 := by
  let U := fun z : (V → ℝ) × ℝ => Function.update z.1 i z.2
  have preserve := turns_update i
  letI : IsFiniteMeasure (turns V) := by
    unfold turns
    infer_instance
  have coordinateVanishing (x : V → ℝ) :
      (∫ t in Icc (0 : ℝ) 1, G (U (x, t))) = 0 := by
    have continuousCoordinate : Continuous (fun t : ℝ => U (x, t)) :=
      (continuous_update i).comp (continuous_const.prodMk continuous_id)
    calc
      _ = ∫ t in (0 : ℝ)..1, G (U (x, t)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
      _ = F (U (x, 1)) - F (U (x, 0)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t)
          ((hg.comp continuousCoordinate).intervalIntegrable 0 1)
      _ = 0 := sub_eq_zero.mpr (hp x)
  calc
    _ = ∫ z, G (U z) ∂(turns V).prod (volume.restrict (Icc 0 1)) := by
      nth_rw 1 [← preserve.map_eq]
      exact integral_map preserve.measurable.aemeasurable hg.aestronglyMeasurable
    _ = ∫ x, (∫ t in Icc (0 : ℝ) 1, G (U (x, t))) ∂turns V :=
      integral_prod _ (preserve.integrable_comp_of_integrable (turns_integrable hg))
    _ = 0 := by simp only [coordinateVanishing, integral_zero]

noncomputable def phase (q : V → ℤ) (x : V → ℝ) : ℝ :=
  2 * Real.pi * ∑ j, (q j : ℝ) * x j

noncomputable def weight (s : Finset E) (D : E → V → ℤ) (β : ℝ) (x : V → ℝ) : ℝ :=
  Real.exp (β * ∑ e ∈ s, Real.cos (phase (D e) x))

noncomputable def moment (s : Finset E) (D : E → V → ℤ) (β : ℝ) (q : V → ℤ) : ℝ :=
  ∫ x, Real.cos (phase q x) * weight s D β x ∂turns V

theorem phase_update (q : V → ℤ) (x : V → ℝ) (i : V) (t : ℝ) :
    phase q (Function.update x i t) =
      phase q (Function.update x i 0) + (q i : ℝ) * (2 * Real.pi) * t := by
  have terms (u : ℝ) : (fun j => (q j : ℝ) * Function.update x i u j) =
      Function.update (fun j => (q j : ℝ) * x j) i ((q i : ℝ) * u) := by
    funext j
    by_cases hji : j = i
    · simp [hji]
    · simp only [Function.update_of_ne hji]
  unfold phase
  rw [terms, terms, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_update_of_mem (Finset.mem_univ i)]
  ring

theorem phase_deriv (q : V → ℤ) (x : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun u => phase q (Function.update x i u)) ((q i : ℝ) * (2 * Real.pi)) t := by
  convert (((hasDerivAt_id' t).const_mul ((q i : ℝ) * (2 * Real.pi))).const_add
    (phase q (Function.update x i 0))) using 1
  · funext u
    exact phase_update q x i u
  · simp

end Coelestis.CriticalPhenomena.XYFourier
