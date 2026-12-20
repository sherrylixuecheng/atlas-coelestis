import Mathlib

/-!
# QF-20 · Massive shell factorization from boost invariance in 1+1 dimensions

On the open forward timelike cone use the logarithms of the positive light
cone coordinates. Their sum is log invariant mass squared and half their
difference is rapidity. Boosts translate only rapidity. Haar uniqueness
on each mass-window marginal then gives the product of the mass measure
and Lebesgue rapidity measure. Assume finite mass over each compact
rapidity window, uniformly over the mass axis. This covers the supplied
positive spectral measure on the massive cone. It leaves massless rays
and construction of the measure from the field outside the result.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Log invariant mass squared and rapidity from log light-cone coordinates. -/
noncomputable def klLogMassRapidity (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2, (z.1 - z.2) / 2)

/-- Inverse of the log mass and rapidity coordinates. -/
noncomputable def klLogLightCone (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / 2 + z.2, z.1 / 2 - z.2)

/-- A boost of rapidity `t` in log light-cone coordinates. -/
noncomputable def klLogBoost (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + t, z.2 - t)

/-- The positive-energy momentum associated to log light-cone coordinates. -/
noncomputable def klTimelikeMomentum (z : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.exp z.1 + Real.exp z.2) / 2, (Real.exp z.1 - Real.exp z.2) / 2)

/-- Rapidity is translated and invariant mass squared is unchanged. -/
theorem kl_log_boost_coordinates (t : ℝ) (z : ℝ × ℝ) :
    klLogMassRapidity (klLogBoost t z) =
      ((klLogMassRapidity z).1, t + (klLogMassRapidity z).2) := by
  apply Prod.ext <;> dsimp [klLogMassRapidity, klLogBoost] <;> ring

/-- The sum of the log light-cone coordinates is the logarithm of the
physical mass square. -/
theorem kl_timelike_mass_square (z : ℝ × ℝ) :
    (klTimelikeMomentum z).1 ^ 2 - (klTimelikeMomentum z).2 ^ 2 =
      Real.exp (klLogMassRapidity z).1 := by
  dsimp [klTimelikeMomentum, klLogMassRapidity]
  rw [Real.exp_add]
  ring

/-- Boost invariance forces factorization, with the mass-window measure
uniquely determined by the rapidity interval `[0,1]`. -/
theorem kl_massive_rapidity_factorization (μ : Measure (ℝ × ℝ))
    (hboost : ∀ t, μ.map (klLogBoost t) = μ)
    (hfinite : ∀ K : Set ℝ, IsCompact K →
      μ.map klLogMassRapidity (univ ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, μ.map klLogMassRapidity = ρ.prod volume := by
  let j := μ.map klLogMassRapidity
  let W : Set ℝ := Icc 0 1
  let ρ := (j.restrict (univ ×ˢ W)).map Prod.fst
  have hW : MeasurableSet W := measurableSet_Icc
  have hv : (volume : Measure ℝ) W = 1 := by
    norm_num [W, Real.volume_Icc]
  have hm : Measurable klLogMassRapidity := by unfold klLogMassRapidity; fun_prop
  have htrans (t : ℝ) : j.map (fun z : ℝ × ℝ => (z.1, t + z.2)) = j := by
    have ht : Measurable (klLogBoost t) := by unfold klLogBoost; fun_prop
    calc
      _ = (μ.map (klLogBoost t)).map klLogMassRapidity := by
        dsimp only [j]
        rw [Measure.map_map (by fun_prop) hm, Measure.map_map hm ht]
        apply congrArg (fun f : ℝ × ℝ → ℝ × ℝ => μ.map f)
        funext z
        exact (kl_log_boost_coordinates t z).symm
      _ = j := by rw [hboost t]
  have hrect (S : Set ℝ) (hS : MeasurableSet S) (T : Set ℝ) (hT : MeasurableSet T) :
      ((j.restrict (S ×ˢ univ)).map Prod.snd) T = j (S ×ˢ T) := by
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext z
    simp [and_comm]
  have hρ (S : Set ℝ) (hS : MeasurableSet S) : ρ S = j (S ×ˢ W) := by
    unfold ρ
    rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
    congr 1
    ext z
    simp
  haveI : IsFiniteMeasure ρ :=
    ⟨by rw [hρ univ MeasurableSet.univ]; exact hfinite W isCompact_Icc⟩
  have hprod : j = ρ.prod volume := by
    symm
    apply Measure.prod_eq
    intro S T hS hT
    let η := (j.restrict (S ×ˢ univ)).map Prod.snd
    haveI : IsFiniteMeasureOnCompacts η :=
      ⟨fun {K} hK => by
        rw [hrect S hS K hK.measurableSet]
        exact (measure_mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.rfl))).trans_lt
          (hfinite K hK)⟩
    haveI : Measure.IsAddLeftInvariant η := by
      constructor
      intro t
      have ht : Measurable (fun x : ℝ => t + x) := by fun_prop
      have hp : Measurable (fun z : ℝ × ℝ => (z.1, t + z.2)) := by fun_prop
      ext A hA
      rw [Measure.map_apply ht hA, hrect S hS _ (ht hA), hrect S hS A hA]
      have hh := congrArg (fun ν : Measure (ℝ × ℝ) => ν (S ×ˢ A)) (htrans t)
      rwa [Measure.map_apply hp (hS.prod hA)] at hh
    have hh := Measure.isAddLeftInvariant_eq_smul η (volume : Measure ℝ)
    have hw := congrArg (fun ν : Measure ℝ => ν W) hh
    rw [hrect S hS W hW, Measure.smul_apply, hv, ENNReal.smul_def, smul_eq_mul, mul_one, ← hρ S hS] at hw
    calc
      j (S ×ˢ T) = η T := (hrect S hS T hT).symm
      _ = ρ S * volume T := by rw [hh, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ← hw]
  refine ⟨ρ, hprod, ?_⟩
  intro σ hσ
  change j = σ.prod volume at hσ
  ext S hS
  rw [hρ S hS, hσ, Measure.prod_prod, hv, mul_one]

/-- Push the factorized measure back to the physical energy and momentum.
The energy-momentum map uses the positive massive shell at each log mass. -/
theorem kl_massive_momentum_factorization (μ : Measure (ℝ × ℝ))
    (hboost : ∀ t, μ.map (klLogBoost t) = μ)
    (hfinite : ∀ K : Set ℝ, IsCompact K →
      μ.map klLogMassRapidity (univ ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, μ.map klLogMassRapidity = ρ.prod volume ∧
      μ.map klTimelikeMomentum = (ρ.prod volume).map (klTimelikeMomentum ∘ klLogLightCone) := by
  obtain ⟨ρ, hρ, hu⟩ := kl_massive_rapidity_factorization μ hboost hfinite
  refine ⟨ρ, ⟨hρ, ?_⟩, fun σ hs => hu σ hs.1⟩
  have hm : Measurable klLogMassRapidity := by unfold klLogMassRapidity; fun_prop
  have he : Measurable (klTimelikeMomentum ∘ klLogLightCone) := by
    unfold klTimelikeMomentum klLogLightCone
    fun_prop
  rw [← hρ, Measure.map_map he hm]
  apply congrArg (fun f : ℝ × ℝ → ℝ × ℝ => μ.map f)
  funext z
  change klTimelikeMomentum z = klTimelikeMomentum (klLogLightCone (klLogMassRapidity z))
  apply congrArg klTimelikeMomentum
  apply Prod.ext <;> dsimp [klLogLightCone, klLogMassRapidity] <;> ring

end Coelestis.QuantumFieldTheory
