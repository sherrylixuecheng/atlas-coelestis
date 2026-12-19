import Coelestis.AdvancedQuantum.CookOutgoingInteraction

/-!
# QA-15 · High-energy distorted packets for weak integrable potentials

For either sign of the incoming plane wave, construct bounded outgoing
solutions simultaneously above a momentum cutoff. Fix an observation
point. Whenever the energy section is measurable, multiplying an L²
energy amplitude by this distorted wave and Fourier transforming in energy
gives a uniform L² time bound. No spectral completeness or identification
with a time-dependent wave operator is assumed or concluded.
-/

set_option autoImplicit false
open MeasureTheory Real FourierTransform
open scoped BoundedContinuousFunction
namespace Coelestis.AdvancedQuantum

noncomputable def cookPlaneWave (right : Bool) (k : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => Complex.exp (((2 * π * (if right then k else -k) * x : ℝ) : ℂ) * Complex.I))
    (by fun_prop) 1 (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem cook_distorted_family {V : ℝ → ℝ} (hv : Integrable V)
    {a : ℝ} (ha : 0 < a) (hweak : π * (∫ y, |V y|) < a) (right : Bool) :
    ∃ u : ℝ → ℝ →ᵇ ℂ, ∀ k, a ≤ k →
      (∀ x, u k x = cookPlaneWave right k x + cookInteraction V k (u k) x) ∧
      ‖u k‖ ≤ a / (a - π * (∫ y, |V y|)) := by
  have onBand (k : {k : ℝ // a ≤ k}) :
      ∃ w : ℝ →ᵇ ℂ, ∀ x, w x = cookPlaneWave right k x + cookInteraction V k w x :=
    (cook_outgoing_solution hv ha k.property hweak (cookPlaneWave right k)).exists
  choose w hw using onBand
  let states (k : ℝ) : ℝ →ᵇ ℂ := if hk : a ≤ k then w ⟨k, hk⟩ else 0
  refine ⟨states, fun k hk => ?_⟩
  have fixed : ∀ x, states k x = cookPlaneWave right k x + cookInteraction V k (states k) x := by
    simpa only [states, dite_eq_left hk] using hw ⟨k, hk⟩
  refine ⟨fixed, cook_outgoing_amplitude hv ha hk hweak _ _ (fun x => ?_) fixed⟩
  exact (Complex.norm_exp_ofReal_mul_I _).le

theorem cook_distorted_packet_bound {V : ℝ → ℝ} (hv : Integrable V)
    {a : ℝ} (ha : 0 < a) (hweak : π * (∫ y, |V y|) < a) (right : Bool)
    (u : ℝ → ℝ →ᵇ ℂ)
    (hu : ∀ k, a ≤ k → ∀ x, u k x = cookPlaneWave right k x + cookInteraction V k (u k) x)
    (x : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume)
    (hcut : ∀ E < a^2, φ E = 0)
    (hmeas : AEStronglyMeasurable (fun E => u (√E) x * φ E) volume) :
    ∃ hg : MemLp (fun E => u (√E) x * φ E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤ a / (a - π * (∫ y, |V y|)) * ‖hφ.toLp φ‖ := by
  let C := a / (a - π * (∫ y, |V y|))
  have energyBound (E : ℝ) (hE : a^2 ≤ E) : ‖u (√E) x‖ ≤ C := by
    have cutoff := (Real.sqrt_sq ha.le).symm.le.trans (Real.sqrt_le_sqrt hE)
    exact ((u (√E)).norm_coe_le_norm x).trans
      (cook_outgoing_amplitude hv ha cutoff hweak (cookPlaneWave right (√E)) (u (√E))
        (fun _ => (Complex.norm_exp_ofReal_mul_I _).le) (hu _ cutoff))
  have envelope (E : ℝ) : ‖u (√E) x * φ E‖ ≤ C * ‖φ E‖ := by
    rcases lt_or_ge E (a^2) with outside | inside
    · simp [hcut E outside]
    · simpa only [norm_mul] using mul_le_mul_of_nonneg_right (energyBound E inside) (norm_nonneg _)
  let g := hφ.of_le_mul hmeas (Filter.Eventually.of_forall envelope)
  refine ⟨g, (Lp.norm_fourier_eq _).le.trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_)⟩
  exact (g.coeFn_toLp.and hφ.coeFn_toLp).mono fun E hE => by
    simpa only [hE.1, hE.2] using envelope E

end Coelestis.AdvancedQuantum
