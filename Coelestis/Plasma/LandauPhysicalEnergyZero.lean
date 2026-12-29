import Coelestis.Plasma.LandauWeightedEnergyContinuity
import LandauDamping.Book.Independent.PhysicalCompetitorBridge
import LandauDamping.Physical.PeriodicDetermination

/-!
# Zero energy determines a physical Vlasov competitor (PL-16)

Zero weighted difference energy gives almost-everywhere equality. Continuity
in velocity and continuity and periodicity in position give equality of the
actual distributions, then the absolutely summable Fourier syntheses
determine both the density and force coefficients.

The coordinate-periodicity bridge follows the vendored proof in
`LandauDamping.Book.Independent.PhysicalCompetitorBridge`.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory CylinderFourier LandauDamping.IndepMV LandauDamping.Limit PeriodicBox
open CylinderFourier.Internal.TorusBox

/-- Coordinate-wise physical periodicity implies periodicity under every lattice shift. -/
theorem landauPeriodicX2pi_of_update {d : ℕ} {u : (Fin d → ℝ) → ℂ}
    (hPer : ∀ i x, u (Function.update x i (x i + 2 * Real.pi)) = u x) :
    PeriodicX2pi u := by
  classical
  intro n x
  have hMove (i : Fin d) (m : ℤ) (y : Fin d → ℝ) :
      u (Function.update y i (y i + 2 * Real.pi * (m : ℝ))) = u y := by
    have hp : Function.Periodic (fun r : ℝ => u (Function.update y i r)) (2 * Real.pi) := by
      intro r
      simpa using hPer i (Function.update y i r)
    simpa [mul_comm (2 * Real.pi) (m : ℝ)] using hp.int_mul m (y i)
  let shift (s : Finset (Fin d)) : Fin d → ℝ :=
    fun i => if i ∈ s then 2 * Real.pi * (n i : ℝ) else 0
  have hs (s : Finset (Fin d)) : u (x + shift s) = u x := by
    induction s using Finset.induction_on with
    | empty =>
      congr 1
      funext i
      simp [shift]
    | @insert i s hi ih =>
      have hu : x + shift (insert i s) =
          Function.update (x + shift s) i ((x + shift s) i + 2 * Real.pi * (n i : ℝ)) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [shift, hi]
        · simp [shift, hj]
      rw [hu, hMove, ih]
  have hShift : shift Finset.univ = twoPiShift n := by
    funext i
    simp [shift, twoPiShift]
  rw [← hShift]
  exact hs Finset.univ

/-- Two physical competitors of zero weighted difference energy have identical
phase-space distributions and physical density and force coefficients. -/
theorem landauPhysicalCompetitors_eq_of_energy_zero {d K L : ℕ} {T : ℝ} {n0 : ℂ}
    {W : (Fin d → ℤ) → ℂ}
    {f g : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat sigmaHat : ℝ → (Fin d → ℤ) → ℂ}
    {Ehat Fhat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hf : IsPhysicalCompetitor W T K L n0 f rhoHat Ehat)
    (hg : IsPhysicalCompetitor W T K L n0 g sigmaHat Fhat)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hz : (∫ p, ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2
      ∂(physicalMeasure d)) = 0) :
    f t = g t ∧ rhoHat t = sigmaHat t ∧ Ehat t = Fhat t := by
  obtain ⟨hPerF, _, _, hClassF, _, _, _, hsynF, hsumF, hmulF, _, _⟩ := hf
  obtain ⟨hPerG, _, _, hClassG, _, _, _, hsynG, hsumG, hmulG, _, _⟩ := hg
  have hI := (landauWeightedDifference_energy_continuous hClassF hClassG).1 t ht
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hI).mp hz
  have hEq : ∀ᵐ p ∂(boxMeasure d).prod volume, f t p.1 p.2 = g t p.1 p.2 := by
    rw [physicalMeasure_eq_physProdMeasure, physProdMeasure_def] at hae
    filter_upwards [hae] with p hp
    have hwp : landauWeightedState L (fun x v => g t x v - f t x v) p = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero hp)
    change ((velocityBracket p.2 ^ L : ℝ) : ℂ) * (g t p.1 p.2 - f t p.1 p.2) = 0 at hwp
    have hn : ((velocityBracket p.2 ^ L : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (velocityBracket_pos _) _).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hwp).resolve_left hn)).symm
  have hAeX := Measure.ae_ae_of_ae_prod hEq
  have hFibre (v : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ x ∂boxMeasure d, f t x v = g t x v := by
    filter_upwards [hAeX] with x hx
    have hFc : Continuous (f t x) := (hClassF.1 t ht).1.continuous.comp (continuous_const.prodMk continuous_id)
    have hGc : Continuous (g t x) := (hClassG.1 t ht).1.continuous.comp (continuous_const.prodMk continuous_id)
    exact congrFun ((hFc.ae_eq_iff_eq volume hGc).mp hx) v
  have hState : f t = g t := by
    funext x v
    have hFc : Continuous (fun y => f t y v) :=
      (hClassF.1 t ht).1.continuous.comp (continuous_id.prodMk continuous_const)
    have hGc : Continuous (fun y => g t y v) :=
      (hClassG.1 t ht).1.continuous.comp (continuous_id.prodMk continuous_const)
    exact eq_of_ae_boxMeasure_of_continuous_of_periodic hFc hGc
      (landauPeriodicX2pi_of_update (hPerF t v)) (landauPeriodicX2pi_of_update (hPerG t v))
      (hFibre v) x
  have hRho : rhoHat t = sigmaHat t := by
    funext k
    rw [← massOneCoeff_eq_of_torusSynthesis (hsynF t) (hsumF t ht),
      ← massOneCoeff_eq_of_torusSynthesis (hsynG t) (hsumG t ht), hState]
  refine ⟨hState, hRho, ?_⟩
  funext k j
  rw [hmulF, hmulG, hRho]

end Coelestis.Plasma
