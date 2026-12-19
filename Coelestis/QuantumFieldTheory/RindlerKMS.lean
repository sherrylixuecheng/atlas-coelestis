import Hilbert6.AQFT.HaagKastler.RegionAlgebra
import Hilbert6.AQFT.HaagKastler.Wedges
import Hilbert6.Operators.Modular.TakesakiKMS

/-!
# Right-wedge KMS temperature from exact boost–modular identification (QF-132)

Positive time rescaling inversely rescales the KMS strip. For a right-wedge
algebra with a cyclic separating unit vector, Takesaki's theorem gives a
unit strip in reverse modular time. Assume the modular unitaries equal the
supplied boost representation at rapidity `-2πt`. At rapidity `a * τ` the
strip width is `2π/a` for `a > 0`, in natural units. Vacuum invariance,
net covariance and identification with the physical geometric action are
not established here. Free-field mode thermality remains outside this result.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Hilbert6.GNS Hilbert6.Modular

/-- Rescale the analytic strip and both boundary correlations by positive time scaling. -/
theorem isKMSState_rescale {A : Type*} [CStarAlgebra A]
    {α : ℝ → A ≃⋆ₐ[ℂ] A} {β k : ℝ} {ω : State A}
    (hk : 0 < k) (hKMS : IsKMSState α β ω) :
    IsKMSState (fun t => α (k * t)) (β / k) ω := by
  intro x y
  obtain ⟨F, hCont, hDiff, ⟨bound, hBound⟩, hLower, hUpper⟩ := hKMS x y
  let scale : ℂ → ℂ := fun z => (k : ℂ) * z
  have hIm (z : ℂ) : (scale z).im = k * z.im := by simp [scale, Complex.mul_im]
  have hClosed : Set.MapsTo scale (kmsStrip (β / k)) (kmsStrip β) := by
    intro z hz
    change 0 ≤ z.im ∧ z.im ≤ β / k at hz
    change 0 ≤ (scale z).im ∧ (scale z).im ≤ β
    rw [hIm]
    exact ⟨mul_nonneg hk.le hz.1, by linarith [(le_div_iff₀ hk).mp hz.2]⟩
  have hOpen : Set.MapsTo scale (kmsStripInterior (β / k)) (kmsStripInterior β) := by
    intro z hz
    change 0 < z.im ∧ z.im < β / k at hz
    change 0 < (scale z).im ∧ (scale z).im < β
    rw [hIm]
    exact ⟨mul_pos hk hz.1, by linarith [(lt_div_iff₀ hk).mp hz.2]⟩
  have hScale : Differentiable ℂ scale := by fun_prop
  refine ⟨F ∘ scale, hCont.comp hScale.continuous.continuousOn hClosed,
    hDiff.comp hScale.differentiableOn hOpen, ⟨bound, fun z hz => hBound _ (hClosed hz)⟩,
    fun t => ?_, fun t => ?_⟩
  · simpa [Function.comp_apply, scale, Complex.ofReal_mul] using hLower (k * t)
  · have hHeight : k * (β / k) = β := by field_simp
    change F ((k : ℂ) * ((t : ℂ) + ((β / k : ℝ) : ℂ) * Complex.I)) = _
    rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hHeight]
    exact hUpper (k * t)

open scoped ComplexConjugate

set_option maxHeartbeats 800000 in
/-- When the modular unitaries equal the supplied representation of boosts,
the vector state is KMS at inverse time parameter `2π/a`. The automorphisms
in the conclusion are implemented by that representation on wedge observables. -/
theorem rightWedge_kms_of_modular_boost
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (U : InhomogeneousLorentzGroup →* (H ≃ₗᵢ[ℂ] H))
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (a : ℝ) (ha : 0 < a)
    (hBoost : ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
        U (wedgeBoost (-(2 * Real.pi * t)))) :
    ∃ α : ℝ → (modularAlgebra (N.regionVonNeumann π rightWedge) ≃⋆ₐ[ℂ]
        modularAlgebra (N.regionVonNeumann π rightWedge)),
      IsOneParameterAut α ∧
      (∀ t x ψ, (α t x : H →L[ℂ] H) ψ =
        U (wedgeBoost (a * t)) ((x : H →L[ℂ] H) (U (wedgeBoost (-(a * t))) ψ))) ∧
      IsKMSState α (2 * Real.pi / a)
        (vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1) := by
  let hM := (N.regionVonNeumann_isVonNeumannSet π rightWedge).2
  let k := a / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk : 0 < k := div_pos ha hpi
  have hPeriodic : 1 / k = 2 * Real.pi / a := by dsimp [k]; field_simp
  have hRapidity (t : ℝ) : 2 * Real.pi * (k * t) = a * t := by dsimp [k]; field_simp
  refine ⟨fun t => modularAutomorphism hM hΩ C hC (-(k * t)), ?_, ?_, ?_⟩
  · obtain ⟨hZero, hAdd⟩ := isOneParameterAut_modularAutomorphism hM hΩ C hC
    constructor
    · intro x
      simp only [mul_zero, neg_zero]
      exact hZero x
    · intro s t x
      simp only [mul_add, neg_add]
      exact hAdd _ _ x
  · intro t x ψ
    rw [coe_modularAutomorphism_apply]
    simp only [ContinuousLinearMap.comp_apply, hBoost, neg_neg, mul_neg, hRapidity]
    rfl
  · rw [← hPeriodic]
    exact isKMSState_rescale hk (isKMSState_modularAutomorphism hM hΩ C hC hΩ1)

end Coelestis.QuantumFieldTheory
