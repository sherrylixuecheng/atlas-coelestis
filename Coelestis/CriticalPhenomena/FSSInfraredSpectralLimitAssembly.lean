import Coelestis.CriticalPhenomena.FSSFourierInfrared
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# CP-18 · Infrared control of weak spectral limits away from zero momentum

The finite periodic Gibbs spectrum for one spin coordinate has weights given by
the expected squared Fourier amplitudes divided by the square of the number of
sites. Nonnegative tests supported away from zero momentum remove its zero
mode. The finite infrared estimate then controls the spectral test sum by the
uniform momentum-grid average weighted by the inverse lattice dispersion.

Given weak convergence of the finite spectral test sums and convergence of the
weighted grid averages to the corresponding reference integral, the same
inequality holds for the limiting spectrum. This stage assumes both limits
and does not identify the weak spectrum with an infinite-volume two-point law.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

/-- The periodic momentum angle of each coordinate of a finite Fourier mode. -/
noncomputable def fssIRGridMomentum {d L : ℕ} (p : Fin d → ZMod L) : Fin d → Real.Angle :=
  fun j => (fssFIAngle (p j) : Real.Angle)

/-- The oriented-bond lattice dispersion on the momentum torus. -/
noncomputable def fssIRDispersion {d : ℕ} (q : Fin d → Real.Angle) : ℝ :=
  4 * ∑ j, (1 - Real.Angle.cos (q j))

/-- The mass of one finite Gibbs Fourier mode for a fixed spin component. -/
noncomputable def fssIRModeMass {d L N : ℕ} [NeZero L] {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (k : Fin N) (p : Fin d → ZMod L) : ℝ :=
  (∫ ω, ‖∑ x, Complex.exp (↑(fssFIAngle (fssFIPairing p x)) * Complex.I) *
      (σ (ω x) k : ℂ)‖ ^ 2 ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) /
    (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2

/-- Away from the zero mode, the finite Gibbs infrared bound passes to the weak spectrum. -/
theorem fss_infrared_spectral_limit_of_weak_convergence
    {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k : Fin N) (φ : ℕ → ℕ)
    [MeasurableSpace Real.Angle] [BorelSpace Real.Angle]
    (μ ν : Measure (Fin d → Real.Angle)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hWeak : ∀ f : (Fin d → Real.Angle) →ᵇ ℝ,
      Tendsto (fun n => ∑ p : Fin d → ZMod (fssIVSide (φ n)),
        f (fssIRGridMomentum p) * fssIRModeMass μ₀ σ β k p)
        atTop (𝓝 (∫ q, f q ∂μ)))
    (f : (Fin d → Real.Angle) →ᵇ ℝ) (hNonneg : ∀ q, 0 ≤ f q)
    (hAway : 0 ∉ tsupport (fun q => f q))
    (hReference : Tendsto (fun n => ∑ p : Fin d → ZMod (fssIVSide (φ n)),
        (f (fssIRGridMomentum p) * (2 / β / fssIRDispersion (fssIRGridMomentum p))) /
          (Fintype.card (Fin d → ZMod (fssIVSide (φ n))) : ℝ))
      atTop (𝓝 (∫ q, f q * (2 / β / fssIRDispersion q) ∂ν))) :
    (∫ q, f q ∂μ) ≤ ∫ q, f q * (2 / β / fssIRDispersion q) ∂ν := by
  have hZero : f 0 = 0 := by
    by_contra hn
    exact hAway (subset_closure (show (0 : Fin d → Real.Angle) ∈ Function.support (fun q => f q)
      from hn))
  have hGridZero (L : ℕ) : fssIRGridMomentum (0 : Fin d → ZMod L) = 0 := by
    funext j
    simp [fssIRGridMomentum, fssFIAngle]
  apply le_of_tendsto_of_tendsto (hWeak f) hReference
  refine Eventually.of_forall fun n => Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p = 0
  · simp only [hp, hGridZero, hZero, zero_mul, zero_div, le_rfl]
  · have hSide : 2 < fssIVSide (φ n) := by
      unfold fssIVSide
      omega
    have hEven : Even (fssIVSide (φ n)) := by
      refine ⟨φ n + 2, ?_⟩
      unfold fssIVSide
      omega
    have hDisp : fssFIEigenvalue p = fssIRDispersion (fssIRGridMomentum p) := by
      rw [fssFIEigenvalue_eq_of_two_lt hSide]
      simp only [fssIRDispersion, fssIRGridMomentum, Real.Angle.cos_coe, fssFIAngle]
    have hMode := fssTorusGibbs_fourierSecondMoment_le hEven μ₀ hσm hσb hβ k hp
    have hCard : 0 < (Fintype.card (Fin d → ZMod (fssIVSide (φ n))) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin d → ZMod (fssIVSide (φ n))))
    let v : ℝ := Fintype.card (Fin d → ZMod (fssIVSide (φ n)))
    let b : ℝ := 2 / β / fssIRDispersion (fssIRGridMomentum p)
    have hNorm : fssIRModeMass μ₀ σ β k p ≤ b / v := by
      unfold fssIRModeMass
      rw [hDisp] at hMode
      apply (div_le_iff₀ (sq_pos_of_pos hCard)).2
      calc
        _ ≤ b * v := hMode
        _ = (b / v) * v ^ 2 := by
          rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ (show v ≠ 0 from hCard.ne')]
    calc
      _ ≤ f (fssIRGridMomentum p) * (b / v) :=
        mul_le_mul_of_nonneg_left hNorm (hNonneg _)
      _ = _ := (mul_div_assoc _ _ _).symm

end Coelestis.CriticalPhenomena
