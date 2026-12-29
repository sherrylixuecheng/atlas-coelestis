import CoelestisShared.WannierL2BlochOperators
import CoelestisShared.WannierKineticBounds
import CoelestisStatements.SolidElectronic.WannierPeriodicFiberSpectrum
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# BS-15 · Relative bounds for square-integrable periodic potentials

A coercive quadratic Fourier symbol in at most three dimensions has a
square-summable inverse at every strictly negative reference energy.
The inverse norm from the cell Hilbert space to bounded functions tends
to zero when the reference energy tends to minus infinity.

Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, discuss square-integrable periodic
potentials and cite Reed and Simon, Methods of Modern Mathematical Physics
IV (1978), reference 26. This module uses the Fourier Cauchy–Schwarz bound
for that perturbation. Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter MeasureTheory UnitAddTorus
open scoped Classical Topology ENNReal

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance l2PotentialCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance l2PotentialCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance l2PotentialCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The squared Hilbert-to-sup norm bound for the negative-energy free
resolvent. It is finite at all shifts at least one. -/
theorem wannier_kinetic_resolvent_square_summable {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (m : ℝ) (hm : 1 ≤ m) : Summable (fun n => (m + ω n)⁻¹ ^ 2) := by
  sorry

/-- The squared norm bound tends to zero at large shifts. Dominated
convergence separates the finitely many low modes from the summable tail. -/
theorem wannier_kinetic_resolvent_square_tendsto_zero {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n) :
    Tendsto (fun m : ℝ => ∑' n, (m + ω n)⁻¹ ^ 2) atTop (𝓝 0) := by
  sorry

/-- The Fourier synthesis has the expected reciprocal multiplier in
position-torus L², by the Hilbert basis expansion. -/
theorem wannier_kinetic_fourier_synthesis_repr {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (ha : Summable (fun n => ‖a n‖^2))
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ) :
    wannierL2TorusFourier d
      (ContinuousMap.toLp 2 volume ℂ (wannierKineticFourierSynthesis a ha f)) n = a n * f n := by
  sorry

/-- The cell potential operator is pointwise multiplication almost everywhere. -/
theorem wannier_l2_potential_mul_apply {d : ℕ}
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (f : C(UnitAddTorus (Fin d), ℂ)) :
    wannierL2PotentialMul V f =ᵐ[volume] fun x => V x * f x := by
  sorry

/-- The norm of the potential composed with a square-summable Fourier
multiplier is at most the product of the potential norm and the multiplier
sequence's ℓ² norm. -/
theorem wannier_l2_potential_fourier_norm_bound {d : ℕ}
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (a : (Fin d → ℤ) → ℂ) (ha : Summable (fun n => ‖a n‖^2)) :
    ‖wannierL2PotentialMul V ∘L wannierKineticFourierSynthesis a ha‖ ≤
      ‖V‖ * Real.sqrt (∑' n, ‖a n‖^2) := by
  sorry

/-- On the Fourier graph of the free kinetic operator in at most three
dimensions, a square-integrable periodic potential has relative bound zero.
Every positive bound on the kinetic term can be used with a finite constant
on the wavefunction norm. -/
theorem wannier_l2_potential_infinitesimal_relative_bound {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      (∀ n : Fin d → ℤ, wannierL2TorusFourier d v n = (ω n : ℂ) * wannierL2TorusFourier d u n) →
      ∃ w : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))),
        (w =ᵐ[volume] fun x => V x * u x) ∧ ‖w‖ ≤ ε * ‖v‖ + C * ‖u‖ := by
  sorry

/-- A sufficiently negative free reference energy makes the L² potential
correction Neumann-invertible on the fixed cell Hilbert space. -/
theorem wannier_l2_potential_neumann_reference {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ∃ (m : ℝ) (hm : 1 ≤ m) (S : lp (fun _ : Fin d → ℤ => ℂ) 2 →L[ℂ] C(UnitAddTorus (Fin d), ℂ)),
      (∀ (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ),
        wannierL2TorusFourier d (ContinuousMap.toLp 2 volume ℂ (S f)) n =
        (((m + ω n)⁻¹ : ℝ) : ℂ) * f n) ∧
      let K := (wannierL2PotentialMul V ∘L S) ∘L
        (wannierL2TorusFourier d).toContinuousLinearEquiv.toContinuousLinearMap
      ‖K‖ < 1 ∧ IsUnit (1 + K) := by
  sorry

/-- A positive definite reciprocal quadratic symbol retains quadratic growth
under every real Bloch shift. The lower coefficient is uniform on each set
of shifts with bounded squared momentum. -/
theorem wannier_shifted_quadratic_symbol_growth {d : ℕ}
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (c K : ℝ) (hCoercive : 0 < c) (hK : 0 ≤ K)
    (hF : ∀ n, c * (∑ j, (n j : ℝ)^2) ≤ ∑ j, (F n j)^2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (k : Fin d → ℝ), (∑ j, (k j)^2) ≤ K →
      ∀ n, κ * wannierKineticWeight n ≤ 1 + ∑ j, (F n j + k j)^2 := by
  sorry

/-- The standard Cartesian Bloch fiber has the quadratic coercivity used
in the L²-potential relative bound, in every finite dimension. -/
theorem wannier_cartesian_bloch_symbol_growth {d : ℕ} (k : Fin d → ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : Fin d → ℤ,
      κ * wannierKineticWeight n ≤ 1 + ∑ j, (2 * Real.pi * (n j : ℝ) + k j)^2 := by
  sorry

/-- The negative-reference Fourier graph for a real L² cell potential has
compact resolvent and a complete real-energy orthonormal eigenbasis. The
first equation identifies the domain chart in the actual Fourier basis;
the second realizes the Hamiltonian on that chart by multiplication by V
and the free kinetic equation. -/
theorem wannier_l2_potential_compact_graph_eigenbasis {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let E := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))
    let D := lp (fun _ : Fin d → ℤ => ℂ) 2
    ∃ (m : ℝ) (J H : D →L[ℂ] E) (B : E →L[ℂ] D),
      1 ≤ m ∧ Function.Injective J ∧
      (∀ (f : D) (n : Fin d → ℤ), wannierL2TorusFourier d (J f) n = (((m + ω n)⁻¹ : ℝ) : ℂ) * f n) ∧
      (∀ f : D, H f =ᵐ[volume] fun x => (wannierL2TorusFourier d).symm f x -
        (m : ℂ) * J f x + V x * J f x) ∧
      B ∘L ((-(m : ℂ)) • J - H) = 1 ∧ ((-(m : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ),
        (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  sorry

end Coelestis.SolidElectronic
