import CoelestisShared.WannierL2BlochOperators
import CoelestisStatements.SolidElectronic.WannierBravaisFourierKinetic
import CoelestisStatements.SolidElectronic.WannierFermiGapContours

/-!
# BS-15 · Common Fourier graph for L² Bloch potentials

The chart coordinate is the Fourier coefficient multiplied by the fixed
weight `1 + ∑ nⱼ²`. Consequently the physical inclusion and the
square-integrable potential term do not depend on momentum. The free
quadratic symbol supplies the entire dependence on complex momentum.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, Eq. (1) and the discussion of analytic
Bloch Hamiltonians for square-integrable potentials. Catalogue parent
BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory UnitAddTorus Filter Set
open scoped Classical Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance l2BlochCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance l2BlochCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance l2BlochCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The inclusion divides each chart coordinate by the fixed kinetic weight. -/
theorem wannier_l2_bloch_inclusion_repr {d : ℕ} (hd : d ≤ 3)
    (f : WannierL2BlochDomain d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (wannierL2BlochInclusion hd f) n =
      ((wannierKineticWeight n)⁻¹ : ℝ) * f n := by
  sorry

/-- The physical inclusion of the common graph domain is injective. -/
theorem wannier_l2_bloch_inclusion_injective {d : ℕ} (hd : d ≤ 3) :
    Function.Injective (wannierL2BlochInclusion hd) := by
  sorry

/-- Complex Bloch kinetic symbol in reciprocal coordinates `F`. -/
noncomputable def wannierL2BlochSymbol {d : ℕ} (F : (Fin d → ℤ) → (Fin d → ℝ))
    (z : Fin d → ℂ) (n : Fin d → ℤ) : ℂ := ∑ j, ((F n j : ℂ) + z j)^2

/-- Real shifted quadratic kinetic symbol on the position-torus cell. -/
noncomputable def wannierL2BlochRealEnergy {d : ℕ} (F : (Fin d → ℤ) → (Fin d → ℝ))
    (k : Fin d → ℝ) (n : Fin d → ℤ) : ℝ := ∑ j, (F n j + k j)^2

/-- The Bloch Hamiltonian family is entire in the operator norm of the
fixed Fourier chart. -/
theorem wannier_l2_bloch_hamiltonian_analytic {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d) (z : Fin d → ℂ) :
    AnalyticAt ℂ (wannierL2BlochHamiltonian hd F C hC hF V) z := by
  sorry

/-- The kinetic part of the fixed-graph Hamiltonian is the reciprocal
quadratic multiplier on the physical Fourier coefficients. -/
theorem wannier_l2_bloch_kinetic_repr {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d) (z : Fin d → ℂ) (f : WannierL2BlochDomain d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (wannierL2BlochHamiltonian hd F C hC hF V z f -
      wannierL2PotentialMul V (wannierL2BlochSection hd f)) n = wannierL2BlochSymbol F z n *
      wannierL2TorusFourier d (wannierL2BlochInclusion hd f) n := by
  sorry

/-- The graph potential term is exactly multiplication by the physical
L² potential on the included wavefunction. -/
theorem wannier_l2_bloch_potential_ae {d : ℕ} (hd : d ≤ 3)
    (V : WannierL2BlochCell d) (f : WannierL2BlochDomain d) :
    wannierL2PotentialMul V (wannierL2BlochSection hd f) =ᵐ[volume]
      fun x => V x * wannierL2BlochInclusion hd f x := by
  sorry

/-- For a positive mass, the shifted inverse coordinate and the fixed
second-order chart have the same Banach domain. -/
theorem wannier_l2_bloch_shifted_chart {d : ℕ}
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (k : Fin d → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (m : ℝ) (hm : 1 ≤ m) :
    ∃ S : WannierL2BlochDomain d ≃L[ℂ] WannierL2BlochDomain d,
      ∀ f n, S f n = (((m + wannierL2BlochRealEnergy F k n) / wannierKineticWeight n : ℝ) : ℂ) * f n := by
  sorry

/-- Pointwise real spectral data on the common graph domain. The proof
transports the compact shifted reference inverse and its complete
eigenbasis by an explicit weighted Fourier equivalence. -/
theorem wannier_l2_bloch_real_spectral_data {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (k : Fin d → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))
    ∃ (m : ℝ) (B : E →L[ℂ] D), 1 ≤ m ∧
      B ∘L ((-(m : ℂ)) • J - H) = 1 ∧ ((-(m : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ),
        (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  sorry

/-- Reality of the L² potential gives symmetry of each real graph fiber. -/
theorem wannier_l2_bloch_real_symmetric {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x)
    (k : Fin d → ℝ) (f g : WannierL2BlochDomain d) :
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))
    inner ℂ (H f) (J g) = inner ℂ (J f) (H g) := by
  sorry

/-- A uniform coercive lower estimate on a region of real momenta yields
one negative half-line in the resolvent sets of all graph fibers there. -/
theorem wannier_l2_bloch_uniform_negative_reference {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (K : Set (Fin d → ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ k ∈ K, ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (V : WannierL2BlochCell d) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ k ∈ K, ∀ m ≥ M,
        WannierGraphInvertible ((-(m : ℂ)) • wannierL2BlochInclusion hd -
          wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))) := by
  sorry

/-- Every real eigenvalue on a uniformly coercive momentum region is
bounded below by the common negative-resolvent threshold. -/
theorem wannier_l2_bloch_uniform_eigenvalue_lower_bound {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (K : Set (Fin d → ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ k ∈ K, ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (V : WannierL2BlochCell d) :
    ∃ L : ℝ, ∀ k ∈ K, ∀ (f : WannierL2BlochDomain d) (e : ℝ),
      wannierL2BlochInclusion hd f ≠ 0 →
      wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ)) f =
        (e : ℂ) • wannierL2BlochInclusion hd f → L < e := by
  sorry

/-- Reciprocal translation in the physical cell Hilbert space, defined
by reindexing the normalized Fourier basis. -/
noncomputable def wannierL2BlochReciprocal {d : ℕ} (g : Fin d → ℤ) :
    WannierL2BlochCell d ≃ₗᵢ[ℂ] WannierL2BlochCell d :=
  ((mFourierBasis (d := Fin d)).reindex (Equiv.addRight g).symm).repr.trans
    (wannierL2TorusFourier d).symm

/-- A reciprocal translation shifts the Fourier label. -/
theorem wannier_l2_bloch_reciprocal_repr {d : ℕ} (g : Fin d → ℤ)
    (u : WannierL2BlochCell d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (wannierL2BlochReciprocal g u) n =
      wannierL2TorusFourier d u (n + g) := by
  sorry

/-- In position space the reciprocal shift is multiplication by the
negative reciprocal Fourier character. -/
theorem wannier_l2_bloch_reciprocal_ae {d : ℕ} (g : Fin d → ℤ) (u : WannierL2BlochCell d) :
    wannierL2BlochReciprocal g u =ᵐ[volume] fun x => mFourier (-g) x * u x := by
  sorry

/-- The same bounded domain reindex intertwines the physical inclusion and
all complex Bloch Hamiltonians under a reciprocal translation. The L²
potential is handled by almost-everywhere multiplication. -/
theorem wannier_l2_bloch_bravais_covariance {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d) (g : Fin d → ℤ) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V
    ∃ S : WannierL2BlochDomain d ≃L[ℂ] WannierL2BlochDomain d,
      (∀ f, J (S f) = wannierL2BlochReciprocal g (J f)) ∧
      ∀ z f, H (z + fun j => ((wannierBravaisReciprocal B g j : ℝ) : ℂ)) (S f) =
        wannierL2BlochReciprocal g (H z f) := by
  sorry

/-- Reciprocal covariance extends the common negative reference half-line
from a bounded momentum cell to every real momentum. -/
theorem wannier_l2_bloch_bravais_global_reference {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (k : Fin d → ℝ) (m : ℝ), M ≤ m →
      WannierGraphInvertible ((-(m : ℂ)) • J - H (fun j => (k j : ℂ))) := by
  sorry

/-- A real square-integrable potential on a Bravais cell supplies the
common graph-domain spectral inputs of the isolated ordinal-gap theorem.
A single real negative reference and a single spectral lower bound work
for every real momentum. -/
theorem wannier_l2_bloch_bravais_ordinal_spectral_data {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC (wannier_bravais_reciprocal_upper B) V
    let A (k : Fin d → ℝ) := H (fun j => (k j : ℂ))
    ∃ m : ℝ, 1 ≤ m ∧ Function.Injective J ∧ (∀ z, AnalyticAt ℂ H z) ∧
      (∀ k f g, inner ℂ (A k f) (J g) = inner ℂ (J f) (A k g)) ∧
      ∀ k : Fin d → ℝ,
        ∃ (R : E →L[ℂ] D) (b : HilbertBasis ℕ ℂ E) (u : ℕ → D) (eig : ℕ → ℝ),
          R ∘L ((-(m : ℂ)) • J - A k) = 1 ∧ ((-(m : ℂ)) • J - A k) ∘L R = 1 ∧
          IsCompactOperator (J ∘L R) ∧
          (∀ i, J (u i) = b i) ∧ (∀ i, A k (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
  sorry

/-- Angular Brillouin coordinates have period `2π` in each coordinate.
The linear map below sends them into physical momentum coordinates. -/
noncomputable def wannierBravaisAngularMomentum {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (fun i => ((B (Pi.single j 1) i / (2 * Real.pi) : ℝ) : ℂ))

/-- The analytic Bloch phase on the actual position torus. The definition
uses bounded representatives of cell positions; the real-axis phase is
unitary and trivializes all reciprocal lattice shifts. -/
theorem wannier_l2_bloch_bravais_analytic_phase_with_ae {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ U : (Fin d → ℂ) → WannierL2BlochCell d →L[ℂ] WannierL2BlochCell d,
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ k : Fin d → ℝ, let z := fun j => (k j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      (∀ (k : Fin d → ℝ) (u : WannierL2BlochCell d),
        U (fun j => (k j : ℂ)) u =ᵐ[volume] fun t =>
          Complex.exp (Complex.I * ∑ j, ((2 * Real.pi * B.symm k j : ℝ) : ℂ) *
            (((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      ∀ (z : Fin d → ℂ) (g : Fin d → ℤ),
        U (z + fun j => (wannierBravaisReciprocal B g j : ℂ)) *
          (wannierL2BlochReciprocal g).toContinuousLinearEquiv.toContinuousLinearMap = U z := by
  sorry

/-- Analytic Bloch phase with reciprocal covariance. -/
theorem wannier_l2_bloch_bravais_analytic_phase {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ U : (Fin d → ℂ) → WannierL2BlochCell d →L[ℂ] WannierL2BlochCell d,
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ k : Fin d → ℝ, let z := fun j => (k j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      ∀ (z : Fin d → ℂ) (g : Fin d → ℤ),
        U (z + fun j => (wannierBravaisReciprocal B g j : ℂ)) *
          (wannierL2BlochReciprocal g).toContinuousLinearEquiv.toContinuousLinearMap = U z := by
  sorry

/-- Simultaneous analytic, reciprocal, and real spectral data in angular
Brillouin coordinates, ready for the ordinal-gap contour constructions. -/
theorem wannier_l2_bloch_angular_spectral_data_with_phase {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H (z : Fin d → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin d → ℝ) := H (fun j => (x j : ℂ))
    ∃ (m : ℝ) (U : (Fin d → ℂ) → E →L[ℂ] E) (S : Fin d → D ≃L[ℂ] D) (T : Fin d → E ≃L[ℂ] E),
      1 ≤ m ∧ Function.Injective J ∧ (∀ z, AnalyticAt ℂ H z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ x : Fin d → ℝ, let z := fun j => (x j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      (∀ j f, J (S j f) = T j (J f)) ∧
      (∀ z j f, H (Function.update z j (z j + 2 * Real.pi)) (S j f) = T j (H z f)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x f g, inner ℂ (A x f) (J g) = inner ℂ (J f) (A x g)) ∧
      (∀ (x : Fin d → ℝ) (u : E), U (fun j => (x j : ℂ)) u =ᵐ[volume] fun t =>
        Complex.exp (Complex.I * ∑ j, (x j : ℂ) *
          (((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      ∀ x : Fin d → ℝ,
        ∃ (R : E →L[ℂ] D) (b : HilbertBasis ℕ ℂ E) (u : ℕ → D) (eig : ℕ → ℝ),
          R ∘L ((-(m : ℂ)) • J - A x) = 1 ∧ ((-(m : ℂ)) • J - A x) ∘L R = 1 ∧
          IsCompactOperator (J ∘L R) ∧
          (∀ i, J (u i) = b i) ∧ (∀ i, A x (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
  sorry

/-- Angular spectral data with reciprocal covariance. -/
theorem wannier_l2_bloch_angular_spectral_data {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H (z : Fin d → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin d → ℝ) := H (fun j => (x j : ℂ))
    ∃ (m : ℝ) (U : (Fin d → ℂ) → E →L[ℂ] E) (S : Fin d → D ≃L[ℂ] D) (T : Fin d → E ≃L[ℂ] E),
      1 ≤ m ∧ Function.Injective J ∧ (∀ z, AnalyticAt ℂ H z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ x : Fin d → ℝ, let z := fun j => (x j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      (∀ j f, J (S j f) = T j (J f)) ∧
      (∀ z j f, H (Function.update z j (z j + 2 * Real.pi)) (S j f) = T j (H z f)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x f g, inner ℂ (A x f) (J g) = inner ℂ (J f) (A x g)) ∧
      ∀ x : Fin d → ℝ,
        ∃ (R : E →L[ℂ] D) (b : HilbertBasis ℕ ℂ E) (u : ℕ → D) (eig : ℕ → ℝ),
          R ∘L ((-(m : ℂ)) • J - A x) = 1 ∧ ((-(m : ℂ)) • J - A x) ∘L R = 1 ∧
          IsCompactOperator (J ∘L R) ∧
          (∀ i, J (u i) = b i) ∧ (∀ i, A x (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
  sorry

end Coelestis.SolidElectronic
