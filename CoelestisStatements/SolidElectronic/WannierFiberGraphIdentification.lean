import CoelestisStatements.SolidElectronic.WannierBlochSchrodinger
import CoelestisStatements.SolidElectronic.WannierPeriodicFiberSpectrum
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# BS-15 · Fourier coordinates of the joint Schrödinger graph

Finite Fourier polynomial graphs are dense in the joint coefficient graph.
The graph topology controls the wavefunction, all Cartesian momenta, and the
Hamiltonian simultaneously. A bounded potential is included in the last
coordinate. Unit-period plane waves give the same multiplier signs and
normalization as the Cartesian differential expressions.

The Fourier conventions follow Mathlib's `mFourierBasis` on the unit torus
and the Bloch Hamiltonian in Brouder et al., *Exponential Localization of
Wannier Functions in Insulators*, Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance fiberGraphFourierMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance fiberGraphFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex MeasureTheory Set Topology
open scoped Classical

/-- The Hilbert space of the Fourier coefficients of a three-dimensional
unit cell. -/
noncomputable abbrev WannierFiberCoefficients := lp (fun _ : Fin 3 → ℤ => ℂ) 2

/-- Momentum multiplier of a unit-period Fourier mode. -/
noncomputable def wannierFiberModeMomentum (n : Fin 3 → ℤ) (j : Fin 3) : ℂ :=
  ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ)

/-- Free energy multiplier at zero Bloch momentum. -/
noncomputable def wannierFiberModeEnergy (n : Fin 3 → ℤ) : ℂ :=
  ∑ j, wannierFiberModeMomentum n j ^ 2

/-- The joint graph point of one Fourier mode, with a bounded potential
operator on the coefficients. -/
noncomputable def wannierFiberModeGraph (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients)
    (n : Fin 3 → ℤ) : WannierSchrodingerGraph WannierFiberCoefficients :=
  let s : WannierFiberCoefficients := lp.single 2 n 1
  (s, (fun j => wannierFiberModeMomentum n j • s, wannierFiberModeEnergy n • s + V s))

/-- The Cartesian representative of a unit-period Fourier mode. -/
noncomputable def wannierFiberPositionMode (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (∑ j, wannierFiberModeMomentum n j * (I * (x j : ℂ)))

/-- Fourier coefficient computed over the closed unit cube with Lebesgue
measure. The boundary has measure zero. -/
noncomputable def wannierFiberCubeCoefficient (f : (Fin 3 → ℝ) → ℂ)
    (n : Fin 3 → ℤ) : ℂ :=
  ∫ x in Icc (0 : Fin 3 → ℝ) 1, wannierFiberPositionMode (-n) x * f x

/-- The half-open representatives of a torus point, regarded as a point
of the closed unit cube. -/
noncomputable def wannierFourierCubeRepresentative (t : UnitAddTorus (Fin 3)) :
    Fin 3 → unitInterval :=
  let y := UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) t
  fun j => ⟨y.val j, ⟨(y.property j).1.le, by simpa using (y.property j).2⟩⟩

/-- Unit cell Lebesgue measure represented by the half-open fundamental
cube. The boundary representatives are immaterial in (L^2). -/
noncomputable def wannierFourierCellMeasure : Measure (Fin 3 → unitInterval) :=
  Measure.map wannierFourierCubeRepresentative volume

instance wannierFourierCellMeasureFinite : IsFiniteMeasure wannierFourierCellMeasure := by
  unfold wannierFourierCellMeasure
  infer_instance

/-- On the coefficient side, the closure of the Fourier polynomial graphs is
exactly the graph of the coordinate multipliers with bounded potential. -/
theorem wannier_fourier_joint_graph_iff
    (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients)
    (z : WannierSchrodingerGraph WannierFiberCoefficients) :
    z ∈ wannierSchrodingerGraphDomain (range (wannierFiberModeGraph V)) ↔
      (∀ j n, z.2.1 j n = wannierFiberModeMomentum n j * z.1 n) ∧
      (∀ n, (z.2.2 - V z.1) n = wannierFiberModeEnergy n * z.1 n) := by
  sorry

/-- The coordinate representative matches Mathlib's torus Fourier
monomial. In particular this uses the positive Fourier exponent. -/
theorem wannier_fiber_position_mode_eq_torus
    (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    wannierFiberPositionMode n x = UnitAddTorus.mFourier n (fun j => (x j : UnitAddCircle)) := by
  sorry

/-- The Cartesian plane wave is smooth and periodic across all unit-cell
faces. -/
theorem wannier_fiber_position_mode_smooth_periodic (n : Fin 3 → ℤ) :
    ContDiff ℝ 2 (wannierFiberPositionMode n) ∧
      ∀ j x, wannierFiberPositionMode n (x + Pi.single j 1) = wannierFiberPositionMode n x := by
  sorry

/-- The actual Cartesian momentum on a unit-period plane wave is its
Fourier multiplier. -/
theorem wannier_fiber_position_mode_momentum (n : Fin 3 → ℤ) (j : Fin 3)
    (x : Fin 3 → ℝ) :
    wannierSmoothMomentum j (wannierFiberPositionMode n) x =
      wannierFiberModeMomentum n j * wannierFiberPositionMode n x := by
  sorry

/-- Acting on a plane wave, the differential expression gives the free
Fourier energy plus multiplication by the potential. -/
theorem wannier_fiber_position_mode_hamiltonian (V : (Fin 3 → ℝ) → ℂ)
    (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    wannierSmoothSchrodinger V (wannierFiberPositionMode n) x =
      wannierFiberModeEnergy n * wannierFiberPositionMode n x +
        V x * wannierFiberPositionMode n x := by
  sorry

/-- On the smooth periodic core, Fourier coefficients of Cartesian momentum
are the frequency multipliers. Boundary contributions cancel on the
opposite faces of the unit cell. -/
theorem wannier_fiber_cube_coefficient_momentum (f : (Fin 3 → ℝ) → ℂ)
    (hf : ContDiff ℝ 1 f) (hPer : ∀ i x, f (x + Pi.single i 1) = f x)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    wannierFiberCubeCoefficient (wannierSmoothMomentum j f) n =
      wannierFiberModeMomentum n j * wannierFiberCubeCoefficient f n := by
  sorry

/-- The Hamiltonian Fourier coefficient on the full smooth periodic core is
the free energy multiplier plus the coefficient of the physical potential
times the orbital. -/
theorem wannier_fiber_cube_coefficient_hamiltonian (V f : (Fin 3 → ℝ) → ℂ)
    (hV : Continuous V) (hf : ContDiff ℝ 2 f)
    (hPer : ∀ i x, f (x + Pi.single i 1) = f x)
    (n : Fin 3 → ℤ) :
    wannierFiberCubeCoefficient (wannierSmoothSchrodinger V f) n =
      wannierFiberModeEnergy n * wannierFiberCubeCoefficient f n +
        wannierFiberCubeCoefficient (fun x => V x * f x) n := by
  sorry

/-- Fourier representation on the actual unit-cell (L^2) space, from
the measure-preserving half-open representatives of the torus. On smooth
cell restrictions its values are the Lebesgue cube coefficients. -/
theorem wannier_fiber_cube_fourier_coordinates :
    ∃ e : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] WannierFiberCoefficients,
      (∀ (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) (n : Fin 3 → ℤ),
        e (wannierSmoothCellRestriction wannierFourierCellMeasure f hf) n =
          wannierFiberCubeCoefficient f n) ∧
      ∀ (n : Fin 3 → ℤ) (hn : Continuous (wannierFiberPositionMode n)),
        e (wannierSmoothCellRestriction wannierFourierCellMeasure
          (wannierFiberPositionMode n) hn) = lp.single 2 n 1 := by
  sorry

/-- Continuous multiplication by the physical potential on the unit cell. -/
noncomputable def wannierFourierPhysicalPotential (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    Lp ℂ 2 wannierFourierCellMeasure →L[ℂ] Lp ℂ 2 wannierFourierCellMeasure :=
  wannierCellMultiplier wannierFourierCellMeasure
    ⟨fun x => V (fun j => (x j : ℝ)), hV.comp (continuous_pi fun j =>
      continuous_subtype_val.comp (continuous_apply j))⟩

/-- Fourier transform identifies the joint closure of the physical smooth
Schrödinger graph with the closure of the finite polynomial coefficient graph.
The potential on coefficients is the transport of physical multiplication.
The equivalence acts by Fourier transform on each of the graph coordinates. -/
theorem wannier_physical_core_fourier_joint_graph
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    let E := Lp ℂ 2 wannierFourierCellMeasure
    ∃ e : E ≃ₗᵢ[ℂ] WannierFiberCoefficients,
      let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V hV)
      let Dc := wannierSchrodingerGraphDomain
        (wannierPeriodicSchrodingerCore wannierFourierCellMeasure V hV)
      let Df := wannierSchrodingerGraphDomain (range (wannierFiberModeGraph Vc))
      ∃ J : Dc ≃L[ℂ] Df, ∀ z : Dc,
        (J z).val = (e z.val.1, (fun j => e (z.val.2.1 j), e z.val.2.2)) := by
  sorry

/-- The free resolvent coordinates at real momentum parametrize the same
closed joint Fourier graph. The inclusion and the full Hamiltonian
intertwine with their bounded representatives on the coefficient space. -/
theorem wannier_fourier_joint_graph_resolvent_coordinates
    (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients)
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m) :
    let core := range (wannierFiberModeGraph V)
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core) (fun j => (k j : ℂ))
    let Jf := wannierPeriodicFreeInclusion k m hm
    let Hf := 1 - (m : ℂ) • Jf + V ∘L Jf
    ∃ S : D ≃L[ℂ] WannierFiberCoefficients,
      ∀ v : D, J v = Jf (S v) ∧ H v = Hf (S v) := by
  sorry

/-- Fourier resolvent coordinates intertwine inclusion and the entire real
Bloch Hamiltonian on the actual periodic joint graph. One Fourier transform
is used for every momentum, while the graph equivalence may depend on it. -/
theorem wannier_physical_fiber_resolvent_coordinates
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    let μ := wannierFourierCellMeasure
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core) (wannierSchrodingerMomentum core)
    ∃ e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] WannierFiberCoefficients,
      let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V hV)
      ∀ (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m),
        let Jf := wannierPeriodicFreeInclusion k m hm
        let Hf := 1 - (m : ℂ) • Jf + Vc ∘L Jf
        ∃ S : D ≃L[ℂ] WannierFiberCoefficients,
          ∀ v : D, e (J v) = Jf (S v) ∧ e (H (fun i => (k i : ℂ)) v) = Hf (S v) := by
  sorry

end Coelestis.SolidElectronic
