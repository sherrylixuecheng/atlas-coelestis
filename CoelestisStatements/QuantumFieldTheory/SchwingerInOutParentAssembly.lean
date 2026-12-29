import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianCutoffUniversalityAssembly
import CoelestisStatements.QuantumFieldTheory.SchwingerEuclideanHeatTrace

/-!
# QF-25 · Constant-field spinor imaginary one-loop action

The in–out imaginary density is obtained by exhausting the Fourier
projections of the periodic Dirac mixed-boundary operator at fixed
box volume, followed by the box limit. Exact prepared Dirac initial
data, the unitary spin blocks and an explicit regulator path suffice.
The independently derived Dirac-square heat-log density has the
vacuum and charge terms subtracted before continuation. Its full
clockwise electric boundary and the box construction give the same
Schwinger series for positive mass and field strength.

The statement concerns twice the imaginary density in the external
homogeneous field. Catalogue parent QF-25.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Matrix MeasureTheory
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

/-- Explicit periodic-box and pulse schedule. The transverse side
length is `2π(n+1)`, as in the Fourier projection assembly. -/
def schwingerInOutBoxLength (n : ℕ) : ℝ := 4 * ((n : ℝ) + 1) ^ 4

/-- The positive-mass Schwinger series for twice the imaginary
spinor one-loop Lagrangian in a prescribed electric field. -/
noncomputable def schwingerInOutDecaySeries (b m : ℝ) : ℝ :=
  b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
    Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2

/-- The specified in–out periodic regulator yields the Schwinger
series after the entire Fourier lattice has been exhausted in
each sufficiently large box. The vacuum and charge subtracted
spectral heat-log has the same imaginary electric boundary. -/
theorem schwinger_constant_field_in_out_imaginary (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    let L := schwingerInOutBoxLength
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let A := schwingerInOutDecaySeries b m
    (∃ (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
      (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ),
      (∀ n j k, (U n j k)ᴴ * U n j k = 1 ∧ U n j k * (U n j k)ᴴ = 1 ∧ ∀ q : ℝ,
        (U n j k)ᴴ * schwingerDiracFourHamiltonian m
          (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2 q * U n j k =
          schwingerDiracSpinDirectSum q (M n j)) ∧
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0 ∧
        IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
        (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) ∧
      (∀ᶠ n in atTop,
        Tendsto (fun S => -Real.log (Complex.normSq (schwingerProjectedSwitchedDet
          b m (L n) (L n) n S (U n) (u n) (v n) (uVac n) (vVac n))) /
          (L n * L n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
          (𝓝 (schwingerFullBoxImaginaryDensity b m (L n) (L n) n
            (U n) (u n) (v n) (uVac n) (vVac n)))) ∧
      Tendsto (fun n => schwingerFullBoxImaginaryDensity b m (L n) (L n) n
        (U n) (u n) (v n) (uVac n) (vVac n)) atTop (𝓝 A)) ∧
    (∀ K cutoff : ℝ, 0 < K → 0 < cutoff →
      Tendsto (fun k : ℝ => ∫ s in Set.Ioi cutoff,
        -(Real.exp (-s * m ^ 2) / (2 * s)) *
          (schwingerEuclideanHeatDensity K k s - schwingerEuclideanHeatDensity k k s -
            K ^ 2 / (12 * Real.pi ^ 2))) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s in Set.Ioi cutoff, (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re))) ∧
    (∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun s : ℝ => schwingerMagneticProperTimeKernel
        ((ε : ℂ) - (b : ℂ) * I) m (s : ℂ)) (Set.Ioi 0)) ∧
    Tendsto (fun ε : ℝ => 2 * (∫ s in Set.Ioi (0 : ℝ),
      schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * I) m (s : ℂ)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  sorry

end Coelestis.QuantumFieldTheory
