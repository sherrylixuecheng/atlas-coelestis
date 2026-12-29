import CoelestisStatements.Plasma.WoltjerTorusL2InverseCurl
import LerayHopf.Torus.VelocityGalerkin

/-!
# Real transverse Galerkin expansion on the unit three-torus (PL-12)

A real Haar-L² magnetic field is solenoidal in the Leray–Hopf Fourier
sense and has zero mean in each component. Its Galerkin projections
pull back to transverse real Fourier polynomials on the unit cube.
The two conjugate coefficients for each frequency pair contribute a
single cosine–sine term. These polynomials converge strongly in the
physical cell L² norm. Each cutoff has the modal Coulomb inverse and the
exact squared inverse-curl amplitude. The frequency box and convergence use the
vendored Leray–Hopf Galerkin construction (v0.2.1, D-32).
This result concerns the flat torus with the harmonic mode removed.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set LerayHopf
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "Frequency" => (Fin 3 → ℤ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))
local notation "CellL2" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 cellMeasure)

/-- The projections of a mean-zero solenoidal field are nonredundant
transverse Fourier polynomials converging strongly on the physical cell. -/
theorem woltjer_torus_galerkin_real_expansion (u : L2VF)
    (hDiv : DivFreeL2 u)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) :
    ∃ (hMeasure : MeasurePreserving quotientMap cellMeasure haarTorus3)
      (s : ℕ → Finset Frequency) (p : Frequency → Point × Point),
      Monotone s ∧
      (∀ n, s n ⊆ fourierBox n) ∧
      (∀ n m l, m ∈ s n → l ∈ s n → m ≠ -l) ∧
      (∀ m, m ≠ 0 → ∃ n, m ∈ s n ∨ -m ∈ s n) ∧
      Summable (fun m => woltjerModeInner (p m) (p m)) ∧
      (∀ m, woltjerWaveVector m ⬝ᵥ (p m).1 = 0 ∧
        woltjerWaveVector m ⬝ᵥ (p m).2 = 0) ∧
      let P := fun n => woltjerSynthesis
        (fun m : {m // m ∈ s n} => woltjerWaveVector m.1) (fun m => p m.1)
      ∃ hP : ∀ n, MemLp (fun x => asVector (P n x)) 2 cellMeasure,
        (∀ n, (hP n).toLp _ =
          Lp.compMeasurePreserving quotientMap hMeasure (velocityProjection_n n u)) ∧
        (∀ n,
          let k := fun m : {m // m ∈ s n} => woltjerWaveVector m.1
          let a := fun m => woltjerModePotential (k m) (p m.1)
          let A := woltjerSynthesis k a
          (∀ x, woltjerCurl A x = P n x ∧ woltjerDivergence A x = 0) ∧
            ∀ m, woltjerModeInner (a m) (a m) =
              woltjerModeInner (p m.1) (p m.1) / (k m ⬝ᵥ k m)) ∧
        Tendsto (fun n => (hP n).toLp _) atTop
          (𝓝 (Lp.compMeasurePreserving quotientMap hMeasure u : CellL2)) := by
  sorry

end Coelestis.Plasma
