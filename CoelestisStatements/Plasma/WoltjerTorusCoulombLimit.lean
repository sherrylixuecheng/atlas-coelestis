import CoelestisStatements.Plasma.WoltjerTorusGalerkinExpansion

/-!
# Strong Coulomb-potential cutoff limit on the unit three-torus (PL-12)

A real Haar-L² field satisfies Fourier solenoidality and has vanishing
harmonic coefficient. The nested Galerkin fields converge strongly on
the physical unit cell. The inverse-curl multiplier bounds the squared
potential tail by the squared magnetic tail, so the explicit Coulomb
cutoffs also converge strongly. Periodic integration by parts identifies
the weak curl and divergence of their limit. Helicity is the integrated
potential–field pairing, and magnetic permeability is normalized to one.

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

/-- The physical Leray–Hopf Galerkin fields and their explicit modal
potentials converge strongly, and the potential limit is a weak Coulomb
inverse satisfying the sharp helicity inequality. -/
theorem woltjer_torus_galerkin_coulomb_limit (u : L2VF)
    (hDiv : DivFreeL2 u)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) :
    let B : Point → Point := fun x i => u (quotientMap x) i
    ∃ (hMeasure : MeasurePreserving quotientMap cellMeasure haarTorus3)
      (s : ℕ → Finset Frequency) (p : Frequency → Point × Point) (A : Point → Point),
      Monotone s ∧
      (∀ n m l, m ∈ s n → l ∈ s n → m ≠ -l) ∧
      (∀ m, woltjerWaveVector m ⬝ᵥ (p m).1 = 0 ∧
        woltjerWaveVector m ⬝ᵥ (p m).2 = 0) ∧
      let Aₙ := fun n => woltjerSynthesis
        (fun m : {m // m ∈ s n} => woltjerWaveVector m.1)
        (fun m => woltjerModePotential (woltjerWaveVector m.1) (p m.1))
      let Bₙ := fun n => woltjerSynthesis
        (fun m : {m // m ∈ s n} => woltjerWaveVector m.1) (fun m => p m.1)
      ∃ (hA : MemLp (fun x => asVector (A x)) 2 cellMeasure)
        (hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure)
        (hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure),
        (∀ n, (hBₙ n).toLp _ =
          Lp.compMeasurePreserving quotientMap hMeasure (velocityProjection_n n u)) ∧
        Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) ∧
        (∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
          torusIntegral (fun x => B x ⬝ᵥ C x) =
            torusIntegral (fun x => A x ⬝ᵥ torusCurl C x)) ∧
        (∀ φ : Point → ℝ, ContDiff ℝ 1 φ → TorusPeriodic φ →
          torusIntegral (fun x => A x ⬝ᵥ torusGrad φ x) = 0) ∧
        (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
          torusIntegral (fun x => B x ⬝ᵥ B x) := by
  sorry

end Coelestis.Plasma
