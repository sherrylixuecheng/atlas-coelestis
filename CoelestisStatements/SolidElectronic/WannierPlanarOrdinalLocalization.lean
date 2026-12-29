import CoelestisStatements.SolidElectronic.WannierCompositeGapSelection
import CoelestisStatements.SolidElectronic.WannierTwoDimensionalPhysicalLocalization

/-!
# BS-15 · Ordinal windows for planar fibers

Pointwise gaps at two fixed spectral ordinals yield continuous periodic cuts
and the intrinsic two-dimensional Wannier criterion for a covariant planar
graph family with compact resolvents. The hypotheses on the graph and its real
spectral data are the interface to the periodic Schrödinger realization.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

/-- Two pointwise ordinal gaps suffice to obtain the planar analytic
projector and its intrinsic Chern-flux localization criterion. -/
theorem wannier_planar_graph_ordinal_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : ℂ × ℂ → D →L[ℂ] E) (U : ℂ × ℂ → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ (z : Fin 3 → ℂ) j v,
      let y := Function.update z j (z j + 2 * Real.pi)
      H (y 0, y 1) (S j v) = T j (H (z 0, z 1) v))
    (hTriv : ∀ (z : Fin 3 → ℂ) j,
      let y := Function.update z j (z j + 2 * Real.pi)
      U (y 0, y 1) * (T j).toContinuousLinearMap = U (z 0, z 1))
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z) (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x y : ℝ, star (U (x, y)) = Ring.inverse (U (x, y)))
    (hInj : Function.Injective J)
    (hSym : ∀ (x : ℝ × ℝ) v w, inner ℂ (H (x.1, x.2) v) (J w) =
      inner ℂ (J v) (H (x.1, x.2) w))
    (w : ℂ) (B : ℝ × ℝ → E →L[ℂ] D)
    (hL : ∀ x : ℝ × ℝ, B x ∘L (w • J - H (x.1, x.2)) = 1)
    (hR : ∀ x : ℝ × ℝ, (w • J - H (x.1, x.2)) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : ℝ × ℝ → HilbertBasis ι ℂ E) (u : ℝ × ℝ → ι → D)
    (eig : ℝ × ℝ → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ (x : ℝ × ℝ) i, H (x.1, x.2) (u x i) = (eig x i : ℂ) • b x i)
    (L : ℝ) (hLower : ∀ x i, L ≤ eig x i)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂)
    (hIsolated : ∀ x : ℝ × ℝ, (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₂ c)) :
    ∃ (α β : ℝ × ℝ → ℝ) (C : ℝ × ℝ → Finset ι) (r : ℕ)
      (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1, x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1, x.2)) n₂ (β x) ∧ α x < β x) ∧
      (∀ x i, i ∈ C x ↔ α x < eig x i ∧ eig x i < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ (x : ℝ × ℝ), ((x.1 : ℂ), (x.2 : ℂ)) ∈ t ∧
        Q (x.1, x.2) = U (x.1, x.2) * wannierGraphRiesz J (H (x.1, x.2))
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U (x.1, x.2))) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := by
  sorry

/-- The physical planar Schrödinger graph with two isolated ordinals has
an intrinsic localization criterion, with the entire planar Bloch phase
acting in Fourier coordinates. -/
theorem wannier_planar_schrodinger_ordinal_cluster_localization
    (V : C(UnitAddTorus (Fin 2), ℝ)) (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierPlanarFourierCoefficients
    let m : ℝ := ‖wannierPlanarFourierPotential V‖ + 1
    let hm : 0 < m := by dsimp [m]; positivity
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm
    let U := wannierPlanarFourierPhase
    ∀ (hIsolated : ∀ x : ℝ × ℝ, (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₂ c)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ)
      (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1, x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1, x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ (x : ℝ × ℝ), let z : ℂ × ℂ := (x.1, x.2)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := by
  sorry

end Coelestis.SolidElectronic
