import CoelestisStatements.QuantumFieldTheory.QEDPolarizationTransverseReduction

/-!
# QF-13 draft · Euclidean one-loop Ward identity with Pauli–Villars subtraction

Use the angularly reduced, shifted Euclidean fermion-loop numerator, with the
charge squared factored out and loop measure `d⁴ℓ/(2π)⁴`. For squared mass
`s` and Feynman weight `w = x(1-x)`, the denominator is
`(u+s+w Q²)²` in squared radius `u`. The even spin trace has the
`8 ℓᵢℓⱼ` and `-8w qᵢqⱼ` terms and metric term
`4 δᵢⱼ(-u+w Q²-s)`. Its centered Euclidean angular mean uses
`⟨ℓᵢℓⱼ⟩ = δᵢⱼ u/4`. This spin numerator and angular average are the
starting point; the theorem does not perform a Wick rotation or move the
loop momentum in a divergent integral.

The massless species and the two auxiliary species have squared masses
`0, M, 2M` and weights `1, -2, 1`. The longitudinal radial remainder
is a boundary term. Its linearly divergent and constant parts cancel
among the species, yielding the Ward identity at fixed Feynman parameter.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Euclidean squared magnitude of the four external components. -/
noncomputable def qedPVQSq (q : Lorentz.Vector) : ℝ :=
  ∑ k : Fin 1 ⊕ Fin 3, q k ^ 2

/-- Radial integrand of a single fermion species after angular averaging.
The angular measure in squared radius is `π² u du`. -/
noncomputable def qedPVSpeciesDensity (q : Lorentz.Vector)
    (i j : Fin 1 ⊕ Fin 3) (w s u : ℝ) : ℝ :=
  let δ : ℝ := if i = j then 1 else 0
  4 * (δ * (-u / 2 + w * qedPVQSq q - s) - 2 * w * q i * q j) *
    u / (u + (s + w * qedPVQSq q)) ^ 2

/-- Component of the centered, angularly reduced single-species loop at cutoff `Λ`. -/
noncomputable def qedPVSpeciesCutoff (q : Lorentz.Vector)
    (i j : Fin 1 ⊕ Fin 3) (w s Λ : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..Λ, qedPVSpeciesDensity q i j w s u) / (16 * Real.pi ^ 2)

/-- The common-cutoff Pauli–Villars combination, before the cutoff is removed. -/
noncomputable def qedPVPolarizationCutoff (q : Lorentz.Vector)
    (i j : Fin 1 ⊕ Fin 3) (w M Λ : ℝ) : ℝ :=
  qedPVSpeciesCutoff q i j w 0 Λ - 2 * qedPVSpeciesCutoff q i j w M Λ +
    qedPVSpeciesCutoff q i j w (2 * M) Λ

/-- The scalar radial combination at a given cutoff. -/
noncomputable def qedPVRadialCutoff (D M Λ : ℝ) : ℝ :=
  qedRadialPolarization D Λ - 2 * qedRadialPolarization (M + D) Λ +
    qedRadialPolarization (2 * M + D) Λ

/-- Its limit as the common radial cutoff is removed at fixed regulator masses. -/
noncomputable def qedPVRadial (D M : ℝ) : ℝ :=
  (Real.log (M + D) - Real.log D) -
    (Real.log (2 * M + D) - Real.log (M + D))

/-- The single-species integral contains a transverse term and an explicit
metric boundary term. -/
theorem qed_pv_species_cutoff_eval (q : Lorentz.Vector) (i j : Fin 1 ⊕ Fin 3)
    (w s : ℝ) {Λ : ℝ} (hD : 0 < s + w * qedPVQSq q) (hΛ : 0 ≤ Λ) :
    qedPVSpeciesCutoff q i j w s Λ =
      (1 / (2 * Real.pi ^ 2)) * w *
        ((if i = j then 1 else 0) * qedPVQSq q - q i * q j) *
        qedRadialPolarization (s + w * qedPVQSq q) Λ -
      (if i = j then 1 else 0) / (8 * Real.pi ^ 2) *
        (Λ ^ 2 / (Λ + (s + w * qedPVQSq q))) := by
  sorry

/-- Removing the radial cutoff at fixed positive Pauli–Villars gap gives
the stated transverse tensor with the finite Pauli–Villars scalar. -/
theorem qed_pv_tensor_limit (q : Lorentz.Vector) (i j : Fin 1 ⊕ Fin 3)
    {w M : ℝ} (hD : 0 < w * qedPVQSq q) (hM : 0 < M) :
    Tendsto (qedPVPolarizationCutoff q i j w M) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * w *
        ((if i = j then 1 else 0) * qedPVQSq q - q i * q j) *
        qedPVRadial (w * qedPVQSq q) M)) := by
  sorry

/-- The external four-momentum contracts the regulated tensor to zero
as the common radial cutoff is removed. -/
theorem qed_pv_ward (q : Lorentz.Vector) (j : Fin 1 ⊕ Fin 3)
    {w M : ℝ} (hD : 0 < w * qedPVQSq q) (hM : 0 < M) :
    Tendsto (fun Λ => ∑ i : Fin 1 ⊕ Fin 3,
      q i * qedPVPolarizationCutoff q i j w M Λ) atTop (𝓝 0) := by
  sorry

/-- The existing off-diagonal extraction, applied to all three species at
the same cutoff, extracts precisely the Pauli–Villars scalar in this tensor. -/
theorem qed_pv_offDiagonal_cutoff {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x : ℝ) {M Λ : ℝ} (hD : 0 < x * (1 - x) * qedPVQSq q)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) :
    let w := x * (1 - x)
    let D := w * qedPVQSq q
    qedPVPolarizationCutoff q (Sum.inr i) (Sum.inr j) w M Λ =
      -(q (Sum.inr i) * q (Sum.inr j)) *
        (qedEuclideanOffDiagonalScalar i j q x D Λ -
          2 * qedEuclideanOffDiagonalScalar i j q x (M + D) Λ +
          qedEuclideanOffDiagonalScalar i j q x (2 * M + D) Λ) := by
  sorry

/-- The Feynman-parameter integral of the contracted massless tensor tends to
zero at fixed regulator masses. The bound on the longitudinal boundary
term is uniform over the open parameter interval. -/
theorem qed_pv_integrated_ward (q : Lorentz.Vector) (j : Fin 1 ⊕ Fin 3)
    {M : ℝ} (hQ : 0 < qedPVQSq q) (hM : 0 < M) :
    Tendsto (fun Λ => ∫ x in Ioo (0 : ℝ) 1, ∑ i : Fin 1 ⊕ Fin 3,
      q i * qedPVPolarizationCutoff q i j (x * (1 - x)) M Λ) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
