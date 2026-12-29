import CoelestisShared.WannierL2BlochOperators
import CoelestisShared.WannierPeriodicFreeFiber
import CoelestisStatements.SolidElectronic.WannierIntrinsicLocalization
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import CoelestisStatements.SolidElectronic.WannierCompactInverseEigenbasis

/-!
# BS-15 · Compact resolvents of Schrödinger graph fibers

Bounded perturbations preserve a compact graph resolvent wherever the
Neumann correction of the free inverse converges. We use the common
graph-domain formulation of the periodic Bloch fibers.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, for the isolated-band Bloch formulation.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Set Module.End
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

/-- A bounded perturbation of a graph fiber has a compact ambient
resolvent once its norm times the reference resolvent norm is below one. -/
theorem wannier_graph_compact_resolvent_bounded_perturbation
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (J G : D →L[ℂ] E) (B₀ : E →L[ℂ] D) (V : E →L[ℂ] E)
    (hLeft : B₀ ∘L G = 1) (hRight : G ∘L B₀ = 1)
    (hCompact : IsCompactOperator (J ∘L B₀))
    (hSmall : ‖V‖ * ‖J ∘L B₀‖ < 1) :
    ∃ B : E →L[ℂ] D, B ∘L (G - V ∘L J) = 1 ∧
      (G - V ∘L J) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) := sorry

/-- A compact resolvent at one real reference point provides a complete
real eigenbasis of the graph fiber. The eigenvectors lift to the original
common domain. -/
theorem wannier_compact_graph_resolvent_real_eigenbasis
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (hJ : Function.Injective J)
    (hSym : ∀ u v, inner ℂ (H u) (J v) = inner ℂ (J u) (H v))
    (w : ℝ) (B : E →L[ℂ] D)
    (hL : B ∘L ((w : ℂ) • J - H) = 1) (hR : ((w : ℂ) • J - H) ∘L B = 1)
    (hCompact : IsCompactOperator (J ∘L B)) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ),
      (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := sorry

/-- A diagonal Fourier multiplier whose entries vanish outside finite
sets at each positive threshold is compact in operator norm. -/
theorem wannier_fourier_diagonal_compact {ι : Type*}
    (a : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M)
    (hTail : ∀ ε : ℝ, 0 < ε → Set.Finite {i | ε ≤ ‖a i‖}) :
    IsCompactOperator (wannierFourierDiagonal a M hM ha) := sorry

private lemma periodicFreeEnergy_finite_sublevel (k : Fin 3 → ℝ) (L : ℝ) (hL : 0 ≤ L) :
    Set.Finite {n : Fin 3 → ℤ | wannierPeriodicFreeEnergy k n ≤ L} := by
  let N (j : Fin 3) : ℤ := ⌈(Real.sqrt L + |k j|) / (2 * Real.pi)⌉
  refine (Set.Finite.pi' fun j => Set.finite_Icc (-N j) (N j)).subset ?_
  intro n hn
  intro j
  have hsq : (2 * Real.pi * (n j : ℝ) + k j)^2 ≤ L :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (2 * Real.pi * (n i : ℝ) + k i))
      (Finset.mem_univ j)).trans hn
  have habs : |2 * Real.pi * (n j : ℝ) + k j| ≤ Real.sqrt L := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hL]
    exact hsq
  have htri := abs_sub (2 * Real.pi * (n j : ℝ) + k j) (k j)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos Real.two_pi_pos] at htri
  have hN : |(n j : ℝ)| ≤ (N j : ℝ) :=
    ((le_div_iff₀ Real.two_pi_pos).mpr (by linarith)).trans (Int.le_ceil _)
  have hh := abs_le.mp hN
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

/-- The concrete free inclusion has compact Fourier tails, is
injective and symmetric, and has norm at most the inverse shift. -/
theorem wannier_periodic_free_inclusion_properties
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m) :
    let J := wannierPeriodicFreeInclusion k m hm
    IsCompactOperator J ∧ Function.Injective J ∧ J.IsSymmetric ∧ ‖J‖ ≤ m⁻¹ := sorry

/-- At each real momentum, the free diagonal graph fiber plus a bounded
symmetric perturbation has a compact resolvent and a complete eigenbasis.
The domain is parametrized by the reference free resolvent. -/
theorem wannier_fourier_fiber_compact_resolvent_and_eigenbasis
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (V : lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2)
    (hV : V.IsSymmetric) (hmV : ‖V‖ < m) :
    let J := wannierPeriodicFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (∃ B, B ∘L ((-((m : ℝ) : ℂ)) • J - H) = 1 ∧ ((-((m : ℝ) : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B)) ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (lp (fun _ : Fin 3 → ℤ => ℂ) 2))
      (u : ι → lp (fun _ : Fin 3 → ℤ => ℂ) 2) (eig : ι → ℝ),
      (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := sorry

/-- A continuous graph equivalence and a unitary equivalence of the
ambient spaces transport the compact reference resolvent and the full
lifted eigenbasis of a Fourier realization to the physical domain. -/
theorem wannier_graph_spectral_data_transport
    {D D' E E' ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup D'] [NormedSpace ℂ D']
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    (J H : D →L[ℂ] E) (J' H' : D' →L[ℂ] E')
    (S : D ≃L[ℂ] D') (T : E ≃ₗᵢ[ℂ] E')
    (hJ : ∀ v, T (J v) = J' (S v)) (hH : ∀ v, T (H v) = H' (S v))
    (w : ℂ) (B' : E' →L[ℂ] D')
    (hL' : B' ∘L (w • J' - H') = 1) (hR' : (w • J' - H') ∘L B' = 1)
    (hCompact : IsCompactOperator (J' ∘L B'))
    (b' : HilbertBasis ι ℂ E') (u' : ι → D') (eig : ι → ℝ)
    (hLift : ∀ i, J' (u' i) = b' i) (hEig : ∀ i, H' (u' i) = (eig i : ℂ) • b' i) :
    (∃ B : E →L[ℂ] D, B ∘L (w • J - H) = 1 ∧
      (w • J - H) ∘L B = 1 ∧ IsCompactOperator (J ∘L B)) ∧
    ∃ (b : HilbertBasis ι ℂ E) (u : ι → D), (∀ i, J (u i) = b i) ∧
      ∀ i, H (u i) = (eig i : ℂ) • b i := sorry

/-- A compact reference resolvent makes every point with trivial graph
eigenspace a bounded graph resolvent point. This applies pointwise to
each point of a contour that avoids graph eigenvalues. -/
theorem wannier_graph_invertible_of_compact_reference_and_no_eigenvector
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w z : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hR : (w • J - H) ∘L B = 1)
    (hCompact : IsCompactOperator (J ∘L B))
    (hNo : ∀ v : D, H v = z • J v → v = 0) :
    WannierGraphInvertible (z • J - H) := sorry

/-- Avoiding the complete list of real fiber eigenvalues suffices for
bounded graph invertibility at any complex parameter. -/
theorem wannier_graph_invertible_off_complete_eigenvalues
    {D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (hJ : Function.Injective J)
    (hSym : ∀ u v, inner ℂ (H u) (J v) = inner ℂ (J u) (H v))
    (w z : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hR : (w • J - H) ∘L B = 1)
    (hCompact : IsCompactOperator (J ∘L B))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (hAvoid : ∀ i, z ≠ (eig i : ℂ)) :
    WannierGraphInvertible (z • J - H) := sorry

end Coelestis.SolidElectronic
