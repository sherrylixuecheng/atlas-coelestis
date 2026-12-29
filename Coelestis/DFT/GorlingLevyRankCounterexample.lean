import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# DF-19 · Rank obstruction to a local fixed-density branch

In a two-site, one-particle system the reference occupies site zero. The reference Hamiltonian
is diagonal with energies zero and one, and the interaction exchanges the sites. The density
observables are the site projectors, and only the potential on site one can vary.

The unpinned projector annihilates the reference, so its potential direction has zero linear
response. Fixed density at site one forces that component of the state to vanish, and
intermediate normalization fixes the other component. The eigenvalue equation at site one then
forces the coupling to vanish, independent of the potential.

This finite example tests dropping the rank hypothesis from the local branch theorem.
Catalogue id: DF-19. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.DFT

namespace GorlingLevyRankCounterexample

abbrev State := EuclideanSpace ℂ (Fin 2)

noncomputable def reference : State := EuclideanSpace.single 0 1

noncomputable def referenceHamiltonian : State →L[ℂ] State :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![0, 1])

noncomputable def interaction : State →L[ℂ] State :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 1, 0]

/-- The site-one projector is also the reference Hamiltonian in this model. -/
noncomputable def siteDensity : Option Unit → State →L[ℂ] State
  | none => ContinuousLinearMap.id ℂ State - referenceHamiltonian
  | some _ => referenceHamiltonian

/-- The specialization of `glPinnedPotential` with the only adjustable site indexed by `Unit`.
The sum has one summand and the coefficient of the `none` site is pinned to zero. -/
noncomputable def pinnedPotential (u : Unit → ℝ) : State →L[ℝ] State :=
  u () • (siteDensity (some ())).restrictScalars ℝ

/-- The normalized density used in the branch theorem, evaluated at a site of this model. -/
noncomputable def normalizedDensity (r : Option Unit) (ψ : State) : ℝ :=
  (⟪ψ, siteDensity r ψ⟫_ℂ).re / ‖ψ‖ ^ 2

end GorlingLevyRankCounterexample

open GorlingLevyRankCounterexample

private theorem referenceHamiltonian_apply (x : State) (i : Fin 2) :
    referenceHamiltonian x i = ![(0 : ℂ), 1] i * x i := by
  change (Matrix.mulVec (Matrix.diagonal ![0, 1]) (fun j => x j)) i = _
  simp [Matrix.mulVec_diagonal]

/-- All the hypotheses of the finite fixed-density branch theorem at reference energy zero
and particle number one hold except rank. At every nonzero coupling and for every pinned
potential, the eigenvalue equation, reference normalization and fixed densities are incompatible. -/
theorem gorlingLevy_rank_counterexample :
    reference ≠ 0 ∧
    (∀ x y, ⟪referenceHamiltonian x, y⟫_ℂ = ⟪x, referenceHamiltonian y⟫_ℂ) ∧
    referenceHamiltonian reference = ((0 : ℝ) : ℂ) • reference ∧
    (∀ w, referenceHamiltonian w = ((0 : ℝ) : ℂ) • w → ∃ z : ℂ, w = z • reference) ∧
    (∀ w, ⟪reference, w⟫_ℂ = 0 → w ≠ 0 →
      0 < (⟪w, referenceHamiltonian w - ((0 : ℝ) : ℂ) • w⟫_ℂ).re) ∧
    (∀ r x y, ⟪siteDensity r x, y⟫_ℂ = ⟪x, siteDensity r y⟫_ℂ) ∧
    (∀ x, (∑ r, siteDensity r x) = ((1 : ℝ) : ℂ) • x) ∧
    ¬ (∀ u : Unit → ℝ, (∃ z : ℂ, pinnedPotential u reference =
      z • reference) → u = 0) ∧
    ∀ (t : ℝ), t ≠ 0 → ∀ u : Unit → ℝ,
      ¬ ∃ (ψ : State) (energy : ℂ),
        ((referenceHamiltonian.restrictScalars ℝ) + t • (interaction.restrictScalars ℝ) -
          pinnedPotential u) ψ = energy • ψ ∧
        ⟪reference, ψ⟫_ℂ = ⟪reference, reference⟫_ℂ ∧
        ∀ r, normalizedDensity r ψ = normalizedDensity r reference := by
  have hReference : reference ≠ 0 := by
    intro h
    have hFirst := congrArg (fun x : State => x 0) h
    simp [reference] at hFirst
  have hHermHamiltonian (x y : State) :
      ⟪referenceHamiltonian x, y⟫_ℂ = ⟪x, referenceHamiltonian y⟫_ℂ := by
    simp [PiLp.inner_apply, referenceHamiltonian_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have hReferenceEnergy : referenceHamiltonian reference = ((0 : ℝ) : ℂ) • reference := by
    ext i
    fin_cases i <;> simp [reference, referenceHamiltonian_apply]
  refine ⟨hReference, hHermHamiltonian, hReferenceEnergy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hSecond := congrArg (fun x : State => x 1) hw
    have hSecondZero : w 1 = 0 := by
      simpa [referenceHamiltonian_apply] using hSecond
    refine ⟨w 0, ?_⟩
    ext i
    fin_cases i <;> simp [reference, hSecondZero, PiLp.smul_apply]
  · intro w hw hwNonzero
    have hFirstZero : w 0 = 0 := by
      simpa [reference, EuclideanSpace.inner_single_left] using hw
    have hExcited : referenceHamiltonian w = w := by
      ext i
      fin_cases i <;> simp [referenceHamiltonian_apply, hFirstZero]
    rw [hExcited, Complex.ofReal_zero, zero_smul, sub_zero]
    change 0 < RCLike.re ⟪w, w⟫_ℂ
    rw [← norm_sq_eq_re_inner]
    exact pow_pos (norm_pos_iff.mpr hwNonzero) 2
  · intro r x y
    cases r <;> simp [siteDensity, inner_sub_left, inner_sub_right, hHermHamiltonian]
  · intro x
    simp [Fintype.sum_option, siteDensity]
  · intro hRank
    have hZero := hRank (fun _ => 1) ⟨0, by
      simp [pinnedPotential, siteDensity, hReferenceEnergy]⟩
    have hAtUnit := congrFun hZero ()
    norm_num at hAtUnit
  · intro t ht u
    rintro ⟨ψ, energy, hEigen, hNorm, hFixed⟩
    have hFirst : ψ 0 = 1 := by
      simpa [reference, EuclideanSpace.inner_single_left] using hNorm
    have hStateNonzero : ψ ≠ 0 := by
      intro hZero
      simp [hZero] at hFirst
    have hSiteOneDensity := hFixed (some ())
    have hNormSquare : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hStateNonzero)
    have hSiteOneQuotient : (⟪ψ, referenceHamiltonian ψ⟫_ℂ).re / ‖ψ‖ ^ 2 = 0 := by
      simpa [normalizedDensity, siteDensity, hReferenceEnergy] using hSiteOneDensity
    have hSiteOneNumerator := (div_eq_zero_iff.mp hSiteOneQuotient).resolve_right hNormSquare
    have hSecondZero : ψ 1 = 0 := by
      apply Complex.normSq_eq_zero.mp
      simpa [Complex.normSq_apply, PiLp.inner_apply, referenceHamiltonian_apply,
        Fin.sum_univ_two, RCLike.inner_apply'] using hSiteOneNumerator
    have hSwap : interaction ψ 1 = ψ 0 := by
      change ∑ j, (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 j * ψ j = _
      simp [Fin.sum_univ_two]
    have hSecond := congrArg (fun x : State => x 1) hEigen
    have htComplex : (t : ℂ) = 0 := by
      simpa [pinnedPotential, siteDensity, PiLp.smul_apply, Complex.real_smul,
        referenceHamiltonian_apply, hSwap, hFirst, hSecondZero] using hSecond
    exact ht (Complex.ofReal_eq_zero.mp htComplex)

end Coelestis.DFT
