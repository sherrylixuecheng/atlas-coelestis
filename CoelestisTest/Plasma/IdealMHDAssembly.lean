import Coelestis.Plasma.IdealMHDAssembly

/-! PL-06 · Tests for the ideal-MHD assembly: all hypotheses of the headline hold together for
a uniform magnetic field B₀ in a plasma of unit density at rest (zero pressure and internal
energy, flow map X(s, y) = y), and a known answer for the flux density of B₀ through the
horizontal unit square element. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.ContinuumMechanics MeasureTheory Set
open scoped Matrix

/-- Non-vacuity: a uniform field B₀ in a plasma of unit density at rest satisfies every
hypothesis of `ideal_mhd_conservation_and_frozen_flux`, for any box, surface and measure. -/
example (a b : Fin 3 → ℝ) (hab : a ≤ b) (t : ℝ) (B₀ : Fin 3 → ℝ)
    (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s₀ s₁ : ℝ) :
    (∫ z, (materialFluxFrame B₀ (fderiv ℝ (fun w => S w) z (1, 0))
      (fderiv ℝ (fun w => S w) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame B₀ (fderiv ℝ (fun w => S w) z (1, 0))
      (fderiv ℝ (fun w => S w) z (0, 1))).det ∂m := by
  have h := ideal_mhd_conservation_and_frozen_flux a b hab t
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => B₀)
    contDiff_const contDiff_const contDiff_const contDiff_const contDiff_const
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ _ => by
      refine ⟨by simp, by simp, by simp, fun i => by
        simp only [cartesianCurl, Matrix.zero_apply, sub_self]
        fin_cases i <;> simp [crossProduct], ?_⟩
      rw [induction_curl_cross_identity]
      simp)
    Prod.snd contDiff_snd (fun _ _ => by rw [fderiv_snd]; rfl)
    (fun _ _ => by simp [patchDeformationMatrix, Matrix.trace])
    (fun _ _ => by
      simp [patchDeformationMatrix, cartesianCurl, Function.uncurry_def]
      funext i
      fin_cases i <;> rfl)
    S hS m s₀ s₁
  exact h.2.2.2

/-- Known answer: the flux density of B₀ through the surface element spanned by the first
two coordinate vectors is its third component. -/
example (B₀ : Fin 3 → ℝ) :
    (materialFluxFrame B₀ (Pi.single 0 1) (Pi.single 1 1)).det = B₀ 2 := by
  simp [Matrix.det_fin_three, materialFluxFrame, Pi.single_apply]

/-- Known answer: unit density at rest has zero mass rate in every box
(the mass clause of the jet-form balance). -/
example (a b : Fin 3 → ℝ) (hab : a ≤ b) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => ∫ _ in Icc a b, (1 : ℝ)) 0 t := by
  have h := ideal_mhd_box_mass_of_jets a b hab t (fun _ _ => 1) (fun _ _ => 0)
    contDiff_const contDiff_const (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ => hasDerivAt_const _ _)
    (fun _ _ _ => ⟨hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ _ => by simp)
  simpa [mhdBoxFlux] using h

/-- Non-vacuity with a moving plasma: unit density drifting at a uniform velocity `U` through a
uniform field `B₀`, with the translating flow map `X(s, y) = y + s • U`. The frozen-flux clause
then compares the flux through the surface `S` carried along by the flow at two times. -/
example (a b : Fin 3 → ℝ) (hab : a ≤ b) (t : ℝ) (U B₀ : Fin 3 → ℝ)
    (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s₀ s₁ : ℝ) :
    (∫ z, (materialFluxFrame B₀ (fderiv ℝ (fun w => S w + s₁ • U) z (1, 0))
      (fderiv ℝ (fun w => S w + s₁ • U) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame B₀ (fderiv ℝ (fun w => S w + s₀ • U) z (1, 0))
      (fderiv ℝ (fun w => S w + s₀ • U) z (0, 1))).det ∂m := by
  have hXd (q : ℝ × (Fin 3 → ℝ)) :
      HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => p.2 + p.1 • U)
        ((ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)) +
          (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight U) q := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul_const U)
    exact h
  have h := ideal_mhd_conservation_and_frozen_flux a b hab t
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => U) (fun _ _ => B₀)
    contDiff_const contDiff_const contDiff_const contDiff_const contDiff_const
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (fun _ _ => by
      refine ⟨by simp, by simp, by simp, fun i => by
        simp only [cartesianCurl, Matrix.zero_apply, sub_self]
        fin_cases i <;> simp [crossProduct], ?_⟩
      rw [induction_curl_cross_identity]
      simp)
    (fun p => p.2 + p.1 • U) (contDiff_snd.add (contDiff_fst.smul contDiff_const))
    (fun s y => by rw [(hXd (s, y)).fderiv]; simp)
    (fun _ _ => by simp [patchDeformationMatrix, Matrix.trace])
    (fun _ _ => by
      simp [patchDeformationMatrix, cartesianCurl, Function.uncurry_def]
      funext i
      fin_cases i <;> rfl)
    S hS m s₀ s₁
  exact h.2.2.2

end CoelestisTest.Plasma
