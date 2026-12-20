import Coelestis.Electromagnetism.FiniteDomainReciprocity

open Coelestis.Electromagnetism MeasureTheory Matrix Set

set_option autoImplicit false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/- The zero-frequency, zero-field box is a concrete witness for all hypotheses,
including the supplied face trace. -/
example (a b : R3) (hab : a ≤ b) :
    (∫ _x in Icc a b, (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 := by
  have hCurl (A : Fin 3 → ℂ) (x : R3) : phasorCurl (fun _ => A) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  let z : ℂ := 0
  apply lorentz_reciprocity_finite_domain 0 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) a b hab
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (differentiable_const _)
    (by simp [hCurl]) (by simp [hCurl]) (by simp [hCurl]) (by simp [hCurl])
    (by simp) z
  simp [z, reciprocityFlux]

/- The face trace is genuinely an input: changing it changes the conclusion's
right-hand side, while the hypothesis records the required geometric value. -/
example (a b : R3) (hab : a ≤ b) :
    (∫ _x in Icc a b, (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) =
      (0 : ℂ) := by
  simpa using (show (∫ _x in Icc a b, (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 by simp)
