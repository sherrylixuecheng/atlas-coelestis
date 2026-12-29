import Coelestis.GeneralRelativity.NullCutRaychaudhuriArea

/-!
# Tests for GR-27 null-generator area comparison

A known answer for the auxiliary null partner in 2+1 Minkowski space, and a
witness that every hypothesis of `null_cut_area_le_of_null_generators_screen_metric`
holds together: flat Minkowski space with the constant null field `k = (1, 1, 0)`
and a static one-dimensional screen.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer: for `k = (1, 1, 0)` in `η = diag(-1, 1, 1)`, `N = (1/2, -1/2, 0)` is null with
`η(k, N) = -1`; this is the partner that `exists_aux_null_of_lorentzian` constructs. -/
example : (![1/2, -1/2, 0] : Fin 3 → ℝ) ⬝ᵥ (eta 3 *ᵥ ![1/2, -1/2, 0]) = 0 ∧
    (![1, 1, 0] : Fin 3 → ℝ) ⬝ᵥ (eta 3 *ᵥ ![1/2, -1/2, 0]) = -1 := by
  constructor <;>
  · simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    norm_num

/-- The constant field `(1, 1, 0)` has vanishing covariant derivative in flat space. -/
theorem covD_const_eta (a b : Fin 3) (y : Fin 3 → ℝ) :
    covD (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) a b y = 0 := by
  simp [covD, christoffel_const, pd_const]

/-- Witness: flat 2+1 Minkowski space, generators `s ↦ s • (1, 1, 0)` and a static unit screen. -/
example : (∫ _x : Unit, Real.sqrt ((1 : Matrix (Fin 1) (Fin 1) ℝ)).det ∂(Measure.dirac ())) ≤
    ∫ _x : Unit, Real.sqrt ((1 : Matrix (Fin 1) (Fin 1) ℝ)).det ∂(Measure.dirac ()) := by
  have hgL : IsLorentzianCoordMetric (fun _ => eta 3) univ :=
    ⟨isCoordMetric_const (eta_transpose 3) (eta_isUnit_det 3),
      fun _ _ => ⟨1, by simp, by simp⟩⟩
  have hExpansion (y : Fin 3 → ℝ) :
      expansion (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 := by
    simp [expansion, covD_const_eta]
  refine null_cut_area_le_of_null_generators_screen_metric (n := 3) (g := fun _ => eta 3)
    (U := univ) (v := fun _ => (![1, 1, 0] : Fin 3 → ℝ)) hgL
    (fun _ => contDiffOn_const) (fun y _ d => by simp [covD_const_eta])
    (fun _ _ => by simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (by norm_num) (Measure.dirac ())
    (fun _ s => s • (![1, 1, 0] : Fin 3 → ℝ))
    (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ => 0) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => mem_univ _)
    (fun _ s _ => by simpa using (hasDerivAt_id s).smul_const (![1, 1, 0] : Fin 3 → ℝ))
    (fun _ _ _ => by simp)
    (fun _ _ _ => by
      have hM (y : Fin 3 → ℝ) :
          covDMat (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 := by
        ext a b
        simp [covDMat, covD_const_eta]
      simp [Lightlike.rotation, hM])
    (fun _ _ _ => by
      simp [ricci_eq_zero_of_riemann_eq_zero (fun ρ σ μ ν => riemann_const _ ρ σ μ ν _)])
    (fun _ _ _ => continuousOn_const)
    (fun _ s _ _ _ => hasDerivAt_const s _)
    (fun _ _ _ => by simp)
    (fun _ s _ => by rw [hExpansion]; simp [screenExpansion])
    (integrable_const _) (integrable_const _)

end CoelestisTest.GeneralRelativity
