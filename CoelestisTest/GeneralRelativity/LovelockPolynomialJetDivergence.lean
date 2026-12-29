import Coelestis.GeneralRelativity.LovelockPolynomialJetDivergence

/-!
# Tests for `LovelockPolynomialJetDivergence`

* Known answer of the cubic metric: one coordinate, `q = t = 1`, `x = 1`:
  `g_00 = 1 + 1/2 + 1/6 = 5/3`.
* Non-vacuity witness: a jet-independent tensor satisfies `hDA` and `hDiv`.
* The hypothesis `hDiv` is not automatic: the tensor `A_00 = g_{00,00}` in one
  coordinate has symmetrised coefficient `K^{00}_{00,00} = 1`, so the conclusion
  `3 K = 0` fails for it, and indeed its divergence along `t = 1, q = 0` is `1`.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

example : lovelockPolyMetric (ι := Fin 1) (fun _ _ _ _ => 1) (fun _ _ _ _ _ => 1)
    (fun _ => 1) 0 0 = 5 / 3 := by
  simp [lovelockPolyMetric]
  norm_num

/-- Witness: a constant tensor satisfies the hypotheses of the main theorems. -/
example (q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (i a b j c d : Fin 2) :
    lovelockJetSymCoeff (0 : LovelockJet (Fin 2) →L[ℝ] ℝ) a b c d +
      lovelockJetSymCoeff (0 : LovelockJet (Fin 2) →L[ℝ] ℝ) a b j c +
      lovelockJetSymCoeff (0 : LovelockJet (Fin 2) →L[ℝ] ℝ) a b d j = 0 := by
  have hDA : ∀ i j : Fin 2, HasFDerivAt (fun _ : LovelockJet (Fin 2) => (1 : ℝ))
      (0 : LovelockJet (Fin 2) →L[ℝ] ℝ) (lovelockPolyJet q 0 0) :=
    fun _ _ => hasFDerivAt_const _ _
  have hDiv : ∀ t : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockPolyDivergence (fun _ _ _ => (1 : ℝ)) q t i = 0 := by
    intro t _ i
    simp [lovelockPolyDivergence]
  exact lovelock_cyclic_of_polyDivergence (fun _ _ _ => (1 : ℝ)) (fun _ _ => 0) q hDA hDiv
    i a b j c d

/-- The linear form `J ↦ J.2.2 0 0 0 0`, i.e. the jet component `g_{00,00}`. -/
noncomputable def probe : LovelockJet (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 1 → ℝ) 0).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 1 → Fin 1 → ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 1 => Fin 1 → Fin 1 → Fin 1 → ℝ) 0).comp
          ((ContinuousLinearMap.snd ℝ (Fin 1 → Fin 1 → Fin 1 → ℝ)
              (Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin 1 → Fin 1 → ℝ)
              ((Fin 1 → Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ)))))))

example : lovelockJetSymCoeff probe 0 0 0 0 = 1 := by
  simp [lovelockJetSymCoeff, lovelockJetCoeff, probe]
  norm_num

/-- Its divergence along the cubic metric with `q = 0`, `t = 1` is `1 ≠ 0`. -/
example : lovelockPolyDivergence (fun _ _ => probe) 0 (fun _ _ _ _ _ => 1) 0 = 1 := by
  rw [lovelockPolyDivergence_eq (fun _ _ => probe) (fun _ _ => probe) 0
    (fun _ _ => probe.hasFDerivAt)]
  simp [lovelockPolyJetVelocity, lovelockPolyThird, probe]
  norm_num

end Coelestis.GeneralRelativity.Test
