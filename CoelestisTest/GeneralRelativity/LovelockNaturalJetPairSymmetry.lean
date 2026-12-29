import Coelestis.GeneralRelativity.LovelockNaturalJetPairSymmetry

/-!
# Tests for `LovelockNaturalJetPairSymmetry`

* Known answers of the definitions: the symmetrised unit jet has component
  `1/2` at a transposed index (`(e₀₁ + e₁₀)/2`), the coordinate-change direction
  of `c ≡ 1` in one coordinate is `2`, and the first-derivative pair array of the
  probe `g_{00,00}` is `1`.
* Non-vacuity witness: the jet-dependent symmetric tensor `A_ij = g_ij + g_ji`
  satisfies every hypothesis (symmetry, differentiability and analyticity,
  naturality, divergence-free along cubic metrics) at once; the main theorems are
  applied to it.
* The naturality hypothesis is not automatic: the probe `A_00 = g_{00,00}` is
  changed by the coordinate change with `c ≡ 1`, and the normal cyclic sum of its
  first-derivative array is `3 ≠ 0`.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

example : (lovelockJetSymBasis (0 : Fin 2) 1 0 0).2.2 1 0 0 0 = 1 / 2 := by
  norm_num [lovelockJetSymBasis]

example : (lovelockCoordChangeJet (fun _ _ _ _ : Fin 1 => (1 : ℝ))).2.2 0 0 0 0 = 2 := by
  norm_num [lovelockCoordChangeJet]

/-- The jet component `g_ij` as a continuous linear form. -/
noncomputable def metricEntry {n : ℕ} (i j : Fin n) : LovelockJet (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → Fin n → ℝ)
        ((Fin n → Fin n → Fin n → ℝ) × (Fin n → Fin n → Fin n → Fin n → ℝ))))

/-- The witness tensor `A_ij = g_ij + g_ji`. -/
noncomputable def metricSym {n : ℕ} (i j : Fin n) : LovelockJet (Fin n) →L[ℝ] ℝ :=
  metricEntry i j + metricEntry j i

theorem metricSym_symm {n : ℕ} (i j : Fin n) :
    (⇑(metricSym i j) : LovelockJet (Fin n) → ℝ) = ⇑(metricSym j i) := by
  funext J
  simp [metricSym, add_comm]

theorem metricSym_nat {n : ℕ} (q c : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) :
    metricSym i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) =
      metricSym i j (lovelockPolyJet q 0 0) := by
  simp [metricSym, metricEntry, lovelockCoordChangeJet]

theorem metricSym_div {n : ℕ} (q : Fin n → Fin n → Fin n → Fin n → ℝ)
    (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (i : Fin n) :
    lovelockPolyDivergence (fun i j => ⇑(metricSym i j)) q t i = 0 := by
  rw [lovelockPolyDivergence_eq (fun i j => ⇑(metricSym i j)) (fun i j => metricSym i j) q
    (fun i j => (metricSym i j).hasFDerivAt)]
  simp [lovelockPolyJetVelocity, lovelockPolyFirst, metricSym, metricEntry]

/-- Witness: the first-derivative theorems apply to `g_ij + g_ji` in two coordinates. -/
example (q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (i j a b c d : Fin 2) :
    lovelockJetSymCoeff (metricSym i j) a b c d = 0 :=
  lovelockJetPair_dimension_cutoff (by norm_num) (fun i j => ⇑(metricSym i j))
    (fun i j => metricSym i j) q metricSym_symm (fun i j => (metricSym i j).hasFDerivAt)
    (fun c _ _ i j => metricSym_nat q c i j) (fun t _ i => metricSym_div q t i) i j a b c d

example (q : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (x : Fin (1 * 2 + 1) → Fin 3 × Fin 3)
    (σ : Equiv.Perm (Fin (1 * 2 + 1))) :
    lovelockJetPair (fun i j => metricSym i j) (x ∘ σ) =
      lovelockJetPair (fun i j => metricSym i j) x :=
  lovelockJetPair_perm (fun i j => ⇑(metricSym i j)) (fun i j => metricSym i j) q metricSym_symm
    (fun i j => (metricSym i j).hasFDerivAt) (fun c _ _ i j => metricSym_nat q c i j)
    (fun t _ i => metricSym_div q t i) x σ

/-- Witness: the every-order cutoff applies to `g_ij + g_ji` (second derivatives, four coordinates). -/
example (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin ((1 + 1) * 2 + 1) → Fin 4 × Fin 4) :
    lovelockJetDerivPair (fun i j => ⇑(metricSym i j)) (1 + 1) (lovelockPolyJet q 0 0) x = 0 :=
  lovelockJetDerivPair_dimension_cutoff (m := 1) (by norm_num) (fun i j => ⇑(metricSym i j))
    (fun i j => (metricSym i j).contDiff) metricSym_symm
    (fun q c _ _ i j => metricSym_nat q c i j) (fun q t _ i => metricSym_div q t i) q x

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

/-- Known answer: the first-derivative pair array of the probe is `1`. -/
example : lovelockJetPair (fun _ _ => probe) (fun _ => (0, 0)) = 1 := by
  simp [lovelockJetPair, lovelockJetSymCoeff, lovelockJetCoeff, probe]
  norm_num

/-- The probe is not natural: the coordinate change with `c ≡ 1` shifts it by `2`. -/
example : probe (0 + lovelockCoordChangeJet (fun _ _ _ _ => 1)) = probe 0 + 2 := by
  simp [probe, lovelockCoordChangeJet]
  norm_num

/-- and the normal cyclic sum of its array is `3`, so `hNat` is needed. -/
example : lovelockJetSymCoeff probe 0 0 0 0 + lovelockJetSymCoeff probe 0 0 0 0 +
    lovelockJetSymCoeff probe 0 0 0 0 = 3 := by
  simp [lovelockJetSymCoeff, lovelockJetCoeff, probe]
  norm_num

end Coelestis.GeneralRelativity.Test
