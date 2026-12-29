import Coelestis.GeneralRelativity.LovelockNaturalJetGeometry
import CoelestisTest.GeneralRelativity.LovelockNaturalJetPairSymmetry

/-!
# Tests for `LovelockNaturalJetGeometry`

* Known answers: the cubic coordinate change with `c ≡ 1` in one coordinate maps
  `y = 1` to `7/6`; the Fréchet second jet of the quadratic metric with `q ≡ 1`
  is `1`; the pulled-back second jet for `q = 0`, `c ≡ 1` is `2`, which is the
  shift `c_{0000} + c_{0000}` used by round 4's `hNat`.
* Non-vacuity witness: round 4's tensor `A_ij = g_ij + g_ji` satisfies the
  geometric hypotheses (naturality under cubic coordinate changes, vanishing
  covariant divergence along cubic metrics) and smoothness; GR-15.14 and GR-15.15
  are applied to it.
* Symmetry of iterated derivatives is checked on the smooth (non-polynomial)
  map `exp` for a transposition of three arguments.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

example : lovelockCubicChange (fun _ _ _ _ : Fin 1 => (1 : ℝ)) (fun _ => 1) 0 = 7 / 6 := by
  norm_num [lovelockCubicChange]

example : (lovelockMetricJet (lovelockPolyMetric (fun _ _ _ _ : Fin 1 => (1 : ℝ)) 0)).2.2 0 0 0 0 =
    1 := by
  rw [lovelockMetricJet_polyMetric]
  norm_num [lovelockPolyJet, lovelockPolySecond]

example : (lovelockMetricJet (lovelockPullback (lovelockPolyMetric (0 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ) 0)
    (lovelockCubicChange (fun _ _ _ _ => 1)))).2.2 0 0 0 0 = 2 := by
  rw [lovelockMetricJet_cubicPullback _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  norm_num [lovelockPolyJet, lovelockPolySecond, lovelockCoordChangeJet]

theorem metricSym_natural {n : ℕ} (q c : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin n) :
    metricSym i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        metricSym k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
  rw [lovelockMetricJet_cubicPullback q c h23 h34, lovelockMetricJet_polyMetric, metricSym_nat]
  simp [(lovelockJet2_cubicChange_zero c _).2.2.1, Finset.sum_ite_eq']

theorem metricSym_covDiv {n : ℕ} (q : Fin n → Fin n → Fin n → Fin n → ℝ)
    (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (i : Fin n) :
    lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => metricSym a b (lovelockPolyJet q t y)) 0 i = 0 := by
  rw [← lovelockPolyDivergence_eq_covDiv (fun i j => ⇑(metricSym i j)) q t i]
  exact metricSym_div q t i

/-- Witness: the smooth every-order cutoff (GR-15.14) applies to `g_ij + g_ji`. -/
example (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin ((1 + 1) * 2 + 1) → Fin 4 × Fin 4) :
    lovelockJetDerivPair (fun i j => ⇑(metricSym i j)) (1 + 1) (lovelockPolyJet q 0 0) x = 0 :=
  lovelockJetDerivPair_dimension_cutoff_smooth (m := 1) (by norm_num) (fun i j => ⇑(metricSym i j))
    (fun i j => (metricSym i j).contDiff) metricSym_symm
    (fun q c _ _ i j => metricSym_nat q c i j) (fun q t _ i => metricSym_div q t i) q x

/-- Witness: the geometric cutoff (GR-15.15) applies to `g_ij + g_ji`. -/
example (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin ((1 + 1) * 2 + 1) → Fin 4 × Fin 4) :
    lovelockJetDerivPair (fun i j => ⇑(metricSym i j)) (1 + 1) (lovelockPolyJet q 0 0) x = 0 :=
  lovelockJetDerivPair_dimension_cutoff_geometric (m := 1) (by norm_num)
    (fun i j => ⇑(metricSym i j)) (fun i j => (metricSym i j).contDiff) metricSym_symm
    (fun q c h23 h34 i j => metricSym_natural q c h23 h34 i j)
    (fun q t _ i => metricSym_covDiv q t i) q x

/-- Schwarz at order three for the smooth map `exp`, a transposition of the arguments. -/
example (x : ℝ) (v : Fin 3 → ℝ) :
    iteratedFDeriv ℝ 3 Real.exp x (v ∘ Equiv.swap 0 2) = iteratedFDeriv ℝ 3 Real.exp x v :=
  lovelock_iteratedFDeriv_comp_perm Real.contDiff_exp 3 x v _

end Coelestis.GeneralRelativity.Test
