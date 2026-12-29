import Coelestis.GeneralRelativity.LovelockNormalSliceReconstruction
import CoelestisTest.GeneralRelativity.LovelockNaturalJetGeometry

/-!
# Tests for `LovelockNormalSliceReconstruction`

* Known answers in two coordinates for the probe jet `Q` with only
  `g_{00,11} = 1`: its curvature component is `R_{0101} = −½`, its scalar
  `∑_{ab} R_{abab} = −1`, and its normal-coordinate jet has `g_{00,11} = ⅓`; the
  decomposition GR-15.17 is checked at that component (`1 = ⅓ + 2 · ⅓`).
* Non-vacuity of the reconstruction GR-15.18 with a non-constant tensor: the
  linear tensor `A_ij(J) = δ_ij ∑_{ab} R_{abab}(J)` is invariant under the jets of
  cubic coordinate changes, and GR-15.18 is applied to it.
* Witness for the geometric results: round 4's tensor `A_ij = g_ij + g_ji`
  satisfies all hypotheses; `lovelock_normalSlice_taylor`, GR-15.16, GR-15.19 and GR-15.20 (four
  dimensions) are applied to it. It is constant on the normal slice (`A = 2δ`),
  so it exercises the `Λ g` part only.
-/

set_option autoImplicit false

open scoped ContDiff Nat

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-- Probe second jet in two coordinates: only `g_{00,11} = 1`. -/
noncomputable def probeQ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun a b e f => if a = 0 ∧ b = 0 ∧ e = 1 ∧ f = 1 then 1 else 0

theorem probeQ_ab (a b e f : Fin 2) : probeQ a b e f = probeQ b a e f := by
  unfold probeQ
  fin_cases a <;> fin_cases b <;> simp

theorem probeQ_ef (a b e f : Fin 2) : probeQ a b e f = probeQ a b f e := by
  unfold probeQ
  fin_cases e <;> fin_cases f <;> simp

example : lovelockRiemannJet probeQ 0 1 0 1 = -1 / 2 := by
  norm_num [lovelockRiemannJet, probeQ]

example : ∑ a, ∑ b, lovelockRiemannJet probeQ a b a b = -1 := by
  norm_num [Fin.sum_univ_two, lovelockRiemannJet, probeQ]

example : lovelockNormalJetOfRiemann (lovelockRiemannJet probeQ) 0 0 1 1 = 1 / 3 := by
  norm_num [lovelockNormalJetOfRiemann, lovelockRiemannJet, probeQ]

example : lovelockNormalGauge probeQ 0 0 1 1 = 1 / 3 := by
  norm_num [lovelockNormalGauge, probeQ]

example : probeQ 0 0 1 1 = lovelockNormalJetOfRiemann (lovelockRiemannJet probeQ) 0 0 1 1 +
    (lovelockNormalGauge probeQ 0 0 1 1 + lovelockNormalGauge probeQ 0 0 1 1) :=
  lovelock_normalGauge_decomp probeQ probeQ_ab probeQ_ef 0 0 1 1

/-- A non-constant tensor of the curvature: `δ_ij ∑_{ab} R_{abab}`. -/
noncomputable def scalarCurvTensor {n : ℕ} (i j : Fin n) (J : LovelockJet (Fin n)) : ℝ :=
  (if i = j then 1 else 0) * ∑ a, ∑ b, lovelockRiemannJet J.2.2 a b a b

theorem scalarCurvTensor_nat {n : ℕ} (q c : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin n) :
    scalarCurvTensor i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) =
      scalarCurvTensor i j (lovelockPolyJet q 0 0) := by
  have h0 := lovelockRiemannJet_coordChange c h23 h34
  simp only [scalarCurvTensor, Prod.snd_add]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have hab := congrFun (congrFun (congrFun (congrFun h0 a) b) a) b
  simp only [lovelockRiemannJet, Pi.add_apply, Pi.zero_apply] at hab ⊢
  linarith

/-- GR-15.18 for the curvature tensor, with the known value `−1` at the probe jet. -/
example : scalarCurvTensor (0 : Fin 2) 0 (lovelockPolyJet probeQ 0 0) =
    scalarCurvTensor (0 : Fin 2) 0
      (lovelockPolyJet (lovelockNormalJetOfRiemann (lovelockRiemannJet probeQ)) 0 0) :=
  lovelock_normalSlice_eq_riemann scalarCurvTensor scalarCurvTensor_nat probeQ probeQ_ab probeQ_ef 0 0

example : scalarCurvTensor (0 : Fin 2) 0 (lovelockPolyJet probeQ 0 0) = -1 := by
  norm_num [scalarCurvTensor, lovelockPolyJet, lovelockPolySecond, Fin.sum_univ_two,
    lovelockRiemannJet, probeQ]

/-- `lovelock_normalSlice_taylor` with the round-4 cutoff for `g_ij + g_ji` in four coordinates. -/
example (q T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b e f, T a b e f = T b a e f) (hef : ∀ a b e f, T a b e f = T a b f e) (i j : Fin 4) :
    metricSym i j (lovelockPolyJet (q + T) 0 0) =
      ∑ k ∈ Finset.range (1 + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (⇑(metricSym i j)) (lovelockPolyJet q 0 0)
          (fun _ => ((0, 0, T) : LovelockJet (Fin 4))) :=
  lovelock_normalSlice_taylor (fun i j => ⇑(metricSym i j)) (fun i j => (metricSym i j).contDiff)
    1
    (fun q x => lovelockJetDerivPair_dimension_cutoff_geometric (m := 1) (by norm_num)
      (fun i j => ⇑(metricSym i j)) (fun i j => (metricSym i j).contDiff) metricSym_symm
      (fun q c h23 h34 i j => metricSym_natural q c h23 h34 i j)
      (fun q t _ i => metricSym_covDiv q t i) q x)
    q T hab hef i j

/-- GR-15.16 and GR-15.19 for `g_ij + g_ji` in four coordinates (degree ≤ 1). -/
example (q T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b e f, T a b e f = T b a e f) (hef : ∀ a b e f, T a b e f = T a b f e) (i j : Fin 4) :
    metricSym i j (lovelockPolyJet (q + T) 0 0) =
      ∑ k ∈ Finset.range (1 + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (⇑(metricSym i j)) (lovelockPolyJet q 0 0)
          (fun _ => ((0, 0, T) : LovelockJet (Fin 4))) :=
  lovelock_normalSlice_polynomial_geometric (m := 1) (by norm_num) (fun i j => ⇑(metricSym i j))
    (fun i j => (metricSym i j).contDiff) metricSym_symm
    (fun q c h23 h34 i j => metricSym_natural q c h23 h34 i j)
    (fun q t _ i => metricSym_covDiv q t i) q T hab hef i j

example (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : Fin 4) :
    metricSym i j (lovelockPolyJet Q 0 0) =
      ∑ k ∈ Finset.range (1 + 1), (k ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ k (⇑(metricSym i j)) (lovelockPolyJet 0 0 0)
          (fun _ => ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) :
            LovelockJet (Fin 4))) :=
  lovelock_normalSlice_riemann_polynomial (m := 1) (by norm_num) (fun i j => ⇑(metricSym i j))
    (fun i j => (metricSym i j).contDiff) metricSym_symm
    (fun q c h23 h34 i j => metricSym_natural q c h23 h34 i j)
    (fun q t _ i => metricSym_covDiv q t i) Q hab hef i j

/-- GR-15.20 for `g_ij + g_ji`: affine in the curvature in four dimensions. -/
example (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b e f, Q a b e f = Q b a e f) (hef : ∀ a b e f, Q a b e f = Q a b f e) (i j : Fin 4) :
    metricSym i j (lovelockPolyJet Q 0 0) =
      metricSym i j (lovelockPolyJet 0 0 0) +
        fderiv ℝ (⇑(metricSym i j)) (lovelockPolyJet 0 0 0)
          ((0, 0, lovelockNormalJetOfRiemann (lovelockRiemannJet Q)) : LovelockJet (Fin 4)) :=
  lovelock_four_dim_affine_in_riemann (fun i j => ⇑(metricSym i j))
    (fun i j => (metricSym i j).contDiff) metricSym_symm
    (fun q c h23 h34 i j => metricSym_natural q c h23 h34 i j)
    (fun q t _ i => metricSym_covDiv q t i) Q hab hef i j

end Coelestis.GeneralRelativity.Test
