import LandauDamping.Limit.Forcing.QuadConst
import LandauDamping.Limit.Existence.Duhamel

/-!
# P22 moment-cancellation Layer D, part 2 — `eq:P09-E`'s forcing slot, discharged at `forcingGQ`

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §6, item D8.)

`Limit.energy_inequality_of_solution` proves `(E)` — `GlobalData09.energy` — at that structure's
own **binder** `G`, under the single slot

    hG : ∀ τ ≥ 0, Re Σ_α ⟪𝖡 v^α f , 𝖡 R_ε(τ, a(τ))_α⟫ ≤ G τ .

This module discharges that slot at `G := Limit.forcingGQ …`. **`energy_inequality_of_solution` is
not edited**: it was landed in the strictly-general `∀ G, hG → (E)(G)` shape precisely so that a
later packet could supply `hG`, and this is that supply.

## The whole content

`Limit.regProfileRhs` is `−regBg_α − regQuadMoment_α` by definition, and `Limit.gevreyMul` is
multiplication by a scalar, so the pairing splits into `−Λ_α − 𝒩'_α` at one `Limit.PairingSplit`
per summand. Summing over the truncated range and using `−x − y ≤ |x| + |y|` gives exactly
`Limit.forcingGQ`, which is `|Λ| + |𝒩'|` by definition.

The two `PairingSplit` licences are the same class as everywhere else in this layer: without them
`Limit.coeffPairing` takes Mathlib's junk value `0` on the non-summable branch and the split would
be *false*, not vacuous.

## Interval and regime

Every `d`, `P`, `ε`, `W`, equilibrium family `f0`, moment family `A` and real `t`. **No
`RegProfileSolution` is required** — the blueprint prints one, but the statement uses only `S.a`
and `S.f0`, so it is stated at an arbitrary pair and is strictly more general (a solution
instantiates it by `S.a`, `S.f0`).

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-E`'s forcing slot; the
right-hand side is `eq:P09-pairings` at `eq:reg-profile`'s own nonlinearity.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The two-term signed split of a pairing slot -/

/-- **The pairing distributes over `−u − v` in its second slot**, at one `Limit.PairingSplit` per
summand. The shape `Limit.regProfileRhs` presents. -/
theorem coeffPairing_neg_sub_right (x u v : MixedCoeffField d d)
    (hu : PairingSplit x u) (hv : PairingSplit x v) :
    coeffPairing x (fun k η => -(u k η) - v k η)
      = -coeffPairing x u - coeffPairing x v := by
  have hpt : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * (-(u k η) - v k η))
        = -(∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * u k η)
          - ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * v k η := by
    intro k
    have hcongr : (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (x k η) * (-(u k η) - v k η))
        = ∫ η : EuclideanSpace ℝ (Fin d),
            (-((starRingEnd ℂ) (x k η) * u k η)) + -((starRingEnd ℂ) (x k η) * v k η) :=
      integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
    have hadd : (∫ η : EuclideanSpace ℝ (Fin d),
          (-((starRingEnd ℂ) (x k η) * u k η)) + -((starRingEnd ℂ) (x k η) * v k η))
        = (∫ η : EuclideanSpace ℝ (Fin d), -((starRingEnd ℂ) (x k η) * u k η))
          + ∫ η : EuclideanSpace ℝ (Fin d), -((starRingEnd ℂ) (x k η) * v k η) :=
      integral_add (hu.hint k).neg (hv.hint k).neg
    have hnu : (∫ η : EuclideanSpace ℝ (Fin d), -((starRingEnd ℂ) (x k η) * u k η))
        = -∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * u k η :=
      integral_neg _
    have hnv : (∫ η : EuclideanSpace ℝ (Fin d), -((starRingEnd ℂ) (x k η) * v k η))
        = -∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * v k η :=
      integral_neg _
    rw [hcongr, hadd, hnu, hnv]
    ring
  rw [coeffPairing_apply]
  simp only [hpt]
  simp only [coeffPairing_apply]
  rw [Summable.tsum_sub hu.hsum.neg hv.hsum, tsum_neg]

/-- `gevreyMul` is multiplication by a scalar, hence `ℂ`-linear on the `−u − v` shape. -/
theorem gevreyMul_neg_sub (P : LDParameters d) (t r : ℝ) (u v : MixedCoeffField d d) :
    gevreyMul P t r (fun k η => -(u k η) - v k η)
      = fun k η => -(gevreyMul P t r u k η) - gevreyMul P t r v k η := by
  funext k η
  simp only [gevreyMul, weightMulCoeff_apply]
  ring

/-! ## Item D8 — `Limit.energy_inequality_of_solution`'s `hG`, discharged -/

/-- **`eq:P09-E`'s forcing slot at `G := Limit.forcingGQ`.**

    Re Σ_{|α| ≤ ⌊m⌋₊} ⟪𝖡 A_α , 𝖡 (R_ε(t, A_t)_α)⟫ ≤ G^Q(t) .

`Limit.regProfileRhs` is `−regBg_α − regQuadMoment_α` definitionally; `gevreyMul` is scalar
multiplication, so the pairing splits into `−Λ_α − 𝒩'_α`; summing over the truncated range and
using `−x − y ≤ |x| + |y|` produces `Limit.forcingGQ` on the nose.

This is the hypothesis slot `Limit.energy_inequality_of_solution` was landed with —
**that theorem is not edited.**

Regime: every `d`, `P`, `ε`, `W`, `f0`, `A`, real `t`.

Faithfulness: exact — `eq:P09-E`'s slot, discharged at `eq:P09-pairings`' forcing read at
`eq:reg-profile`'s own nonlinearity. The two `PairingSplit` clauses are the standing analytic
licences of this layer. -/
theorem re_pairing_regProfileRhs_le_forcingGQ (P : LDParameters d) (ε : ℝ)
    (W : LatticeVec d → ℂ) (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    (hbgS : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (regBg ε W t (A t 0) (gradVCoeff f0 α))))
    (hnlS : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (A t) α))) :
    (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (gevreyMul P t (P.sigma + 1) (regProfileRhs ε W f0 t (A t) α))).re
      ≤ forcingGQ P ε W (fun τ α => regBg ε W τ (A τ 0) (gradVCoeff f0 α)) A t := by
  classical
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (gevreyMul P t (P.sigma + 1) (regProfileRhs ε W f0 t (A t) α))
        = -coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
              (gevreyMul P t (P.sigma + 1) (regBg ε W t (A t 0) (gradVCoeff f0 α)))
          - coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
              (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (A t) α)) := by
    intro α hα
    have hrhs : regProfileRhs ε W f0 t (A t) α
        = fun k η => -(regBg ε W t (A t 0) (gradVCoeff f0 α) k η)
            - regQuadMoment ε W t (A t) α k η := rfl
    rw [hrhs, gevreyMul_neg_sub]
    exact coeffPairing_neg_sub_right _ _ _ (hbgS α hα) (hnlS α hα)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Complex.sub_re, Complex.neg_re]
  rw [forcingGQ]
  have h1 := neg_abs_le (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (regBg ε W t (A t 0) (gradVCoeff f0 α)))).re
  have h2 := neg_abs_le (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (A t) α))).re
  linarith

end

end Limit

end LandauDamping
