import LandauDamping.Limit.CauchyRepair.UniqData

/-!
# The four groups of `prop:P15a-cauchy-repaired`'s `Lin` bound

Blueprint item 43. The Grönwall pairs `⟨∇⟩^{q_0}h_α` against every term of the profile difference
equation and needs the result to be `O(‖h‖²_{X_low})`. Three of the four terms are handled by
Cauchy–Schwarz against the product estimate; the fourth — the **top-order transport term** — cannot
be, and is where `eq:P15a-exact-cancel` does the work.

## The two shapes, and why there are only two

* **A sheared product, three times.** `sum_shear_pairing_le` is stated once, for an arbitrary
  sheared data family, and instantiated three times: at `(∇_v f̂⁰)_α` with the *difference* field
  (group (i)), at `(𝒟ₜâ)_α` with the difference field (group (ii)), and at the lower-moment
  remainder `α_j h_{α−e_j}` with `â'`'s field (group (iv)). In each case one factor is
  `O(‖h‖_{X_low})` and the other is `O(M)`, which is what makes the bound quadratic.
* **The commutator, once.** `sum_comm_pairing_le` bounds the pairing that
  `eq:P15a-exact-cancel` leaves behind. Here **both** factors are `‖h_α‖_{H^{q_0}}` and the field
  factor is `O(M)`: the derivative that the top-order term would have cost is not merely bounded but
  absent, which is `find:I`'s repair.

## The single power `(1+t)^{q_0+2}`

Each group produces its own `t`-factor — `(√2⟨t⟩)^{q_0}` from the Peetre split, one extra `(1+t)`
from the streaming symbol in group (ii), and `(1+t)(√2⟨t⟩)^{q_0+1}` from the commutator — and
`sqrt_two_jbr_rpow_le` dominates all of them by `(1+t)^{q_0+2}`, which is the power blueprint
item 43 displays (planner finding **M1**: the source's constant is allowed to depend on `T`).

## The constants

`uniqFieldConst` collects the two field mode-sum constants of `eq:P15a-aniso-sup` and
`eq:P15a-aniso-Hq0` together with the mixed-norm comparison constant; `uniqMomentCount`
(`CauchyRepair/UniqData.lean`) is the crude multi-index count; `uniqConst` is their combination with
`commConst`. Each has its own nonnegativity lemma and none depends on `t`, on the datum, or on a
regularization parameter.

## Interval and regime

`t ∈ [0, T]`; every `d ≥ 1`; `q_0` admissible; the integer-order restriction `(N : ℝ) = q_0 + 1`
and the side condition `d/2 < q_0 + γ_W − N` come from `UnregClass` and are the applied commutator
estimate's, recorded there.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `prop:P15a-cauchy-repaired`'s `Lin` bound at the
unregularized equation, and `thm:P15a-uniqueness`
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D item 43).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The constants -/

/-- **The field constant of the `Lin` bound.**

    C_field = C_{ℓ¹}(d,⌊m⌋,0,q_0,C_W,γ_W) + (√2)^{q_0}·C_{ℓ²}(d,⌊m⌋,q_0,C_W,γ_W)·S_{q_0} ,

i.e. the `ℓ¹_k` mode-sum constant of `eq:P15a-aniso-sup` plus the `ℓ²_k(⟨k⟩^{q_0})` constant of
`eq:P15a-aniso-Hq0` weighted by the `ℓ¹_kL²_η ← H^{q_0}` comparison constant
`latticeBracketConst d q_0`. Depends on `(d, ⌊m⌋, q_0, C_W, γ_W)` and on nothing else — not on `t`,
not on `T`, not on the datum. -/
def uniqFieldConst (d : ℕ) (P : LDParameters d) (q0 C_W gamma : ℝ) : ℝ :=
  fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
    + Real.sqrt 2 ^ q0 * fieldL2Const d (Nat.floor P.m) q0 C_W gamma
        * latticeBracketConst d q0

theorem uniqFieldConst_nonneg (d : ℕ) (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma : ℝ} (hq0 : q0Admissible P q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) :
    0 ≤ uniqFieldConst d P q0 C_W gamma := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdq0 : (d : ℝ) < q0 := hq0.lt_of_dim
  have hdhalf : (d : ℝ) / 2 < q0 := by linarith
  have hside : (d : ℝ) / 2 < q0 + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    linarith
  have h1 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
    fieldSumConst_nonneg hq hCW hside
  have h2 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma :=
    fieldL2Const_nonneg d (Nat.floor P.m) hq hCW
  have h3 : (0 : ℝ) ≤ latticeBracketConst d q0 := (latticeBracketConst_pos hdhalf).le
  have h4 : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.rpow_nonneg (Real.sqrt_nonneg 2) q0
  rw [uniqFieldConst]
  positivity

/-- **The constant of blueprint item 43's `Lin` bound.**

    C_uniq = 3·2^{q_0}·C_field·#{α}d(1+⌊m⌋)·M
              + C_comm(q_0)·(√2)^{q_0+1}·(d·C_{N,q_0}·M) ,

the first summand covering the three sheared-product groups and the second the commutator group.
Depends on `(d, ⌊m⌋, q_0, M, C_W, γ_W, N)` and on nothing else — **not** on `t`, not on `T`, not on
`ε`, not on the datum. The whole `t`-dependence of the bound is the displayed `(1+t)^{q_0+2}`.

**The commutator summand's field constant sits at the intermediate data order
`p_mid = q_0 + d + 1`** (`eq:P15-pmid`), not at `q_0`: that is what makes the applied commutator
estimate's finiteness side condition `d/2 < P_w + γ_W − N` a theorem (`hside_pmidOf`) rather than a
hypothesis, and it is what removes the `γ_W > d/2 + 1` restriction the `P_w := q_0` form imposed.
The first summand stays at `q_0` because `sum_shear_pairing_le` does. -/
def uniqConst (d : ℕ) (P : LDParameters d) (q0 M C_W gamma : ℝ) (N : ℕ) : ℝ :=
  3 * peetreConst q0 * uniqFieldConst d P q0 C_W gamma * uniqMomentCount d P * M
    + commConst q0 * Real.sqrt 2 ^ (q0 + 1)
        * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * M)

theorem uniqConst_nonneg (d : ℕ) (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 M C_W gamma : ℝ} {N : ℕ} (hq0 : q0Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hM : 0 ≤ M) :
    0 ≤ uniqConst d P q0 M C_W gamma N := by
  have h1 : (0 : ℝ) ≤ peetreConst q0 := peetreConst_nonneg q0
  have h2 : (0 : ℝ) ≤ uniqFieldConst d P q0 C_W gamma :=
    uniqFieldConst_nonneg d P hq hq0 hCW hgam
  have h3 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  have h4 : (0 : ℝ) ≤ commConst q0 := commConst_nonneg hq0.pos.le
  have h5 : (0 : ℝ) ≤ Real.sqrt 2 ^ (q0 + 1) := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have h6 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma :=
    fieldSumConst_nonneg hq hCW (hside_pmidOf hN hgam)
  have h7 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [uniqConst]
  positivity

/-! ## The three sheared-product groups, at once -/

/-- **Groups (i), (ii) and (iv) of blueprint item 43, in one statement.**

For a lattice field generated by a family `a` of `X_low` size at most `Ma`, and an arbitrary
sheared data family `u` whose total Sobolev size is at most `D`,

    ∑_{|α| ≤ ⌊m⌋} ‖h_α‖_{H^{q_0}}·‖Ê[a₀]·u_α‖_{H^{q_0}}
      ≤ 2^{q_0}·C_field·(1+t)^{q_0+1}·Ma·D·‖h‖_{X_low} .

Route: `bareField_modeSums` (blueprint items 20–21) bounds the two field mode sums by
`C·Ma`; `sobolevNormQ_shearDot_vector_le_of_field_bounds` (item 31 plus the mixed-norm comparison)
turns that into a bound with data factor `∑_j ‖u_α^j‖_{H^{q_0}}`; `sqrt_two_jbr_rpow_le` replaces
the Peetre `t`-factor by `(1+t)^{q_0+1}`; and `sum_mul_le_sum_mul_sum` — the finite Cauchy–Schwarz
on the moment index — turns `∑_α ‖h_α‖·D_α` into `‖h‖_{X_low}·D`.

**This is the whole content of three of item 43's four groups**; each instance supplies only `Ma`,
`D` and the licences.

⚠ **`hvel` was widened on 2026-09-06** to `IsVelocityMomentFamilyOn (multiIndexLeDeg d ⌊P.m⌋)`,
the range `bareField_modeSums` reads (`MATH-R9-limit-class-membership` item (b1)).

Faithfulness: exact for the unregularized equation (each instance's own divergences — the
anisotropic norms of item 23, the `(1+t)` of finding M1 — are recorded on the estimates it
composes). -/
theorem sum_shear_pairing_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {t : ℝ} (ht : 0 ≤ t)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight q0 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hafin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (h : (Fin d → ℕ) → MixedCoeffField d d)
    (u : (Fin d → ℕ) → Fin d → MixedCoeffField d d)
    (humeas : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u α j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hufin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u α j)) ≠ ⊤)
    (hsum : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ShearSummable t (bareFieldCoeff W (a 0) t) (u α))
    {Ma D : ℝ} (hMa0 : 0 ≤ Ma)
    (hbounda : xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) ≤ Ma)
    (hdata : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
      sobolevNormQ q0 (mixedCoeffUncurry (u α j)) ≤ D) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), sobolevNormQ q0 (mixedCoeffUncurry (h α))
        * sobolevNormQ q0
            (mixedCoeffUncurry (shearDot t (bareFieldCoeff W (a 0) t) (u α)))
      ≤ peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma * D
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) := by
  classical
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdq0 : (d : ℝ) < q0 := hq0.lt_of_dim
  have hdhalf : (d : ℝ) / 2 < q0 := by linarith
  have hq00 : (0 : ℝ) ≤ q0 := hq0.pos.le
  have hside : (d : ℝ) / 2 < q0 + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]; linarith
  have hfSC0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
    fieldSumConst_nonneg hq hCW hside
  have hfL20 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma :=
    fieldL2Const_nonneg d (Nat.floor P.m) hq hCW
  have hlbc0 : (0 : ℝ) ≤ latticeBracketConst d q0 := (latticeBracketConst_pos hdhalf).le
  have hpe0 : (0 : ℝ) ≤ peetreConst q0 := peetreConst_nonneg q0
  have hufc0 : (0 : ℝ) ≤ uniqFieldConst d P q0 C_W gamma :=
    uniqFieldConst_nonneg d P hq hq0 hCW hgam
  have hone : (1 : ℝ) ≤ (1 + t) ^ (q0 + 1) := one_le_one_add_rpow ht (by linarith)
  have hpow0 : (0 : ℝ) ≤ (1 + t) ^ (q0 + 1) := le_trans zero_le_one hone
  -- the two field mode sums, bounded by `C·Ma`
  have hmode := fun (j : Fin d) =>
    bareField_modeSums P hq hq0 hCW hgam W hW a hvel hreg hL2 hafin t j
  have hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖bareFieldCoeff W (a 0) t l j‖)
      ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * Ma := by
    intro j
    exact le_trans (hmode j).2.1 (mul_le_mul_of_nonneg_left hbounda hfSC0)
  have hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d,
          (latticeBracket l ^ q0 * ‖bareFieldCoeff W (a 0) t l j‖) ^ 2)
        ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma := by
    intro j
    exact le_trans (hmode j).2.2.2 (mul_le_mul_of_nonneg_left hbounda hfL20)
  have hB0 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma :=
    mul_nonneg hfL20 hMa0
  -- the Peetre `t`-factor, dominated
  have hZ : (Real.sqrt 2 * jbr t) ^ q0 ≤ Real.sqrt 2 ^ q0 * (1 + t) ^ (q0 + 1) :=
    sqrt_two_jbr_rpow_le ht hq00 (by linarith)
  -- per multi-index: the shear estimate, with the field constant collapsed
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (shearDot t (bareFieldCoeff W (a 0) t) (u α)))
        ≤ peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma
            * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j)) := by
    intro α hα
    refine le_trans (sobolevNormQ_shearDot_vector_le_of_field_bounds P hq0 ht
      (bareFieldCoeff W (a 0) t) (u α) (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
      (humeas α) (hufin α hα) (hsum α hα) hB0 hA hB) ?_
    have hDα0 : (0 : ℝ) ≤ ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j)) :=
      Finset.sum_nonneg fun j _ => sobolevNormQ_nonneg _ _
    refine mul_le_mul_of_nonneg_right ?_ hDα0
    -- `C_{ℓ¹}·Ma + Z·(C_{ℓ²}·Ma)·S ≤ C_field·(1+t)^{q_0+1}·Ma`
    have e1 : fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * Ma
        ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma := by
      have := mul_le_mul_of_nonneg_left hone hfSC0
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this hMa0
    have e2 : (Real.sqrt 2 * jbr t) ^ q0 * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma)
          * latticeBracketConst d q0
        ≤ Real.sqrt 2 ^ q0 * fieldL2Const d (Nat.floor P.m) q0 C_W gamma
            * latticeBracketConst d q0 * (1 + t) ^ (q0 + 1) * Ma := by
      have hZ0 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ q0 :=
        Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) q0
      have hs20 : (0 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.rpow_nonneg (Real.sqrt_nonneg 2) q0
      have hstep : (Real.sqrt 2 * jbr t) ^ q0
            * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma)
            * latticeBracketConst d q0
          ≤ Real.sqrt 2 ^ q0 * (1 + t) ^ (q0 + 1)
              * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma)
              * latticeBracketConst d q0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hZ (mul_nonneg hfL20 hMa0)) hlbc0
      refine le_trans hstep (le_of_eq ?_)
      ring
    have hbracket : fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * Ma
          + (Real.sqrt 2 * jbr t) ^ q0
            * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma)
            * latticeBracketConst d q0
        ≤ uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma := by
      rw [uniqFieldConst]
      nlinarith [e1, e2]
    calc peetreConst q0
          * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * Ma
            + (Real.sqrt 2 * jbr t) ^ q0
              * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Ma)
              * latticeBracketConst d q0)
        ≤ peetreConst q0 * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma) :=
          mul_le_mul_of_nonneg_left hbracket hpe0
      _ = peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma := by
          ring
  -- sum over the moment index, then the finite Cauchy--Schwarz
  have hstep1 : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * sobolevNormQ q0
              (mixedCoeffUncurry (shearDot t (bareFieldCoeff W (a 0) t) (u α)))
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (h α))
            * (peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma
                * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j))) :=
    Finset.sum_le_sum fun α hα =>
      mul_le_mul_of_nonneg_left (hterm α hα) (sobolevNormQ_nonneg _ _)
  have hK0 : (0 : ℝ) ≤ peetreConst q0 * uniqFieldConst d P q0 C_W gamma
      * (1 + t) ^ (q0 + 1) * Ma := by positivity
  have hstep2 : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * (peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma
              * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j)))
      = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma)
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              sobolevNormQ q0 (mixedCoeffUncurry (h α))
                * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hcs : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j))
      ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) * D := by
    have h1 := sum_mul_le_sum_mul_sum (multiIndexLeDeg d (Nat.floor P.m))
      (fun α => sobolevNormQ q0 (mixedCoeffUncurry (h α)))
      (fun α => ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j)))
      (fun α _ => sobolevNormQ_nonneg _ _)
      (fun α _ => Finset.sum_nonneg fun j _ => sobolevNormQ_nonneg _ _)
    refine le_trans h1 ?_
    rw [← xlowNorm_def]
    exact mul_le_mul_of_nonneg_left hdata (xlowNorm_nonneg P q0 _)
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * sobolevNormQ q0
              (mixedCoeffUncurry (shearDot t (bareFieldCoeff W (a 0) t) (u α)))
      ≤ _ := hstep1
    _ = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma)
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              sobolevNormQ q0 (mixedCoeffUncurry (h α))
                * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u α j)) := hstep2
    _ ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma)
          * (xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) * D) :=
        mul_le_mul_of_nonneg_left hcs hK0
    _ = peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Ma * D
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) := by ring

/-! ## The commutator group -/

/-- **Group (iii) of blueprint item 43** — what `eq:P15a-exact-cancel` leaves behind:

    ∑_{|α| ≤ ⌊m⌋} ‖h_α‖_{H^{q_0}}·‖Ĉ[h_α]‖_{L²}
      ≤ C_comm(q_0)(√2)^{q_0+1}(d·C_{N,q_0}·Ma)·(1+t)^{q_0+2}·‖h‖²_{X_low} .

Both factors are the difference's own norm, so the group is quadratic in `‖h‖_{X_low}` with a
constant `O(M)` — the top-order derivative the transport term would have cost is **absent**, not
merely bounded.

Route: `commCoeff_bound_at_background` (blueprint item 27, **at `P_w := p_mid = q_0 + d + 1`**,
`eq:P15-pmid`), then `sqrt_two_jbr_rpow_le` for the `t`-factor and `sum_mul_le_sum_mul_sum` at
`f = g` for the `α`-sum.

## Why the data order is `p_mid` and not `q_0`

`commCoeff_bound_at_background` carries the finiteness side condition `d/2 < P_w + γ_W − N` of
`bareFieldCoeff_mode_sum_le`. Read at `P_w := q_0` with `hN : (N : ℝ) = q_0 + 1` it is
`γ_W > d/2 + 1`, which **excludes the three-dimensional Coulomb exponent** `d = 3`, `γ_W = 1`. Read
at `P_w := p_mid` it is `d/2 < d + γ_W`, true in every dimension for every `γ_W ≥ 1` — so it is
supplied here by the theorem `hside_pmidOf` and no caller carries it. The price is that the
background family `a` is controlled in `X_mid` (`def:P15-Xmid`) rather than in `X_low` at order
`q_0`; the difference family `h` stays at `q_0` throughout, and `sum_shear_pairing_le` stays at
`q_0` because its own side condition is at `N = 0` and has no `γ_W` threshold. -/
theorem sum_comm_pairing_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {N : ℕ} (hN : (N : ℝ) = q0 + 1)
    {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {t : ℝ} (ht : 0 ≤ t)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hafin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (h : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeasfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (h α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfinh : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (h α)) ≠ ⊤)
    {Ma : ℝ} (hMa0 : 0 ≤ Ma)
    (hbounda : xmidNorm P q0 (fun α => mixedCoeffUncurry (a α)) ≤ Ma) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), sobolevNormQ q0 (mixedCoeffUncurry (h α))
        * sobolevNormQ 0
            (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) (h α)))
      ≤ commConst q0 * Real.sqrt 2 ^ (q0 + 1)
          * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
          * (1 + t) ^ (q0 + 2)
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) ^ 2 := by
  classical
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hq00 : (0 : ℝ) ≤ q0 := hq0.pos.le
  have hside : (d : ℝ) / 2 < pmidOf q0 d + gamma - (N : ℝ) := hside_pmidOf hN hgam
  have hbounda' : xlowNorm P (pmidOf q0 d) (fun α => mixedCoeffUncurry (a α)) ≤ Ma := hbounda
  have hcc0 : (0 : ℝ) ≤ commConst q0 := commConst_nonneg hq00
  have hfSCN0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma :=
    fieldSumConst_nonneg hq hCW hside
  have hs20 : (0 : ℝ) ≤ Real.sqrt 2 ^ (q0 + 1) := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have hone : (1 : ℝ) ≤ (1 + t) ^ (q0 + 2) := one_le_one_add_rpow ht (by linarith)
  -- the `t`-factor of the applied commutator estimate, dominated
  have hZ : (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
      ≤ Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 2) := by
    have h1 : (Real.sqrt 2 * jbr t) ^ (q0 + 1)
        ≤ Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 1) :=
      sqrt_two_jbr_rpow_le ht (by linarith) le_rfl
    have h2 : (0 : ℝ) ≤ 1 + t := by linarith
    have h3 : (1 + t) * ((1 + t) ^ (q0 + 1)) = (1 + t) ^ (q0 + 2) := by
      have hpos : (0 : ℝ) < 1 + t := by linarith
      have hsplit := Real.rpow_add hpos (q0 + 1) 1
      rw [Real.rpow_one] at hsplit
      have hadd : q0 + 1 + (1 : ℝ) = q0 + 2 := by ring
      rw [hadd] at hsplit
      rw [hsplit]
      ring
    calc (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
        ≤ (1 + t) * (Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 1)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = Real.sqrt 2 ^ (q0 + 1) * ((1 + t) * (1 + t) ^ (q0 + 1)) := by ring
      _ = Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 2) := by rw [h3]
  -- per multi-index
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ 0 (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) (h α)))
        ≤ commConst q0 * Real.sqrt 2 ^ (q0 + 1)
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
            * (1 + t) ^ (q0 + 2)
            * sobolevNormQ q0 (mixedCoeffUncurry (h α)) := by
    intro α hα
    refine le_trans (commCoeff_bound_at_background P hq hq0 hN hCW hgam (pmidOf_nonneg hq00) hside
      W hW a hvel
      hreg hL2 hafin ht (h α) (hmeasfib α) (hfinh α hα)) ?_
    have hn0 : (0 : ℝ) ≤ sobolevNormQ q0 (mixedCoeffUncurry (h α)) := sobolevNormQ_nonneg _ _
    refine mul_le_mul_of_nonneg_right ?_ hn0
    have hfield : (d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma
          * xlowNorm P (pmidOf q0 d) (fun β => mixedCoeffUncurry (a β))
        ≤ (d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma :=
      mul_le_mul_of_nonneg_left hbounda' (mul_nonneg hd0 hfSCN0)
    have hfield0 : (0 : ℝ) ≤ (d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma
        * xlowNorm P (pmidOf q0 d) (fun β => mixedCoeffUncurry (a β)) :=
      mul_nonneg (mul_nonneg hd0 hfSCN0) (xlowNorm_nonneg P _ _)
    calc commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma
                * xlowNorm P (pmidOf q0 d) (fun β => mixedCoeffUncurry (a β)))
        = (commConst q0 * ((1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)))
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma
                * xlowNorm P (pmidOf q0 d) (fun β => mixedCoeffUncurry (a β))) := by ring
      _ ≤ (commConst q0 * (Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 2)))
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma
                * xlowNorm P (pmidOf q0 d) (fun β => mixedCoeffUncurry (a β))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hcc0) hfield0
      _ ≤ (commConst q0 * (Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 2)))
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma) :=
          mul_le_mul_of_nonneg_left hfield
            (mul_nonneg hcc0 (mul_nonneg hs20 (le_trans zero_le_one hone)))
      _ = commConst q0 * Real.sqrt 2 ^ (q0 + 1)
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
            * (1 + t) ^ (q0 + 2) := by ring
  -- sum, then the finite Cauchy--Schwarz at `f = g`
  have hK0 : (0 : ℝ) ≤ commConst q0 * Real.sqrt 2 ^ (q0 + 1)
      * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
      * (1 + t) ^ (q0 + 2) := by
    have h1 : (0 : ℝ) ≤ (1 + t) ^ (q0 + 2) := le_trans zero_le_one hone
    positivity
  have hstep1 : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * sobolevNormQ 0
              (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) (h α)))
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (commConst q0 * Real.sqrt 2 ^ (q0 + 1)
              * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
              * (1 + t) ^ (q0 + 2))
            * (sobolevNormQ q0 (mixedCoeffUncurry (h α))
                * sobolevNormQ q0 (mixedCoeffUncurry (h α))) := by
    refine Finset.sum_le_sum fun α hα => ?_
    have := mul_le_mul_of_nonneg_left (hterm α hα)
      (sobolevNormQ_nonneg q0 (mixedCoeffUncurry (h α)))
    calc sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * sobolevNormQ 0
              (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) (h α)))
        ≤ sobolevNormQ q0 (mixedCoeffUncurry (h α))
            * (commConst q0 * Real.sqrt 2 ^ (q0 + 1)
                * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
                * (1 + t) ^ (q0 + 2)
                * sobolevNormQ q0 (mixedCoeffUncurry (h α))) := this
      _ = (commConst q0 * Real.sqrt 2 ^ (q0 + 1)
              * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
              * (1 + t) ^ (q0 + 2))
            * (sobolevNormQ q0 (mixedCoeffUncurry (h α))
                * sobolevNormQ q0 (mixedCoeffUncurry (h α))) := by ring
  have hsq : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * sobolevNormQ q0 (mixedCoeffUncurry (h α))
      ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) ^ 2 := by
    have h1 := sum_mul_le_sum_mul_sum (multiIndexLeDeg d (Nat.floor P.m))
      (fun α => sobolevNormQ q0 (mixedCoeffUncurry (h α)))
      (fun α => sobolevNormQ q0 (mixedCoeffUncurry (h α)))
      (fun α _ => sobolevNormQ_nonneg _ _) (fun α _ => sobolevNormQ_nonneg _ _)
    rw [← xlowNorm_def] at h1
    rw [pow_two]
    exact h1
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h α))
          * sobolevNormQ 0
              (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) (h α)))
      ≤ _ := hstep1
    _ = (commConst q0 * Real.sqrt 2 ^ (q0 + 1)
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
            * (1 + t) ^ (q0 + 2))
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              (sobolevNormQ q0 (mixedCoeffUncurry (h α))
                * sobolevNormQ q0 (mixedCoeffUncurry (h α))) := by
        rw [← Finset.mul_sum]
    _ ≤ (commConst q0 * Real.sqrt 2 ^ (q0 + 1)
            * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
            * (1 + t) ^ (q0 + 2))
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hK0
    _ = commConst q0 * Real.sqrt 2 ^ (q0 + 1)
          * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * Ma)
          * (1 + t) ^ (q0 + 2)
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) ^ 2 := by ring

/-! ## The split, the Cauchy–Schwarz, and the exact cancellation -/

/-- **Item 43's per-multi-index step, summed over the moment index.**

The pairing against the four-term right-hand side splits (`re_coeffPairing_sobolev_neg_sub_three`),
three of the four terms go through Cauchy–Schwarz directly, and the fourth — the top-order
transport shear — is replaced by the commutator pairing **exactly** before its Cauchy–Schwarz
(`hcancel`, which `eq:P15a-exact-cancel` supplies).

No integrability licence appears: the split is paid for by membership of all five fields in
`L²(coeffMeasure d d)`, which is what the `≠ ⊤` hypotheses give.

Faithfulness: exact (the bookkeeping of item 43's four groups; every divergence is on the estimates
it composes). -/
theorem sum_two_re_pairing_le (P : LDParameters d) {q0 : ℝ}
    (h A B C1 C2 comm F : (Fin d → ℕ) → MixedCoeffField d d)
    (hF : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), F α = -A α - B α - C1 α - C2 α)
    (hmh : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (h α)) (coeffMeasure d d))
    (hmA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (A α)) (coeffMeasure d d))
    (hmB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (B α)) (coeffMeasure d d))
    (hmC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (C1 α)) (coeffMeasure d d))
    (hmC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (C2 α)) (coeffMeasure d d))
    (hmcomm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (comm α)) (coeffMeasure d d))
    (hfh : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hfA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (A α)) ≠ ⊤)
    (hfB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (B α)) ≠ ⊤)
    (hfC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (C1 α)) ≠ ⊤)
    (hfC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (C2 α)) ≠ ⊤)
    (hfcomm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry (comm α)) ≠ ⊤)
    (hcancel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      (coeffPairing (sobolevMulCoeff q0 (h α)) (sobolevMulCoeff q0 (C1 α))).re
        = (coeffPairing (sobolevMulCoeff q0 (h α)) (comm α)).re) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing (sobolevMulCoeff q0 (h α)) (sobolevMulCoeff q0 (F α))).re
      ≤ 2 * ((∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ q0 (mixedCoeffUncurry (A α)))
            + (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ q0 (mixedCoeffUncurry (B α)))
            + (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ 0 (mixedCoeffUncurry (comm α)))
            + ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ q0 (mixedCoeffUncurry (C2 α))) := by
  classical
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      2 * (coeffPairing (sobolevMulCoeff q0 (h α)) (sobolevMulCoeff q0 (F α))).re
        ≤ 2 * (sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ q0 (mixedCoeffUncurry (A α))
              + sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ q0 (mixedCoeffUncurry (B α))
              + sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ 0 (mixedCoeffUncurry (comm α))
              + sobolevNormQ q0 (mixedCoeffUncurry (h α))
                  * sobolevNormQ q0 (mixedCoeffUncurry (C2 α))) := by
    intro α hα
    have hsplit := re_coeffPairing_sobolev_neg_sub_three q0 (h α) (A α) (B α) (C1 α) (C2 α)
      (hmh α hα) (hmA α hα) (hmB α hα) (hmC1 α hα) (hmC2 α hα) (hfh α hα) (hfA α hα)
      (hfB α hα) (hfC1 α hα) (hfC2 α hα)
    rw [hF α hα, hsplit, hcancel α hα]
    have cA := abs_le.mp (abs_re_coeffPairing_sobolev_le q0 (h α) (A α) (hmh α hα)
      (hmA α hα) (hfh α hα) (hfA α hα))
    have cB := abs_le.mp (abs_re_coeffPairing_sobolev_le q0 (h α) (B α) (hmh α hα)
      (hmB α hα) (hfh α hα) (hfB α hα))
    have cC2 := abs_le.mp (abs_re_coeffPairing_sobolev_le q0 (h α) (C2 α) (hmh α hα)
      (hmC2 α hα) (hfh α hα) (hfC2 α hα))
    have cComm := abs_le.mp (abs_re_coeffPairing_sobolev_zero_le q0 (h α) (comm α)
      (hmh α hα) (hmcomm α hα) (hfh α hα) (hfcomm α hα))
    linarith [cA.1, cB.1, cC2.1, cComm.1]
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]

end

end Limit

end LandauDamping
