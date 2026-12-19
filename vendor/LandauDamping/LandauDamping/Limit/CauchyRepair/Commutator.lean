import LandauDamping.Limit.CauchyRepair.NormBridge
import LandauDamping.Limit.CauchyRepair.Symbol
import LandauDamping.Limit.CauchyRepair.Shear
import LandauDamping.Limit.FieldModeSum

/-!
# P15a Layer G — the repaired commutator bound `lem:P15a-commutator`

The headline estimate of `IntakeTex/P15a_cauchy_repair_pedantic.tex`'s commutator step, on the
coefficient carrier:

    ‖Ĉ[w]‖_{L²} ≤ C(q₀)·(1+t)·(√2⟨t⟩)^{q₀+1}·(Σ_ℓ ⟨ℓ⟩^{q₀+1}Σ_j‖Ê(ℓ)_j‖)·‖w‖_{H^{q₀}} ,

where `Ĉ[w] = commCoeff q₀ t E w` is `CauchyRepair/Shear.lean`'s commutator coefficient
`eq:P15a-exact-cancel`.

## The three-step shape of the proof, and where each landed input enters

Write `A := ⟨k,η⟩`, `B_ℓ := ⟨k−ℓ, η−t·ℓ⟩`, `Z_ℓ := √2·⟨t⟩·⟨ℓ⟩`.

1. **The scalar factor** (`comm_scalar_bound`, `mixedBracket_mul_abs_rpow_sub_le`). The mean-value
   bound `CauchyRepair/Symbol.lean`'s `abs_mixedBracket_rpow_sub_shear_le` gives
   `|A^{q₀} − B_ℓ^{q₀}| ≤ q₀2^{q₀−1}Z_ℓ(A^{q₀−1} + B_ℓ^{q₀−1})`, and the streaming symbol costs
   one more `A` (`norm_dtSymbol_le`, finding M1). The product `A·(A^{q₀−1} + B_ℓ^{q₀−1})` is then
   reduced to `B_ℓ^{q₀}` times a **pure lattice factor** — the step the source's own boldface warns
   must happen *before* the `ℓ`-convolution, because afterwards `A^{q₀−1}` no longer splits into a
   `t`-factor times an `ℓ`-factor. The two reductions are `mixedBracket_rpow_sub_one_shear_le` at
   `q := q₀+1` and the bracket triangle inequality `A ≤ Z_ℓ + B_ℓ`.
2. **The pointwise majorant** (`norm_commCoeff_lattice_term_le`). Termwise in `(ℓ, j)`, with
   `Ψ(k,η) := ⟨k,η⟩^{q₀}·ŵ(k,η)` absorbing the `B_ℓ^{q₀}`:
   `‖Σ_j …‖ ≤ C(q₀)(1+|t|)(√2⟨t⟩)^{q₀+1}⟨ℓ⟩^{q₀+1}(Σ_j‖E(ℓ)_j‖)·‖Ψ(k−ℓ, η−t·ℓ)‖`.
   Every term carries `Ψ` rather than `ŵ` — the four pieces of step 1 do not all come with a
   `B_ℓ^{q₀}`, and `1 ≤ ⟨·⟩^{q₀}` (`one_le_sobolevWeight`) is what makes them uniform.
3. **The `ℓ²_kL²_η` assembly** (`sobolevNormQ_zero_le_of_shearConv_majorant`). The majorant is
   exactly the shape of the landed sheared-`ℓ¹` Minkowski bound
   `Nonlinear.ennMixedL2_enorm_shearConv_le`, so the `ℓ`-sum leaves the norm as a scalar. The work
   happens in `ℝ≥0∞`, per `CauchyRepair/NormBridge.lean`'s module docstring, and descends to
   `sobolevNormQ` exactly once at the end (`sobolevNormQ_le_of_ennMixedL2_le`).

## Why the left-hand order is `0` and not `q₀`

`commCoeff` already carries the weight difference `A^{q₀} − B_ℓ^{q₀}` inside itself: it is the
coefficient field of `𝒟ₜ·[⟨∇⟩^{q₀}, Φ·]w`, an object whose `L²` norm is the *unweighted* one. So
the left-hand side is `sobolevNormQ 0`, i.e. `‖·‖_{L²}`, and the `q₀` on the right is the order of
the datum `w`. Nothing in this file measures `commCoeff` at order `q₀`.

## Interval and regime

`t ≥ 0` (the sign is used only to read `1 + |t|` as `1 + t`); every `d ≥ 1`; every `q₀` admissible
for `P` — from which `1 ≤ q₀` is *derived*, not assumed, since `q0Admissible` gives `d < q₀` and
`LDParameters.hd` gives `1 ≤ d`. No horizon `T`, no regularization parameter `ε`, and no profile
appears in items 25–26; item 27 instantiates the field at the background potential.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-commutator` (`eq:P15a-commutator-bound`,
`eq:P15a-two-pieces`), and `cor:P15-field-appl`(a) "extended to general `N`" for the applied form.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The constant -/

/-- **The commutator constant of `eq:P15a-commutator-bound`.**

`C(q₀) = q₀·2^{q₀−1}·(2^{q₀+1} + 2)` (all `Real.rpow`). The three factors are, in order: the
mean-value derivative `q₀` and its doubling `2^{q₀−1}` from `abs_mixedBracket_rpow_sub_shear_le`,
and the four-term collapse of step 1 above — `2^{q₀} + 2^{q₀} + 1 + 1` — where the two `2^{q₀}`'s
come from Peetre doubling in `mixedBracket_rpow_sub_one_shear_le` and the two `1`'s from the
triangle-inequality branch `A ≤ Z_ℓ + B_ℓ`.

Depends on `q₀` alone: not on `d`, not on `t`, not on the field, not on `ε`. -/
def commConst (q0 : ℝ) : ℝ := q0 * 2 ^ (q0 - 1) * (2 ^ (q0 + 1) + 2)

theorem commConst_def (q0 : ℝ) :
    commConst q0 = q0 * 2 ^ (q0 - 1) * (2 ^ (q0 + 1) + 2) := rfl

theorem commConst_pos {q0 : ℝ} (hq0 : 0 < q0) : 0 < commConst q0 := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (q0 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (q0 + 1) := Real.rpow_pos_of_pos (by norm_num) _
  rw [commConst]
  positivity

theorem commConst_nonneg {q0 : ℝ} (hq0 : 0 ≤ q0) : 0 ≤ commConst q0 := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (q0 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (q0 + 1) := Real.rpow_pos_of_pos (by norm_num) _
  rw [commConst]
  exact mul_nonneg (mul_nonneg hq0 h1.le) (by linarith)

/-! ## Step 1 — the scalar factor -/

/-- **The lattice shear factor `Z_ℓ = √2·⟨t⟩·⟨ℓ⟩` is `≥ 1`.**

Each of the three factors is: `√2 ≥ 1`, `⟨t⟩ ≥ 1` (`one_le_jbr`), `⟨ℓ⟩ ≥ 1`
(`one_le_latticeBracket`). This is what lets step 1's four-term collapse absorb a bare `Z_ℓ` and a
bare `Z_ℓ²` into the single power `Z_ℓ^{q₀}`.

Regime: every real `t` (no sign condition), every `ℓ`, every `d`. -/
theorem one_le_shearFactor (t : ℝ) (l : LatticeVec d) :
    (1 : ℝ) ≤ Real.sqrt 2 * jbr t * latticeBracket l := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hjt : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hlb : (1 : ℝ) ≤ latticeBracket (d := d) l := one_le_latticeBracket l
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 * jbr t := by nlinarith
  nlinarith

/-- **Step 1 as pure real arithmetic.** With `A, B, Z ≥ 1`, `1 ≤ q₀`, a scalar `S ≥ 0` obeying the
mean-value bound `S ≤ q₀2^{q₀−1}Z(A^{q₀−1} + B^{q₀−1})`, the Peetre split
`A^{q₀} ≤ 2^{q₀}(Z^{q₀} + B^{q₀})` and the triangle inequality `A ≤ Z + B`:

    A·S ≤ C(q₀)·Z^{q₀+1}·B^{q₀} .

The four terms of the collapse are `2^{q₀}Z^{q₀}·1`, `2^{q₀}·B^{q₀}`, `Z·B^{q₀−1}` and `B^{q₀}`,
each dominated by `Z^{q₀}B^{q₀}` using `1 ≤ Z^{q₀}`, `1 ≤ B^{q₀}`, `Z ≤ Z^{q₀}` (which is where
`1 ≤ q₀` is spent) and `B^{q₀−1} ≤ B^{q₀}`.

Stated on abstract reals rather than on brackets: no frequency, no shear, no `d`. The geometric
inputs are supplied by the caller. -/
theorem comm_scalar_bound {q0 A B Z S : ℝ} (hq1 : 1 ≤ q0)
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hZ1 : 1 ≤ Z)
    (hS : S ≤ q0 * 2 ^ (q0 - 1) * Z * (A ^ (q0 - 1) + B ^ (q0 - 1)))
    (hAq : A ^ q0 ≤ 2 ^ q0 * (Z ^ q0 + B ^ q0))
    (htri : A ≤ Z + B) :
    A * S ≤ commConst q0 * Z ^ (q0 + 1) * B ^ q0 := by
  have hq0 : (0 : ℝ) ≤ q0 := by linarith
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
  have hZpos : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ1
  have h2q0 : (0 : ℝ) < (2 : ℝ) ^ q0 := Real.rpow_pos_of_pos (by norm_num) _
  have h2q1 : (0 : ℝ) < (2 : ℝ) ^ (q0 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  -- the four elementary power facts
  have hZq0nn : (0 : ℝ) ≤ Z ^ q0 := Real.rpow_nonneg hZpos.le _
  have hBq0nn : (0 : ℝ) ≤ B ^ q0 := Real.rpow_nonneg hBpos.le _
  have hBq1nn : (0 : ℝ) ≤ B ^ (q0 - 1) := Real.rpow_nonneg hBpos.le _
  have hZq0 : (1 : ℝ) ≤ Z ^ q0 := by
    calc (1 : ℝ) = Z ^ (0 : ℝ) := (Real.rpow_zero Z).symm
      _ ≤ Z ^ q0 := Real.rpow_le_rpow_of_exponent_le hZ1 hq0
  have hBq0 : (1 : ℝ) ≤ B ^ q0 := by
    calc (1 : ℝ) = B ^ (0 : ℝ) := (Real.rpow_zero B).symm
      _ ≤ B ^ q0 := Real.rpow_le_rpow_of_exponent_le hB1 hq0
  have hZle : Z ≤ Z ^ q0 := by
    calc Z = Z ^ (1 : ℝ) := (Real.rpow_one Z).symm
      _ ≤ Z ^ q0 := Real.rpow_le_rpow_of_exponent_le hZ1 hq1
  have hBle : B ^ (q0 - 1) ≤ B ^ q0 :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  -- the two `x·x^{q₀−1} = x^{q₀}` splits
  have hAsplit : A ^ q0 = A * A ^ (q0 - 1) := by
    have h := Real.rpow_add hApos 1 (q0 - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (q0 - 1) = q0 by ring] at h
    exact h
  have hBsplit : B ^ q0 = B * B ^ (q0 - 1) := by
    have h := Real.rpow_add hBpos 1 (q0 - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (q0 - 1) = q0 by ring] at h
    exact h
  have hZsplit : Z ^ (q0 + 1) = Z ^ q0 * Z := Real.rpow_add_one (ne_of_gt hZpos) q0
  have hpow2 : (2 : ℝ) ^ (q0 + 1) = 2 ^ q0 * 2 := Real.rpow_add_one (by norm_num) q0
  -- the two dominations of a single power by the product
  have hd1 : Z ^ q0 ≤ Z ^ q0 * B ^ q0 := le_mul_of_one_le_right hZq0nn hBq0
  have hd2 : B ^ q0 ≤ Z ^ q0 * B ^ q0 := le_mul_of_one_le_left hBq0nn hZq0
  -- piece one: the Peetre split
  have hP1 : A ^ q0 ≤ 2 ^ q0 * (2 * (Z ^ q0 * B ^ q0)) := by
    refine hAq.trans (mul_le_mul_of_nonneg_left ?_ h2q0.le)
    linarith
  -- piece two: the triangle-inequality branch
  have hP2 : A * B ^ (q0 - 1) ≤ 2 * (Z ^ q0 * B ^ q0) := by
    have h3 : A * B ^ (q0 - 1) ≤ (Z + B) * B ^ (q0 - 1) :=
      mul_le_mul_of_nonneg_right htri hBq1nn
    have h4 : Z * B ^ (q0 - 1) ≤ Z ^ q0 * B ^ q0 :=
      mul_le_mul hZle hBle hBq1nn hZq0nn
    have h5 : (Z + B) * B ^ (q0 - 1) = Z * B ^ (q0 - 1) + B ^ q0 := by
      rw [hBsplit]; ring
    linarith
  -- the bracket collapse
  have hkey : A * (A ^ (q0 - 1) + B ^ (q0 - 1))
      ≤ (2 ^ (q0 + 1) + 2) * (Z ^ q0 * B ^ q0) := by
    calc A * (A ^ (q0 - 1) + B ^ (q0 - 1)) = A ^ q0 + A * B ^ (q0 - 1) := by
          rw [hAsplit]; ring
      _ ≤ 2 ^ q0 * (2 * (Z ^ q0 * B ^ q0)) + 2 * (Z ^ q0 * B ^ q0) := by linarith
      _ = (2 ^ (q0 + 1) + 2) * (Z ^ q0 * B ^ q0) := by rw [hpow2]; ring
  -- assemble
  have hcnn : (0 : ℝ) ≤ q0 * 2 ^ (q0 - 1) * Z :=
    mul_nonneg (mul_nonneg hq0 h2q1.le) hZpos.le
  calc A * S ≤ A * (q0 * 2 ^ (q0 - 1) * Z * (A ^ (q0 - 1) + B ^ (q0 - 1))) :=
        mul_le_mul_of_nonneg_left hS hApos.le
    _ = q0 * 2 ^ (q0 - 1) * Z * (A * (A ^ (q0 - 1) + B ^ (q0 - 1))) := by ring
    _ ≤ q0 * 2 ^ (q0 - 1) * Z * ((2 ^ (q0 + 1) + 2) * (Z ^ q0 * B ^ q0)) :=
        mul_le_mul_of_nonneg_left hkey hcnn
    _ = commConst q0 * (Z ^ q0 * Z) * B ^ q0 := by rw [commConst_def]; ring
    _ = commConst q0 * Z ^ (q0 + 1) * B ^ q0 := by rw [hZsplit]

/-- **Step 1 at the shear geometry.** For `1 ≤ q₀`, every real `t`, every `(k, ℓ)` and every `η`,

    ⟨k,η⟩·|⟨k,η⟩^{q₀} − ⟨k−ℓ,η−t·ℓ⟩^{q₀}|
      ≤ C(q₀)·(√2⟨t⟩⟨ℓ⟩)^{q₀+1}·⟨k−ℓ,η−t·ℓ⟩^{q₀} .

The left-hand `⟨k,η⟩` is the streaming symbol's size stripped of its `1 + |t|`
(`norm_dtSymbol_le`); the right-hand side is a pure lattice factor times the *shifted* weight, so
the `ℓ`-sum that follows is a genuine `ℓ¹`-convolution.

Route: `comm_scalar_bound` with `A := ⟨k,η⟩`, `B := ⟨k−ℓ,η−t·ℓ⟩`, `Z := √2⟨t⟩⟨ℓ⟩`, whose three
geometric inputs are `abs_mixedBracket_rpow_sub_shear_le`,
`mixedBracket_rpow_sub_one_shear_le` at `q := q₀+1`, and `mixedBracket_add_le` composed with
`mixedBracket_onLine_le_sqrt_two_latticeBracket`.

Regime: `1 ≤ q₀`; every real `t` (no sign condition), every `k`, `ℓ`, `η`, every `d`. -/
theorem mixedBracket_mul_abs_rpow_sub_le {q0 : ℝ} (hq1 : 1 ≤ q0) (t : ℝ)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η
        * |mixedBracket k η ^ q0
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|
      ≤ commConst q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ (q0 + 1)
          * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 := by
  have hA1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
  have hB1 : (1 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    one_le_mixedBracket _ _
  have hZ1 : (1 : ℝ) ≤ Real.sqrt 2 * jbr t * latticeBracket l := one_le_shearFactor t l
  -- the mean-value bound
  have hS := abs_mixedBracket_rpow_sub_shear_le q0 hq1 t k l η
  -- the Peetre split, from item 16 at `q := q₀ + 1`
  have hAq : mixedBracket k η ^ q0
      ≤ 2 ^ q0 * ((Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
          + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0) := by
    have h := mixedBracket_rpow_sub_one_shear_le (q0 + 1) (by linarith) t k l η
    simpa only [add_sub_cancel_right] using h
  -- the bracket triangle inequality `A ≤ Z + B`
  have htri : mixedBracket k η
      ≤ Real.sqrt 2 * jbr t * latticeBracket l
        + mixedBracket (k - l) (η - t • latticeToEuclidean l) := by
    have hkl : l + (k - l) = k := by abel
    have hηl : t • latticeToEuclidean l + (η - t • latticeToEuclidean l) = η := by abel
    have hadd := mixedBracket_add_le l (k - l) (t • latticeToEuclidean l)
      (η - t • latticeToEuclidean l)
    rw [hkl, hηl] at hadd
    have hB := mixedBracket_onLine_le_sqrt_two_latticeBracket t l
    linarith
  exact comm_scalar_bound hq1 hA1 hB1 hZ1 hS hAq htri

/-! ## Step 2 — the pointwise majorant -/

/-- **The pointwise majorant of `eq:P15a-commutator-bound`, termwise in the lattice variable.**

At every `(k, η)` and every `ℓ`, with `Ψ(k,η) := ⟨k,η⟩^{q₀}·ŵ(k,η)`,

    ‖Σ_j E(ℓ)_j·p_j(k,η)·(⟨k,η⟩^{q₀} − ⟨k−ℓ,η−t·ℓ⟩^{q₀})·ŵ(k−ℓ,η−t·ℓ)‖
      ≤ C(q₀)(1+|t|)·((√2⟨t⟩)^{q₀+1}⟨ℓ⟩^{q₀+1})·(Σ_j‖E(ℓ)_j‖)·‖Ψ(k−ℓ, η−t·ℓ)‖ .

Two things make this the right shape for the `ℓ²_kL²_η` step that follows: the `t`-factor
`(√2⟨t⟩)^{q₀+1}` and the lattice factor `⟨ℓ⟩^{q₀+1}` are **separated** (which is why
`CauchyRepair/Symbol.lean` performs the on-line conversion once, before any convolution), and the
shifted field appears as `Ψ` rather than `ŵ`, so the shifted Sobolev weight is inside the norm and
the `ℓ`-sum is a plain `ℓ¹`-convolution.

The `j`-sum costs only `Σ_j‖E(ℓ)_j‖`: the symbol bound `norm_dtSymbol_le` is uniform in `j`, so the
`Fin d`-sum is `Finset.sum_le_sum` termwise with no `√d` and no `d`-dependent constant.

Regime: `1 ≤ q₀`; every real `t` (no sign condition, hence `1 + |t|` rather than `1 + t`), every
`k`, `ℓ`, `η`, every field `E` and every coefficient field `w`. No summability: this is a single
term of the lattice series. -/
theorem norm_commCoeff_lattice_term_le {q0 : ℝ} (hq1 : 1 ≤ q0) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ q0
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ commConst q0 * (1 + |t|)
            * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖ := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := by linarith
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hBnn : (0 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hZnn : (0 : ℝ) ≤ Real.sqrt 2 * jbr t := mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le
  have hlbnn : (0 : ℝ) ≤ latticeBracket (d := d) l := latticeBracket_nonneg l
  -- `‖Ψ‖` is the shifted weight times `‖ŵ‖`
  have hPsi : ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l)‖
      = mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0
          * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sobolevWeight_apply,
      abs_of_nonneg hBnn]
  -- the shear factor's power splits into a `t`-factor and a lattice factor
  have hsplit : (Real.sqrt 2 * jbr t * latticeBracket l) ^ (q0 + 1)
      = (Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1) :=
    Real.mul_rpow hZnn hlbnn
  -- the scalar bound of step 1
  have hscal := mixedBracket_mul_abs_rpow_sub_le hq1 t k l η
  -- the per-`j` bound
  have hj : ∀ j : Fin d,
      ‖E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ q0
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        ≤ (commConst q0 * (1 + |t|)
              * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
              * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                  * w (k - l) (η - t • latticeToEuclidean l)‖) * ‖E l j‖ := by
    intro j
    have hsym : ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η :=
      norm_dtSymbol_le t k η j
    have hdiff : ‖((mixedBracket k η ^ q0
          - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)‖
        = |mixedBracket k η ^ q0
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hprod : ‖E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ q0
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
            * |mixedBracket k η ^ q0
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
      rw [norm_mul, norm_mul, norm_mul, hdiff]
    rw [hprod, hPsi]
    -- collect the two frequency-side factors
    have hmid : ‖Nonlinear.dtSymbol t k η j‖
          * |mixedBracket k η ^ q0
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|
        ≤ (1 + |t|) * (commConst q0
            * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
            * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0) := by
      calc ‖Nonlinear.dtSymbol t k η j‖
            * |mixedBracket k η ^ q0
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|
          ≤ ((1 + |t|) * mixedBracket k η)
              * |mixedBracket k η ^ q0
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0| :=
            mul_le_mul_of_nonneg_right hsym (abs_nonneg _)
        _ = (1 + |t|) * (mixedBracket k η
              * |mixedBracket k η ^ q0
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|) := by ring
        _ ≤ (1 + |t|) * (commConst q0
              * (Real.sqrt 2 * jbr t * latticeBracket l) ^ (q0 + 1)
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0) :=
            mul_le_mul_of_nonneg_left hscal ht0
        _ = (1 + |t|) * (commConst q0
              * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0) := by
            rw [hsplit]
    have hE0 : (0 : ℝ) ≤ ‖E l j‖ := norm_nonneg _
    have hw0 : (0 : ℝ) ≤ ‖w (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
    calc ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
            * |mixedBracket k η ^ q0
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖
              * |mixedBracket k η ^ q0
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0|)
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by ring
      _ ≤ ‖E l j‖ * ((1 + |t|) * (commConst q0
              * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0))
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hE0) hw0
      _ = (commConst q0 * (1 + |t|)
              * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
              * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0
                  * ‖w (k - l) (η - t • latticeToEuclidean l)‖)) * ‖E l j‖ := by ring
  calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q0
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q0
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (commConst q0 * (1 + |t|)
            * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖) * ‖E l j‖ :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (commConst q0 * (1 + |t|)
            * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖)
          * ∑ j : Fin d, ‖E l j‖ := (Finset.mul_sum _ _ _).symm
    _ = commConst q0 * (1 + |t|)
            * ((Real.sqrt 2 * jbr t) ^ (q0 + 1) * latticeBracket l ^ (q0 + 1))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖ := by ring

/-! ## Step 3 — the `ℓ²_kL²_η` assembly -/

/-- **The assembly step, abstracted.** A coefficient field dominated pointwise by a sheared
`ℓ¹`-convolution of the *weighted* datum has `L²` norm at most the `ℓ¹` mass times the datum's
`H^{q₀}` norm:

    ‖â‖ₑ(k,η) ≤ Σ_ℓ G_ℓ‖Ψ(k−ℓ, η−t·ℓ)‖ₑ   ⟹   ‖a‖_{L²} ≤ (Σ_ℓ G_ℓ)·‖w‖_{H^{q₀}} ,

with `Ψ(k,η) = ⟨k,η⟩^{q₀}ŵ(k,η)`.

This is the landed sheared Minkowski bound `Nonlinear.ennMixedL2_enorm_shearConv_le` plus the two
directions of `CauchyRepair/NormBridge.lean`. All of the work is in `ℝ≥0∞` — where the shear bound
needs neither summability nor finiteness — and the descent to `ℝ` happens exactly once, at the
end, via `sobolevNormQ_le_of_ennMixedL2_le`. The left-hand order is `0` because `sobolevWeight 0`
is identically `1`.

`hGs` is needed only to turn `Σ_ℓ ofReal G_ℓ` into `ofReal (Σ_ℓ G_ℓ)`; `hwfin` is the standing
`≠ ⊤` that makes `sobolevNormQ q₀ w` the real value of the `ℝ≥0∞` functional rather than its junk
`0`.

Regime: every real `q₀` (no sign condition — `sobolevWeight` is positive at every real order),
every real `t`, every `d`. No field and no profile: this is carrier bookkeeping. -/
theorem sobolevNormQ_zero_le_of_shearConv_majorant {q0 : ℝ} (t : ℝ)
    (a w : MixedCoeffField d d) (G : LatticeVec d → ℝ)
    (hG0 : ∀ l, 0 ≤ G l) (hGs : Summable G)
    (hw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry w) ≠ ⊤)
    (hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖a k η‖ₑ ≤ ∑' l : LatticeVec d, ENNReal.ofReal (G l)
        * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ₑ) :
    sobolevNormQ 0 (mixedCoeffUncurry a)
      ≤ (∑' l : LatticeVec d, G l) * sobolevNormQ q0 (mixedCoeffUncurry w) := by
  classical
  have htsum0 : (0 : ℝ) ≤ ∑' l : LatticeVec d, G l := tsum_nonneg hG0
  have hC0 : (0 : ℝ) ≤ (∑' l : LatticeVec d, G l) * sobolevNormQ q0 (mixedCoeffUncurry w) :=
    mul_nonneg htsum0 (sobolevNormQ_nonneg _ _)
  -- the weighted datum, and its measurability
  have hΨm : ∀ k : LatticeVec d, AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ((sobolevWeight q0 k η : ℝ) : ℂ) * w k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    have hm : Measurable fun η : EuclideanSpace ℝ (Fin d) => ((sobolevWeight q0 k η : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_sobolevWeight q0 k)
    exact hm.aestronglyMeasurable.mul (hw k)
  -- the enorm of the weighted datum is the `ℝ≥0∞` weight times the enorm
  have hΨeq : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ‖((sobolevWeight q0 k η : ℝ) : ℂ) * w k η‖ₑ)
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ENNReal.ofReal (sobolevWeight q0 k η) * ‖w k η‖ₑ := by
    funext k η
    rw [enorm_mul, Nonlinear.enorm_ofReal_of_nonneg (sobolevWeight_pos q0 k η).le]
  -- the three inequalities of the chain
  have h1 : ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) => ‖a k η‖ₑ)
      ≤ ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ∑' l : LatticeVec d, ENNReal.ofReal (G l)
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
    ennMixedL2_mono fun k η => hpt k η
  have h2 := Nonlinear.ennMixedL2_enorm_shearConv_le t (fun l => ENNReal.ofReal (G l))
    (fun k η => ((sobolevWeight q0 k η : ℝ) : ℂ) * w k η) hΨm
  have h3 : ∑' l : LatticeVec d, ENNReal.ofReal (G l)
      = ENNReal.ofReal (∑' l : LatticeVec d, G l) :=
    (ENNReal.ofReal_tsum_of_nonneg hG0 hGs).symm
  have h4 : ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ‖((sobolevWeight q0 k η : ℝ) : ℂ) * w k η‖ₑ)
      = ENNReal.ofReal (sobolevNormQ q0 (mixedCoeffUncurry w)) := by
    rw [hΨeq]
    exact ennMixedL2_weighted_eq_ofReal_sobolevNormQ w hwfin
  -- descend
  refine sobolevNormQ_le_of_ennMixedL2_le (q := 0) a hC0 ?_
  have hleft : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (sobolevWeight (0 : ℝ) k η) * ‖a k η‖ₑ)
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) => ‖a k η‖ₑ := by
    funext k η
    rw [sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [hleft]
  calc ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) => ‖a k η‖ₑ)
      ≤ ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ∑' l : LatticeVec d, ENNReal.ofReal (G l)
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖ₑ) := h1
    _ ≤ (∑' l : LatticeVec d, ENNReal.ofReal (G l))
          * ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
              ‖((sobolevWeight q0 k η : ℝ) : ℂ) * w k η‖ₑ) := h2
    _ = ENNReal.ofReal (∑' l : LatticeVec d, G l)
          * ENNReal.ofReal (sobolevNormQ q0 (mixedCoeffUncurry w)) := by rw [h3, h4]
    _ = ENNReal.ofReal ((∑' l : LatticeVec d, G l)
          * sobolevNormQ q0 (mixedCoeffUncurry w)) := (ENNReal.ofReal_mul htsum0).symm

/-! ## Item 25 — `lem:P15a-commutator` / `eq:P15a-commutator-bound` -/

/-- **`eq:P15a-commutator-bound`, the repaired commutator estimate.** For `t ≥ 0`, an admissible
low order `q₀`, a lattice-coefficient field `E` with a summable `⟨ℓ⟩^{q₀+1}`-weighted mode sum, and
a datum `w` of finite `H^{q₀}` functional:

    ‖Ĉ[w]‖_{L²} ≤ C(q₀)·(1+t)·(√2⟨t⟩)^{q₀+1}·(Σ_ℓ ⟨ℓ⟩^{q₀+1}Σ_j‖E(ℓ)_j‖)·‖w‖_{H^{q₀}} .

`Ĉ[w] = commCoeff q₀ t E w` is `eq:P15a-exact-cancel`'s commutator coefficient; the left-hand order
is `0` (a bare `L²` norm) because the weight difference `⟨k,η⟩^{q₀} − ⟨k−ℓ,η−t·ℓ⟩^{q₀}` already
sits inside `commCoeff`.

Route: `norm_commCoeff_lattice_term_le` termwise, `enorm_tsum_le_tsum_enorm` (unconditional in
`ℝ≥0∞`, so no summability of the lattice series is needed to form the majorant), then
`sobolevNormQ_zero_le_of_shearConv_majorant`.

`1 ≤ q₀` is **derived**, not assumed: `q0Admissible` gives `(d : ℝ) < q₀` and `LDParameters.hd`
gives `1 ≤ d`.

Regime: `t ≥ 0` — used only to read `1 + |t|` as `1 + t`; every `d ≥ 1`; no horizon `T`, no
regularization parameter `ε`, no profile, and no `L²` norm of the field anywhere in the statement.

**The `t`-power is the sharp one.** The blueprint displays `(1 + t)²`; the derivation gives
`(1 + t)^1`, which is what is stated. The blueprint's display follows from it since `1 ≤ 1 + t` for
`t ≥ 0`, so nothing downstream is weakened.

**Faithfulness: weaker** — two departures from the source's display, neither affecting the
conclusion's strength — the coefficient is measured by the weighted mode sum
`Σ_ℓ ⟨ℓ,tℓ⟩^{q+1}‖Ê(ℓ)‖` rather than by `‖Φ‖_{W^{q+1,∞}}`, because the pullback field's joint
Fourier transform is a lattice-supported measure and the source's route to an `L¹` weighted
transform needs `Φ ∈ L²(𝕋^d×ℝ^d)`, which no nonzero pullback field is; and the constant carries the
factor `(1+t)(√2⟨t⟩)^{q+1}` that the source's `|p(ξ)| ≤ ⟨ξ⟩` and its `q,d`-only constant drop, the
streaming symbol being `i(η−tk)`. Register entry `MATH-P15a-commutator-modesum`. -/
theorem commCoeff_sobolevNormQ_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (hE : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)
    (hw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry w) ≠ ⊤) :
    sobolevNormQ 0 (mixedCoeffUncurry (commCoeff q0 t E w))
      ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * (∑' l : LatticeVec d, latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)
          * sobolevNormQ q0 (mixedCoeffUncurry w) := by
  classical
  -- `1 ≤ q₀` is derived from `d < q₀` and `1 ≤ d`
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  have hq1 : (1 : ℝ) ≤ q0 := le_of_lt (lt_of_le_of_lt hd1 hq0.lt_of_dim)
  have hq0nn : (0 : ℝ) ≤ q0 := by linarith
  have habs : |t| = t := abs_of_nonneg ht
  have hkap0 : (0 : ℝ) ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1) := by
    have h1 : (0 : ℝ) ≤ commConst q0 := commConst_nonneg hq0nn
    have h2 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ (q0 + 1) :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) _
    have h3 : (0 : ℝ) ≤ 1 + t := by linarith
    positivity
  have hG0 : ∀ l : LatticeVec d,
      0 ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖) := by
    intro l
    have h4 : (0 : ℝ) ≤ latticeBracket (d := d) l ^ (q0 + 1) :=
      Real.rpow_nonneg (latticeBracket_nonneg l) _
    have h5 : (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    exact mul_nonneg hkap0 (mul_nonneg h4 h5)
  have hGs : Summable fun l : LatticeVec d =>
      commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
        * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖) :=
    hE.mul_left _
  -- the pointwise majorant
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖commCoeff q0 t E w k η‖ₑ
        ≤ ∑' l : LatticeVec d, ENNReal.ofReal (commConst q0 * (1 + t)
              * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
              * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖))
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
    intro k η
    rw [commCoeff_apply]
    refine le_trans enorm_tsum_le_tsum_enorm (ENNReal.tsum_le_tsum ?_)
    intro l
    have hreal := norm_commCoeff_lattice_term_le hq1 t E w k l η
    rw [habs] at hreal
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (hG0 l)]
    refine ENNReal.ofReal_le_ofReal (le_trans hreal (le_of_eq ?_))
    ring
  -- the assembly, then the constant bookkeeping
  have hmain := sobolevNormQ_zero_le_of_shearConv_majorant (q0 := q0) t
    (commCoeff q0 t E w) w
    (fun l => commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
      * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖))
    hG0 hGs hw hwfin hpt
  refine le_trans hmain (le_of_eq ?_)
  rw [tsum_mul_left]

/-! ## Item 26 — the moment-family sum -/

/-- **`eq:P15a-commutator-bound`, summed over the velocity-moment family.**

    Σ_{|α| ≤ ⌊m⌋} ‖Ĉ[a_α]‖_{L²}
      ≤ C(q₀)(1+t)(√2⟨t⟩)^{q₀+1}(Σ_ℓ ⟨ℓ⟩^{q₀+1}Σ_j‖E(ℓ)_j‖)·‖a‖_{X_low} .

**The left-hand order is `0`, not `q₀`.** The left side is `Σ_α sobolevNormQ 0 (Ĉ[a_α])`, i.e.
`xlowNorm P 0` of the family `α ↦ Ĉ[a_α]` — a sum of *bare* `L²` norms, for the reason recorded on
item 25 (the weight difference is inside `commCoeff`). The `q₀` on the right is the order of the
datum family, i.e. the genuine `‖·‖_{X_low}` of `def:P15-Xlow`.

**This item does not depend on blueprint items 8 or 9, contrary to the blueprint's `deps`.** Those
were cited for a `𝒟ₜ`-composed moment family; item 9 (`shearDot_dt_moment`) is not landed
(register `MATH-P15a-moment-leibniz`) and item 8 carries an analytic license
(`MATH-P10-shear-momentderiv`). Neither is needed here: item 25 is stated for `commCoeff q₀ t E w`
with an **arbitrary** coefficient field `w`, so summing it over a family is `Finset.sum_le_sum`
followed by `Finset.mul_sum` — no moment-class closure and no differentiation under the lattice
sum.

Regime: exactly item 25's — `t ≥ 0`, `d ≥ 1`, `q₀` admissible, no horizon and no `ε`.

**Faithfulness: weaker** — the blueprint's item 26 reads "item 25 summed over the **moment
family**, via items 8 and 9". What is landed is the plain `α`-indexed `Finset` sum over
`multiIndexLeDeg d ⌊m⌋` of item 25 applied to an **arbitrary** indexed family `a`. The
moment-class membership of `α ↦ Ĉ[a_α]` is **not** asserted — a consumer that needs it must invoke
`isVelocityMomentFamily_shearDot` and inherit its `hcomm` license (register entry
`MATH-P10-shear-momentderiv`) — and the `𝒟ₜ`-vs-`v^α` Leibniz remainder of blueprint item 9 is
**not landed at all** (register entry `MATH-P15a-moment-leibniz`), so the `𝒟ₜ`-composed form flag
`F1` asks for is not covered. The strength lost is only that: the *estimate* is item 25's, verbatim,
uniformly in `α`. (Item 25's own divergence — the weighted mode sum in place of `‖Φ‖_{W^{q+1,∞}}`,
and the `t`-power — is recorded on item 25, not restated here.) -/
theorem xlowNorm_commCoeff_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hE : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)
    (hw : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (a α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : ∀ α : Fin d → ℕ,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (a α)) ≠ ⊤) :
    xlowNorm P 0 (fun α => mixedCoeffUncurry (commCoeff q0 t E (a α)))
      ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * (∑' l : LatticeVec d, latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) := by
  rw [xlowNorm_def, xlowNorm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ =>
    commCoeff_sobolevNormQ_le P hq0 ht E (a α) hE (hw α) (hwfin α)

/-! ## Item 27 — the applied form, at the background field -/

/-- **`lem:P15a-commutator` at the background field.** Item 25 with the lattice coefficients taken
to be the bare field coefficients `Ê[a₀](t, ·)` of the background potential `W`, whose weighted
mode sum is discharged by `lem:P15-field` Steps 1–3 (`bareFieldCoeff_mode_sum_le`):

    ‖Ĉ[w]‖_{L²} ≤ C(q₀)(1+t)(√2⟨t⟩)^{q₀+1}·(d·C_{N,P_w}·‖a‖_{X_low(P_w)})·‖w‖_{H^{q₀}} .

## The exponent-type question, resolved by a natural-number order

`bareFieldCoeff_mode_sum_le` weights its mode sum by `⟨k⟩^{(N : ℝ)}` with `N : ℕ`, while item 25's
hypothesis needs the *real* exponent `q₀ + 1`. Rather than cast, this statement carries
`N : ℕ` together with `hN : (N : ℝ) = q₀ + 1`, so the two exponents are the same real number by
hypothesis and no coercion is fudged. The cost is disclosed: **this applied form lands only at
integer `q₀ + 1`**, i.e. at integer `q₀`. That is not a restriction in practice — the repository's
canonical admissible choice is `q₀ := d + 1` (`q0Admissible_dPlusOne`), which satisfies `hN` with
`N := d + 2`.

## The side condition, and a correction to the blueprint

The blueprint's sketch asserts that `bareFieldCoeff_mode_sum_le`'s finiteness condition
`d/2 < P_w + γ_W − N` is "free from `q₀ < σ+1` and `hsigma`" at `P_w := σ + 1`, `N := q₀ + 1`.
**It is not.** At those values the condition reads `d/2 < σ + γ_W − q₀`, and `q0Admissible` only
gives `q₀ < σ + 1`, so `σ + γ_W − q₀` can be as small as `γ_W − 1 ≥ 0`; `hsigma` bounds `σ` from
below but not `σ − q₀`. The condition is therefore carried as the explicit hypothesis `hside`,
with `P_w` left free. It is satisfiable with no constraint on `q₀` at all — e.g. `P_w := N + d`
makes it `d/2 < d + γ_W` — and at the blueprint's intended `P_w := σ + 1` it holds whenever
`q₀ < σ + γ_W − d/2`.

## What the constant depends on

`C(q₀)·d·fieldSumConst d ⌊m⌋ N P_w C_W γ_W`, i.e. on `(d, ⌊m⌋, q₀, N, P_w, C_W, γ_W)` and on
nothing else — **not on `ε`, not on `T`**, and the whole `t`-dependence is the displayed
`(1 + t)·(√2⟨t⟩)^{q₀+1}` (which is `≤ 2^{(q₀+1)/2}(1+t)^{q₀+2}`, sharper than the blueprint's
`(1+t)^{q₀+3}`). At the blueprint's `P_w := σ + 1` the list is the blueprint's
`(d, ⌊m⌋, q₀, σ, C_W, γ_W)`.

The factor `d` is the `Fin d`-sum over field components: `bareFieldCoeff_mode_sum_le` is stated one
component at a time, and item 25's hypothesis is on `Σ_j ‖E(ℓ)_j‖`.

`hq` is the landed idiom for `ass:P01-params`'s `m > d/2` at the integer order `⌊m⌋`; see
`bareFieldCoeff_l1_le_xlowNorm`.

**Faithfulness: weaker** — the estimate is `cor:P15-field-appl`(a) "extended to general `N`"
composed with item 25, but the Lean statement is narrower than the source's applied form in three
recorded ways, each explained above: `hN : (N : ℝ) = q₀ + 1` restricts it to **integer** `q₀`
(the source states `lem:P15a-commutator` at every real `q ≥ 0`); `hside`, the finiteness side
condition `d/2 < P_w + γ_W − N`, is carried as an explicit hypothesis with `P_w` free rather than
derived from `q₀ < σ+1` as the blueprint's sketch claims; and `hq : d < 2⌊m⌋` is the landed integer
form of `ass:P01-params`'s `m > d/2`, which does not follow from `LDParameters.hm`. It also inherits
item 25's divergence (the weighted mode sum in place of `‖Φ‖_{W^{q+1,∞}}` and the `t`-power),
recorded there. -/
theorem commCoeff_bound_at_background (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 : ℝ} (hq0 : q0Admissible P q0) {N : ℕ} (hN : (N : ℝ) = q0 + 1)
    {Pw C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hPw : 0 ≤ Pw)
    (hside : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hafin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) (w : MixedCoeffField d d)
    (hw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry w) ≠ ⊤) :
    sobolevNormQ 0 (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) w))
      ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
              * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)))
          * sobolevNormQ q0 (mixedCoeffUncurry w) := by
  classical
  have hq0nn : (0 : ℝ) ≤ q0 := hq0.pos.le
  -- the per-component mode-sum bound of `lem:P15-field` Steps 1--3
  have hmode : ∀ j : Fin d,
      Summable (fun l : LatticeVec d =>
          latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖)
        ∧ ∑' l : LatticeVec d,
            latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖
              ≤ fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
                  * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) := by
    intro j
    obtain ⟨hs, hle⟩ := bareFieldCoeff_mode_sum_le (q := Nat.floor P.m) (N := N) hq hCW hgam
      hPw hside W hW a hvel hreg hL2 hafin t j
    exact ⟨hs, by rw [xlowNorm_def]; exact hle⟩
  -- the `j`-sum: the hypothesis of item 25
  have hexp : ∀ l : LatticeVec d,
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖bareFieldCoeff W (a 0) t l j‖
        = ∑ j : Fin d, latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖ := by
    intro l
    rw [hN, Finset.mul_sum]
  have hE : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖bareFieldCoeff W (a 0) t l j‖ := by
    refine (summable_finsetSum
      (F := fun (j : Fin d) (l : LatticeVec d) =>
        latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖)
      (Finset.univ : Finset (Fin d)) fun j _ => (hmode j).1).congr ?_
    intro l
    exact (hexp l).symm
  -- the `j`-sum of the mode bounds
  have htsum : ∑' l : LatticeVec d,
        latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖bareFieldCoeff W (a 0) t l j‖
      ≤ (d : ℝ) * fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
          * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) := by
    have hswap : ∑' l : LatticeVec d,
          latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖bareFieldCoeff W (a 0) t l j‖
        = ∑ j : Fin d, ∑' l : LatticeVec d,
            latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖ := by
      rw [tsum_congr hexp,
        Summable.tsum_finsetSum (fun j _ => (hmode j).1)]
    rw [hswap]
    calc ∑ j : Fin d, ∑' l : LatticeVec d,
            latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖
        ≤ ∑ _j : Fin d, fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
              * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) :=
          Finset.sum_le_sum fun j _ => (hmode j).2
      _ = (d : ℝ) * fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
              * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- item 25, then monotonicity in the mode-sum factor
  have hmain := commCoeff_sobolevNormQ_le P hq0 ht (bareFieldCoeff W (a 0) t) w hE hw hwfin
  refine le_trans hmain ?_
  have hpre0 : (0 : ℝ) ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1) := by
    have h1 : (0 : ℝ) ≤ commConst q0 := commConst_nonneg hq0nn
    have h2 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ (q0 + 1) :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) _
    have h3 : (0 : ℝ) ≤ 1 + t := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htsum hpre0) (sobolevNormQ_nonneg _ _)

end

end Limit

end LandauDamping
