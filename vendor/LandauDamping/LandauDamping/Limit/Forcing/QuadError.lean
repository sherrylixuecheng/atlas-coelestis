import LandauDamping.Limit.Forcing.QuadConst
import LandauDamping.Gevrey.Nonlinear.SymbolPays

/-!
# P22 moment-cancellation Layer D, part 3 — the three error families of `eq:P08-decomp`, priced

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §6, items D2–D3.)

`Limit.re_coeffPairing_regQuadMoment_decomp` leaves three error families beside the exact
cancellation. §1 of the blueprint's table shows that every one of the five shapes that occur is the
**same** pairing — `⟪𝖡x , 𝖡(Ê ⋆_t μ·y)⟫` at a bounded outer multiplier — with different `x`, `y`,
`μ` substituted, and Layer B priced that pairing once
(`Limit.abs_re_shearMul_pairing_le`). This module performs the five substitutions.

## The slot moves, and why they are free

`𝒮^{in}` carries the mismatch symbol `C(α,γ)(−i)^{|γ|}π_γ` in slot **one**;
`Limit.abs_re_shearMul_pairing_le` needs it in slot **two**, inside `μ`, because it is exactly
`π_γ` that pays for the streaming symbol's growth (`eq:P08-symbol-pays`, and only at `γ ≠ 0`).
`coeffPairing_gevreyMul_symbMul_symm` moves it: the two integrands are equal pointwise, the real
symbol passing through the conjugation untouched and the complex constant arriving **conjugated**,
which fills `eq:P08-Sindef`'s own slot, at the OPPOSITE moment normalization: this repo's
`Limit.sepsMomentTerm` carries `(-i)^{|γ|}` where `eq:P08-vSeps` carries `i^{|β|}`, so the
conjugated constant produced here is `i^{|γ|}` where the display writes
`conj(i^{|β|}) = (−i)^{|β|}` — the same term once the flip is applied on both sides, NOT the
same complex number. No licence is spent.

⚠ The constant is moved **with** the symbol rather than extracted first. Extracting it separately
(item C1) multiplies the pairing by a unimodular complex number, and `|Re(u·z)| ≤ |Re z|` is
**false** for `|u| = 1` — the estimate must never leave the `|Re ·|` shape. Items C1 and C2 remain
separate declarations and are still the statement of where each factor lives; this module's
composite is proved directly for that reason, and `coeffPairing_gevreyMul_const_mul_right` is
recorded beside it so the composition is visible.

## The five rows

| family | `x` | `y` | `μ(k,η)_j` | bound `K` |
|---|---|---|---|---|
| `𝒱_α` | `w_α` | `w_{α−e_j}` | `δ_{j'j}·α_j` | `α_j` |
| `𝒮^{in}`, transport | `a_{α−γ}` | `w_α` | `conj(c_γ)·π_γ·𝒟ₜ` | `C(α,γ)Σ^{(|γ|)}⟨t⟩` |
| `𝒮^{in}`, field | `a_{α−γ}` | `w_{α−e_j}` | `conj(c_γ)·π_γ·δ_{j'j}α_j` | `C(α,γ)Σ^{(|γ|)}α_j` |
| `𝒮^{out}`, transport | `a_α` | `w_{α−γ}` | `c_γ·π_γ·𝒟ₜ` | `C(α,γ)Σ^{(|γ|)}⟨t⟩` |
| `𝒮^{out}`, field | `a_α` | `w_{α−γ−e_j}` | `c_γ·π_γ·δ_{j'j}(α−γ)_j` | `C(α,γ)Σ^{(|γ|)}(α−γ)_j` |

with `c_γ = C(α,γ)(−i)^{|γ|}` and `π_γ = Nonlinear.sepsDerivSymbol ε γ`. The two transport rows are
bounded **only** because `γ ≠ 0`; at `γ = 0` the bound is false, the left side growing like
`⟨k,η⟩` — and the `γ = 0` row is exactly the one the cancellation eats.

## Interval and regime

Every `d`, `P`, `ε > 0`, potential with `ass:P08-W` at `γ_W ≥ 1`, real `t`, and every `α` with
`|α| ≤ ⌊P.m⌋₊`. The right-hand sides are all at `⟨t⟩²` — the transport rows carry `⟨t⟩` from
`eq:P08-symbol-pays` times `lem:P08-T0`'s own `⟨t⟩`, and the field rows are padded by `⟨t⟩ ≤ ⟨t⟩²`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-V`, `eq:P08-Sin`, `eq:P08-Sout`
and `eq:P08-step3err`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The slot moves -/

/-- **A scalar constant factors out of the second slot, unconjugated.** The twin of
`Limit.coeffPairing_gevreyMul_const_mul_left`, recorded so that the composite
`coeffPairing_gevreyMul_symbMul_symm` below is visibly `C1 ∘ C2 ∘ this⁻¹`. No licence. -/
theorem coeffPairing_gevreyMul_const_mul_right (P : LDParameters d) (t r : ℝ) (c : ℂ)
    (x y : MixedCoeffField d d) :
    coeffPairing x (gevreyMul P t r (fun k η => c * y k η))
      = c * coeffPairing x (gevreyMul P t r y) := by
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (starRingEnd ℂ) (x k η) * gevreyMul P t r (fun k η => c * y k η) k η
        = c * ((starRingEnd ℂ) (x k η) * gevreyMul P t r y k η) := by
    intro k η
    simp only [gevreyMul, weightMulCoeff_apply]
    ring
  rw [coeffPairing_apply, coeffPairing_apply]
  have hint : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (x k η) * gevreyMul P t r (fun k η => c * y k η) k η)
        = c * ∫ η : EuclideanSpace ℝ (Fin d),
            (starRingEnd ℂ) (x k η) * gevreyMul P t r y k η := by
    intro k
    have h1 : (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (x k η) * gevreyMul P t r (fun k η => c * y k η) k η)
        = ∫ η : EuclideanSpace ℝ (Fin d),
            c * ((starRingEnd ℂ) (x k η) * gevreyMul P t r y k η) :=
      integral_congr_ae (Filter.Eventually.of_forall fun η => hpt k η)
    rw [h1]
    exact integral_const_mul c _
  simp only [hint]
  exact tsum_mul_left

/-- **A complex constant times a real symbol changes slots, the constant arriving conjugated:**

    ⟪𝖶_r(c·Ψ·x) , 𝖶_r y⟫ = ⟪𝖶_r x , 𝖶_r(conj(c)·Ψ·y)⟫   for real-valued `Ψ`.

The composite of `Limit.coeffPairing_gevreyMul_const_mul_left` (which conjugates),
`Limit.coeffPairing_gevreyMul_realMul_symm` (which does not) and
`coeffPairing_gevreyMul_const_mul_right`, proved directly because the two integrands are **equal
pointwise**: `Ψ` and the Gevrey–Sobolev weight are real, so neither is seen by the conjugation, and
`conj(c·Ψ·x)·y = conj(x)·(conj(c)·Ψ·y)`. **No licence, no `MemLp`.**

⚠ This is the move `𝒮^{in}` needs, and it must be done in **one** step. Extracting the constant on
its own leaves the pairing multiplied by a unimodular complex number, and `|Re(u·z)| ≤ |Re z|` is
false for `|u| = 1`; the estimate would then have to leave the `|Re ·|` shape, which
`Limit.abs_re_shearMul_pairing_le` is stated in. `conj((−i)^{|γ|}) = i^{|γ|}` fills
`eq:P08-Sindef`'s own slot, at the OPPOSITE moment normalization: this repo's
`Limit.sepsMomentTerm` carries `(-i)^{|γ|}` where `eq:P08-vSeps` carries `i^{|β|}`, so the
conjugated constant produced here is `i^{|γ|}` where the display writes
`conj(i^{|β|}) = (−i)^{|β|}` — the same term once the flip is applied on both sides, NOT the
same complex number.

Faithfulness: exact (helper). -/
theorem coeffPairing_gevreyMul_symbMul_symm (P : LDParameters d) (t r : ℝ) (c : ℂ)
    (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (x y : MixedCoeffField d d) :
    coeffPairing (gevreyMul P t r (fun k η => c * ((Ψ k η : ℝ) : ℂ) * x k η))
        (gevreyMul P t r y)
      = coeffPairing (gevreyMul P t r x)
          (gevreyMul P t r (fun k η => (starRingEnd ℂ) c * ((Ψ k η : ℝ) : ℂ) * y k η)) := by
  rw [coeffPairing_apply, coeffPairing_apply]
  refine tsum_congr fun k => integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [gevreyMul, weightMulCoeff_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **A constant times a real symbol slides into `Limit.shearMulCoeff`'s multiplier slot.**

    c·Ψ·(Ê ⋆_t μ·y) = Ê ⋆_t (c·Ψ·μ)·y .

The complex twin of `Limit.weightMulCoeff_shearMulCoeff`, and the reason item B1 evaluates `μ` at
the **outer** frequency: `eq:P08-Sindef`/`eq:P08-Soutdef` put `π_γ` there, and it has to reach
`μ` for `eq:P08-symbol-pays` to be spendable. `tsum_mul_left` is unconditional. -/
theorem constSymbMul_shearMulCoeff (c : ℂ) (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (y : MixedCoeffField d d) :
    (fun k η => c * ((Ψ k η : ℝ) : ℂ) * shearMulCoeff t E μ y k η)
      = shearMulCoeff t E (fun k η j => c * ((Ψ k η : ℝ) : ℂ) * μ k η j) y := by
  funext k η
  rw [shearMulCoeff_apply, shearMulCoeff_apply, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `Limit.sepsMomentTerm` as a constant times a real symbol times the datum — the shape the two
slot moves consume. -/
theorem sepsMomentTerm_eq_constSymbMul (ε : ℝ) (α γ : Fin d → ℕ) (c : MixedCoeffField d d) :
    sepsMomentTerm ε α γ c
      = fun k η => (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j))
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * c k η := by
  funext k η
  rw [sepsMomentTerm]

/-! ## The multiplier bounds -/

/-- The streaming symbol is bounded by the **shifted** frequency's Euclidean norm — one coordinate
of `η − t·k`, and `‖·‖` dominates a coordinate. This is the form `eq:P08-symbol-pays` consumes. -/
theorem norm_dtSymbol_le_shift (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    ‖Nonlinear.dtSymbol t k η j‖ ≤ ‖η - t • latticeToEuclidean k‖ := by
  rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hsq : ‖(η - t • latticeToEuclidean k) j‖ ^ 2
      ≤ ∑ m : Fin d, ‖(η - t • latticeToEuclidean k) m‖ ^ 2 :=
    Finset.single_le_sum (f := fun m : Fin d => ‖(η - t • latticeToEuclidean k) m‖ ^ 2)
      (fun m _ => sq_nonneg _) (Finset.mem_univ j)
  have hnorm : ‖η - t • latticeToEuclidean k‖ ^ 2
      = ∑ m : Fin d, ‖(η - t • latticeToEuclidean k) m‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have h1 : |(η - t • latticeToEuclidean k) j| ^ 2 ≤ ‖η - t • latticeToEuclidean k‖ ^ 2 := by
    rw [hnorm]
    simpa [Real.norm_eq_abs] using hsq
  nlinarith [abs_nonneg ((η - t • latticeToEuclidean k) j), norm_nonneg
    (η - t • latticeToEuclidean k), h1]

/-- **`eq:P08-symbol-pays` at the transport rows.** For `γ ≠ 0` the mismatch symbol pays for the
streaming symbol's growth exactly:

    ‖c·π_γ(k,η)·𝒟ₜ(k,η)_j‖ ≤ ‖c‖·Σ^{(|γ|)}·⟨t⟩ .

At `γ = 0` this is **false** — the left side grows like `⟨k,η⟩` — which is why the `γ = 0` row is
the one the exact cancellation must eat. -/
theorem norm_symbMul_dtSymbol_le (c : ℂ) {ε : ℝ} (hε : 0 < ε) {γ : Fin d → ℕ} (hγ : γ ≠ 0)
    (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j‖
      ≤ ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * jbr t) := by
  have hpays := Nonlinear.abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le
    (d := d) γ hγ hε t k η
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Nonlinear.sepsDerivSymbol_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  refine le_trans (mul_le_mul_of_nonneg_left (norm_dtSymbol_le_shift t k η j) (abs_nonneg _)) ?_
  exact hpays

/-- **The field rows' multiplier bound.** `π_γ` is bounded by `Σ^{(|γ|)}` with no gain spent
(`eq:P08-sigma-deriv` at order `0`), and the drop coefficient is the constant `β j`. -/
theorem norm_symbMul_drop_le (c : ℂ) {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ)
    (β : Fin d → ℕ) (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j' : Fin d) :
    ‖c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
        * (if j' = j then (β j : ℂ) else 0)‖
      ≤ ‖c‖ * (GaussianSymbol.SigmaConst d (∑ i, γ i) * (β j : ℝ)) := by
  have hsym := GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one (d := d) γ hε k η
  have hdrop : ‖(if j' = j then (β j : ℂ) else 0)‖ ≤ (β j : ℝ) := by
    by_cases h : j' = j
    · simp [h]
    · simp [h]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Nonlinear.sepsDerivSymbol_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  exact mul_le_mul hsym hdrop (norm_nonneg _)
    (GaussianSymbol.SigmaConst_nonneg d _)

/-- The constant `C(α,γ)(−i)^{|γ|}` has norm `C(α,γ)`. -/
theorem norm_sepsMomentConst (α γ : Fin d → ℕ) :
    ‖((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)‖
      = ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := by
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_natCast]

/-- Its conjugate has the same norm — `conj((−i)^n) = i^n`, which fills `eq:P08-Sindef`'s own
slot at this repo's opposite moment normalization (see the module docstring). -/
theorem norm_conj_sepsMomentConst (α γ : Fin d → ℕ) :
    ‖(starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j))‖
      = ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := by
  rw [RCLike.norm_conj]
  exact norm_sepsMomentConst α γ

/-! ## The descent of a single moment to `𝖤(t)` -/

/-- A single member of the data family is below the energy functional: `𝖤` is a finite sum of
nonnegative `gevreyNormB`s. -/
theorem gevreyNormB_le_enerFun (P : LDParameters d) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) {β : Fin d → ℕ}
    (hβ : β ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    gevreyNormB P t (mixedCoeffUncurry (a β))
      ≤ EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t :=
  Finset.single_le_sum
    (f := fun β : Fin d → ℕ => gevreyNormB P t (mixedCoeffUncurry (a β)))
    (fun _ _ => gevreyNormB_nonneg P t _) hβ

-- The two admissibility facts the mismatch families need are both landed:
-- `Limit.mem_multiIndexLeDeg_sub_single` (`Limit/CauchyRepair/UniqData.lean`) for the unit drop
-- and `Nonlinear.mem_multiIndexLeDeg_sub` (`Gevrey/Nonlinear/Main/Data.lean`) for a general
-- multi-index. Neither is restated here.


/-! ## The licence bundle of the three estimates -/

/-- **`Limit.abs_re_shearMul_pairing_le`'s `habs` slot at one shape**, named so that the bundle
below can carry one line per family instead of eight. -/
def ShearPairAbs (P : LDParameters d) (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (x y : MixedCoeffField d d) : Prop :=
  Summable fun k : LatticeVec d =>
    ‖∫ η : EuclideanSpace ℝ (Fin d),
      (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) x k η)
        * gevreyMul P t (P.sigma + 1) (shearMulCoeff t E μ y) k η‖

/-- **The analytic licences of `eq:P08-V`, `eq:P08-Sin` and `eq:P08-Sout`** (the *estimate* half of
GATE P22-D; the *identity* half is `Limit.RegQuadLicence`).

Three standing clauses — fibrewise measurability of the data family, finiteness of its weighted
squares, and square-summability of the weighted density off the zero mode — plus one `habs` per
row of the blueprint's five-row table. All of them are the class of assumption the source's
`ass:P08-S`/`ass:P08-R` supply silently, and each is *false* to omit rather than vacuous, because
`Limit.coeffPairing` is Mathlib's junk value `0` off the absolutely-summable set.

The `hfin`/`hmeas` clauses are stated at the **data** family `a` only: the smoothed family
`Limit.sepsMoment ε a` inherits both, by `Limit.weightedCoeffSq_gevreyMul_sepsMoment_ne_top` and
`Limit.aestronglyMeasurable_sepsMoment_fibre`. -/
structure QuadEstLicence (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : Prop where
  /-- Fibrewise measurability of the data family. -/
  hmeas : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
    AEStronglyMeasurable (a β k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Finiteness of the data family's weighted squares on the truncated range. -/
  hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (a β)) ≠ ⊤
  /-- `ass:P08-R`'s square-summability, at the regularized density. -/
  hrho : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
    densityWeighted P (Jeps ε (a 0)) t l.1 ^ 2
  /-- Finiteness of the data family's weighted squares at the **dissipation** order. -/
  hfinD : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
      (mixedCoeffUncurry (a β)) ≠ ⊤
  /-- `habs` at the commutator row — P21's own slot, at the **smoothed** family. -/
  habsC : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α) k η)
          * commCoeffW (symbolB P t) t (bareFieldCoeff W (Jeps ε (a 0)) t)
              (sepsMoment ε a α) k η‖
  /-- `habs` at the `𝒱` row. -/
  habsV : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
    ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun _ _ j' => if j' = j then (α j : ℂ) else 0)
      (sepsMoment ε a α) (sepsMoment ε a (α - Pi.single j 1))
  /-- `habs` at the `𝒮^{in}` transport row. -/
  habsIt : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α,
    ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun k η j => (starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
            * (-Complex.I) ^ (∑ i, γ i))
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j)
      (a (α - γ)) (sepsMoment ε a α)
  /-- `habs` at the `𝒮^{in}` field rows. -/
  habsId : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α, ∀ j : Fin d,
    ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun k η j' => (starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
            * (-Complex.I) ^ (∑ i, γ i))
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
          * (if j' = j then (α j : ℂ) else 0))
      (a (α - γ)) (sepsMoment ε a (α - Pi.single j 1))
  /-- `habs` at the `𝒮^{out}` transport row. -/
  habsOt : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α,
    ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun k η j => (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i))
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j)
      (a α) (sepsMoment ε a (α - γ))
  /-- `habs` at the `𝒮^{out}` field rows. -/
  habsOd : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α, ∀ j : Fin d,
    ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun k η j' => (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i))
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
          * (if j' = j then ((α - γ) j : ℂ) else 0))
      (a α) (sepsMoment ε a (α - γ - Pi.single j 1))
  /-- The `1 + d` Leibniz split of the `𝒮^{in}` transport slot, inside the pairing. -/
  hspIt : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α,
    PairingSplit (gevreyMul P t (P.sigma + 1) (a (α - γ)))
      (gevreyMul P t (P.sigma + 1)
        (shearMulCoeff t (fieldCoeff ε W (a 0) t)
          (fun k η j => (starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
                * (-Complex.I) ^ (∑ i, γ i))
              * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j)
          (sepsMoment ε a α)))
  /-- The `𝒮^{in}` drop slots. -/
  hspId : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α, ∀ j : Fin d,
    PairingSplit (gevreyMul P t (P.sigma + 1) (a (α - γ)))
      (gevreyMul P t (P.sigma + 1)
        (shearMulCoeff t (fieldCoeff ε W (a 0) t)
          (fun k η j' => (starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ)
                * (-Complex.I) ^ (∑ i, γ i))
              * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
              * (if j' = j then (α j : ℂ) else 0))
          (sepsMoment ε a (α - Pi.single j 1))))
  /-- The `𝒮^{out}` transport slot. -/
  hspOt : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α,
    PairingSplit (gevreyMul P t (P.sigma + 1) (a α))
      (gevreyMul P t (P.sigma + 1)
        (shearMulCoeff t (fieldCoeff ε W (a 0) t)
          (fun k η j => (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i))
              * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * Nonlinear.dtSymbol t k η j)
          (sepsMoment ε a (α - γ))))
  /-- The `𝒮^{out}` drop slots. -/
  hspOd : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α, ∀ j : Fin d,
    PairingSplit (gevreyMul P t (P.sigma + 1) (a α))
      (gevreyMul P t (P.sigma + 1)
        (shearMulCoeff t (fieldCoeff ε W (a 0) t)
          (fun k η j' => (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i))
              * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
              * (if j' = j then ((α - γ) j : ℂ) else 0))
          (sepsMoment ε a (α - γ - Pi.single j 1))))

/-! ## The two descent facts every row ends in -/

/-- Every smoothed moment on the truncated range is below `Γ_m·𝖤(t)`. Item A6, with its two side
conditions supplied from the bundle. -/
theorem gevreyNormB_sepsMoment_le_of_licence (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL : QuadEstLicence P ε W t a) {β : Fin d → ℕ}
    (hβ : β ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε a β))
      ≤ Nonlinear.GammaConst d (Nat.floor P.m)
        * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t :=
  gevreyNormB_sepsMoment_le P hε t hβ a hL.hmeas hL.hfin

/-- The weighted square of a smoothed moment is finite. Item A5 from the bundle. -/
theorem weightedCoeffSq_sepsMoment_ne_top_of_licence (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL : QuadEstLicence P ε W t a) {β : Fin d → ℕ}
    (hβ : β ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (sepsMoment ε a β)) ≠ ⊤ :=
  weightedCoeffSq_gevreyMul_sepsMoment_ne_top P hε t (P.sigma + 1) hβ a hL.hmeas hL.hfin

/-- Fibrewise measurability of a smoothed moment, from the bundle. -/
theorem aestronglyMeasurable_sepsMoment_of_licence (P : LDParameters d) {ε : ℝ}
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL : QuadEstLicence P ε W t a) (β : Fin d → ℕ) (k : LatticeVec d) :
    AEStronglyMeasurable (sepsMoment ε a β k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_sepsMoment_fibre ε a β k fun β' => hL.hmeas β' k

/-- `⟨t⟩ ≤ ⟨t⟩²`, the one padding the field rows spend. -/
theorem jbr_le_jbr_sq (t : ℝ) : jbr t ≤ jbr t ^ (2 : ℝ) := by
  calc jbr t = jbr t ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ jbr t ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_jbr t) (by norm_num)


/-! ## The arithmetic shape every row ends in -/

/-- **The one product comparison all five rows need.** `lem:P08-T0` delivers
`A·S·L·S_q·⟨t⟩·𝖱·n₁·n₂` and `eq:P08-step3err` wants `A·S·L·S_q·⟨t⟩²·𝖱·G·G`; the two differ in the
time power and in the two norm factors, each of which is dominated by `G`. Pure real arithmetic,
isolated so that the five rows do not each carry an eight-factor `nlinarith`. -/
theorem mul_seven_le_of_le {A S L Sq T1 T2 R n1 n2 G : ℝ}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hL : 0 ≤ L) (hSq : 0 ≤ Sq) (hT1 : 0 ≤ T1)
    (hR : 0 ≤ R) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hT : T1 ≤ T2) (h1 : n1 ≤ G) (h2 : n2 ≤ G) :
    A * S * L * Sq * T1 * R * n1 * n2 ≤ A * S * L * Sq * T2 * R * G * G := by
  have hG : 0 ≤ G := le_trans hn1 h1
  have hbase : 0 ≤ A * S * L * Sq := by positivity
  have e1 : A * S * L * Sq * T1 * R * n1 * n2 = (A * S * L * Sq) * (T1 * R * n1 * n2) := by ring
  have e2 : A * S * L * Sq * T2 * R * G * G = (A * S * L * Sq) * (T2 * R * G * G) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hbase
  have h3 : T1 * R ≤ T2 * R := mul_le_mul_of_nonneg_right hT hR
  have h4 : n1 * n2 ≤ G * G := mul_le_mul h1 h2 hn2 hG
  have h5 : (0 : ℝ) ≤ T1 * R := mul_nonneg hT1 hR
  have h6 : (0 : ℝ) ≤ n1 * n2 := mul_nonneg hn1 hn2
  calc T1 * R * n1 * n2 = (T1 * R) * (n1 * n2) := by ring
    _ ≤ (T2 * R) * (G * G) := mul_le_mul h3 h4 h6 (le_trans h5 h3)
    _ = T2 * R * G * G := by ring

/-! ## Item D2, row 1 — `eq:P08-V` -/

/-- **`eq:P08-V` on the coefficient carrier:**

    |Re Σ_j ⟪𝖡 w_α , 𝖡 (momentDropTerm …)⟫|
      ≤ |α|·P_reg·L_W·S_q·⟨t⟩²·𝖱(t)·(Γ_m𝖤(t))² .

One application of `Limit.abs_re_shearMul_pairing_le` per `j`, at the constant multiplier
`δ_{j'j}·α_j` (bound `α_j`), followed by item A6 on both norm factors and the padding
`⟨t⟩ ≤ ⟨t⟩²` — the `𝒱` row carries no streaming symbol, so it has only one power of `⟨t⟩` of its
own.

Regime: every `d`, `P`, `ε > 0`, potential with `ass:P08-W` at `γ_W ≥ 1`, real `t`, `|α| ≤ ⌊m⌋₊`.

Faithfulness: exact relative to `Limit.abs_re_shearMul_pairing_le` — the source's `eq:P08-V` with
`eq:P08-M`'s `P` spelled as three factors and with `Limit.dtMoment`'s `+` sign convention (see
`Limit/Forcing/QuadDecomp.lean`). -/
theorem abs_re_pairing_V_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hLic : QuadEstLicence P ε W t a)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    |∑ j : Fin d, (coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
          (gevreyMul P t (P.sigma + 1)
            (momentDropTerm t (fieldCoeff ε W (a 0) t) (sepsMoment ε a) α j))).re|
      ≤ (∑ j : Fin d, (α j : ℝ)) * shearPieceConst P * latticeFieldConst d C_W gamma
          * Nonlinear.Sq d * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t)
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t) := by
  classical
  set G : ℝ := Nonlinear.GammaConst d (Nat.floor P.m)
    * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t with hG
  set C : ℝ := shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
    * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t * G * G with hC
  have hSnn : (0 : ℝ) ≤ shearPieceConst P := shearPieceConst_nonneg P
  have hLnn : (0 : ℝ) ≤ latticeFieldConst d C_W gamma := latticeFieldConst_nonneg d hCW
  have hSqnn : (0 : ℝ) ≤ Nonlinear.Sq d := (Nonlinear.Sq_pos d).le
  have hRnn : (0 : ℝ) ≤ traceRof P (fun _ => Jeps ε (a 0)) t :=
    traceRof_nonneg P (fun _ => Jeps ε (a 0)) t
  have hj : ∀ j : Fin d,
      |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
          (gevreyMul P t (P.sigma + 1)
            (momentDropTerm t (fieldCoeff ε W (a 0) t) (sepsMoment ε a) α j))).re|
        ≤ (α j : ℝ) * C := by
    intro j
    have hαj : α - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
      mem_multiIndexLeDeg_sub_single hα j
    have hB5 := abs_re_shearMul_pairing_le P hCW hgam W hW t (Jeps ε (a 0))
      (K := (α j : ℝ)) (Nat.cast_nonneg _)
      (fun _ _ j' => if j' = j then (α j : ℂ) else 0)
      (fun k η j' => norm_momentDropMul_le α j k η j')
      (sepsMoment ε a α) (sepsMoment ε a (α - Pi.single j 1))
      hLic.hrho
      (aestronglyMeasurable_sepsMoment_of_licence P W t a hLic α)
      (aestronglyMeasurable_sepsMoment_of_licence P W t a hLic (α - Pi.single j 1))
      (hLic.habsV α hα j)
      (weightedCoeffSq_sepsMoment_ne_top_of_licence P hε W t a hLic hα)
      (weightedCoeffSq_sepsMoment_ne_top_of_licence P hε W t a hLic hαj)
    refine le_trans hB5 ?_
    have hn1 := gevreyNormB_sepsMoment_le_of_licence P hε W t a hLic hα
    have hn2 := gevreyNormB_sepsMoment_le_of_licence P hε W t a hLic hαj
    have hstep := mul_seven_le_of_le (A := (α j : ℝ))
      (S := shearPieceConst P) (L := latticeFieldConst d C_W gamma) (Sq := Nonlinear.Sq d)
      (T1 := jbr t) (T2 := jbr t ^ (2 : ℝ))
      (R := traceRof P (fun _ => Jeps ε (a 0)) t)
      (n1 := gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε a α)))
      (n2 := gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε a (α - Pi.single j 1))))
      (G := G)
      (Nat.cast_nonneg _) hSnn hLnn hSqnn (jbr_pos t).le hRnn
      (gevreyNormB_nonneg P t _) (gevreyNormB_nonneg P t _)
      (jbr_le_jbr_sq t) hn1 hn2
    refine le_trans hstep (le_of_eq ?_)
    rw [hC]
    ring
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ j : Fin d, |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
          (gevreyMul P t (P.sigma + 1)
            (momentDropTerm t (fieldCoeff ε W (a 0) t) (sepsMoment ε a) α j))).re|
      ≤ ∑ j : Fin d, (α j : ℝ) * C := Finset.sum_le_sum fun j _ => hj j
    _ = (∑ j : Fin d, (α j : ℝ)) * C := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hC]; ring

end

end Limit

end LandauDamping
