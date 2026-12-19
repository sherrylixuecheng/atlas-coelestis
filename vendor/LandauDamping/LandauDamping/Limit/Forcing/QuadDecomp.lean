import LandauDamping.Limit.Forcing.PairingSplit
import LandauDamping.Limit.Forcing.Commutator
import LandauDamping.Limit.Profile.QuadMoment
import LandauDamping.Limit.Smoothing.Term

/-!
# P22 moment-cancellation Layer C — `prop:P08-decomp` on the coefficient carrier

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §5, items C3–C9; items C1–C2 are
in `Limit/Forcing/PairingSplit.lean`.)

This module proves the identity that closes `MATH-P22-moment-cancellation`:

    ⟪𝖡 a_α , 𝖡 (v^α S_ε(𝓕·𝒟ₜ S_ε a)) ⟫.re
      = ⟪𝖡 w_α , Ĉ_B[w_α]⟫.re                                     ( 𝒞_α, P21's Bβ5 )
      + Σ_j ⟪𝖡 w_α , 𝖡 (momentDropTerm …) ⟫.re                    ( 𝒱_α )
      − Σ_{0≠γ≤α} ⟪𝖡 (sepsMomentTerm ε α γ a_{α−γ}) , 𝖡 (Sh'_α) ⟫.re   ( 𝒮^{in}_α )
      + Σ_{0≠γ≤α} ⟪𝖡 a_α , 𝖡 (sepsMomentTerm ε α γ (Sh'_{α−γ})) ⟫.re   ( 𝒮^{out}_α )

with `w = sepsMoment ε a` and `Sh' β = shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t w β)`.

## The correction this layer makes to the register entry's framing

`MATH-P22-moment-cancellation` says the exact cancellation "does not apply at `α ≠ 0`". P21's
`Limit.re_inner_symbolB_shear_eq_re_inner_comm` is stated at an **arbitrary** coefficient field and
an arbitrary real weight — there is no multi-index in it at all — so it does apply at every `α`.
What it does not apply to is `g := a α`. It applies at `g := sepsMoment ε a α`, and the difference
between those two instantiations is *exactly* the source's own three error families. So the missing
content was never a new cancellation; it is `prop:P08-decomp`, five rewriting steps.

## The five steps, in order

1. **Outer `S_ε` off the velocity weight** (`eq:P08-vSeps`): `regQuadMoment_eq_Seps_add`, the
   landed `sepsMoment_eq_finsetSum_term` split at `γ = 0`.
2. **`S_ε` to the first slot** (self-adjointness; `σ_ε` is real):
   `coeffPairing_gevreyMul_realMul_symm`, at zero analytic cost.
3. **Restore the weight inside `S_ε`** (`eq:P08-vSeps-comm`): `Seps_eq_sepsMoment_sub`, the *same*
   split at the data family.
4. **Leibniz** (`eq:P08-leibniz`): `shearDot_dtMoment_eq`, pushed through `shearDot`'s lattice sum.
5. **The cancellation** (`lem:P08-drift`, clause (i)'s content — the REAL-PART form, not
   clause (ii)'s `= 0` for real-valued `u`): Bβ5 at `g := w_α`, reached through Layer B's
   `shearMulCoeff_dtSymbol_eq_shearDot_dtMul`.

⚠ **The sign of step 4 was recomputed from `Limit.dtMoment_apply`, not transcribed.** The landed
definition carries `+ (α j)·c_{α−e_j}`, while `eq:P08-leibniz` writes `− γ_j 𝓕_{ε,j} v^{γ−e_j} h`;
the two are the same statement read in opposite directions (`v^γ(Lh)` versus `L(v^γ h)`), and this
module states the repo's convention. `momentDropTerm` therefore enters with a `+`.

## Interval and regime

Every `d`, every `P`, every `ε` (see below), every potential `W`, every real base time `t`, and
every multi-index in `multiIndexLeDeg d ⌊P.m⌋₊`. The identity is algebra on the *definitions*
`sepsMoment` / `dtMoment` / `regQuadMoment`; it never calls
`Limit.iteratedCoordDerivX_regQuad` or `isVelocityMomentFamily_regQuadMoment`, so
`MATH-P10-shear-momentderiv`'s term-by-term differentiation licence does **not** enter. If a proof
here reaches for `IsVelocityMomentFamily`, it has taken a wrong turn.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `prop:P08-decomp` (`eq:P08-decomp`),
`lem:P08-vSeps` (`eq:P08-vSeps`, `eq:P08-vSeps-comm`) and `lem:P08-leibniz` (`eq:P08-leibniz`).

## Disclosed deviations from the blueprint

* **`0 < ε` is not a hypothesis of C8 or C9.** The blueprint prints it; the decomposition never
  uses it (it is algebra on the definitions, and the only place `0 < ε` is ever spent is inside a
  symbol bound, which is Layer A's and Layer D's business). Carrying it would make the statement
  strictly weaker, so it is dropped.
* **`RegQuadLicence` carries five fields, not the blueprint's seven.** `habsQ` and `hfinQ` are
  Layer B's `habs` and the two `≠ ⊤` slots of `abs_re_shearMul_pairing_le`; they are consumed only
  where those *estimates* are invoked, which is Layer D, and the blueprint's own item D4 already
  prints them as flat hypotheses there. Bundling them here would also make item C9 — the
  non-vacuity witness for the *identity* — discharge claims that have nothing to do with the
  identity. The seam is "licences of the identity" versus "licences of the estimate".
* Items C1 and C2, and the `Finset`-splitting infrastructure the three splits consume, live in
  `Limit/Forcing/PairingSplit.lean` rather than here: this file would otherwise be over
  `AGENTS.md`'s ~800-line cap, and slot algebra is a different idea from the decomposition.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## `S_ε` as a real Fourier multiplier -/

/-- `FieldTrace.Seps` **is** multiplication by the real symbol `σ_ε`, definitionally. This is what
makes `prop:P08-decomp`'s Step 2 an instance of `coeffPairing_gevreyMul_realMul_symm`. -/
theorem Seps_eq_weightMulCoeff (ε : ℝ) (c : MixedCoeffField d d) :
    Seps ε c = weightMulCoeff (sepsSymbol ε) c := rfl

/-! ## Item C3 — `eq:P08-vSeps-comm` -/

/-- **`eq:P08-vSeps-comm`: the weight can be restored inside `S_ε` at the price of the `γ ≠ 0`
summands.**

    S_ε b_α = v^α S_ε b − Σ_{0 ≠ γ ≤ α} C(α,γ)(−i)^{|γ|}(∂_η^γ σ_ε) b_{α−γ} .

`Finset.add_sum_erase` at `γ = 0 ∈ Finset.Iic α` on the `rfl`-level
`Limit.sepsMoment_eq_finsetSum_term`, then `Limit.sepsMomentTerm_zero` and `α − 0 = α`. Purely
finite; no analysis, no `ε`-positivity.

Regime: every `ε`, every family `b`, every `α`, every `d`. Faithfulness: exact. -/
theorem Seps_eq_sepsMoment_sub (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    Seps ε (b α)
      = fun k η => sepsMoment ε b α k η
          - ∑ γ ∈ (Finset.Iic α).erase 0, sepsMomentTerm ε α γ (b (α - γ)) k η := by
  classical
  have h0mem : (0 : Fin d → ℕ) ∈ Finset.Iic α := by
    rw [Finset.mem_Iic]
    intro j
    exact Nat.zero_le _
  have hsub0 : α - (0 : Fin d → ℕ) = α := by
    funext j
    simp
  funext k η
  have hsplit : sepsMomentTerm ε α 0 (b (α - 0)) k η
        + ∑ γ ∈ (Finset.Iic α).erase 0, sepsMomentTerm ε α γ (b (α - γ)) k η
      = ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k η :=
    Finset.add_sum_erase (Finset.Iic α) (fun γ => sepsMomentTerm ε α γ (b (α - γ)) k η) h0mem
  have hzero : sepsMomentTerm ε α 0 (b (α - 0)) k η = Seps ε (b α) k η := by
    rw [hsub0, sepsMomentTerm_zero]
  rw [hzero] at hsplit
  have hms : sepsMoment ε b α k η
      = ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k η :=
    congrFun (congrFun (sepsMoment_eq_finsetSum_term ε b α) k) η
  rw [hms]
  linear_combination hsplit

/-! ## Item C4 — `eq:P08-vSeps` -/

/-- **`eq:P08-vSeps`, rearranged: the velocity moment of `S_ε b` is `S_ε` of the weight plus the
mismatch sum.** `Seps_eq_sepsMoment_sub` moved across the equality.

Faithfulness: exact. -/
theorem sepsMoment_eq_Seps_add (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    sepsMoment ε b α
      = fun k η => Seps ε (b α) k η
          + ∑ γ ∈ (Finset.Iic α).erase 0, sepsMomentTerm ε α γ (b (α - γ)) k η := by
  have h := Seps_eq_sepsMoment_sub ε b α
  funext k η
  have hk := congrFun (congrFun h k) η
  linear_combination -hk

/-! ## Item C5 — `prop:P08-decomp` Step 1 -/

/-- **`prop:P08-decomp` Step 1: the outer `S_ε` comes off the velocity weight.**

    v^α S_ε(𝓕·𝒟ₜ S_ε b) = S_ε(Sh'_α) + Σ_{0 ≠ γ ≤ α} C(α,γ)(−i)^{|γ|}(∂_η^γσ_ε)·Sh'_{α−γ} ,

`Sh'_β = shearDot t 𝓕 (dtMoment t (S_ε b) β)`. This is `sepsMoment_eq_Seps_add` at the family
`Sh'`, because `Limit.regQuadMoment` is *literally* `sepsMoment ε` of that family.

Faithfulness: exact. -/
theorem regQuadMoment_eq_Seps_add (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    regQuadMoment ε W t b α
      = fun k η =>
          Seps ε (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) α)) k η
          + ∑ γ ∈ (Finset.Iic α).erase 0,
              sepsMomentTerm ε α γ
                (shearDot t (fieldCoeff ε W (b 0) t)
                  (dtMoment t (sepsMoment ε b) (α - γ))) k η :=
  sepsMoment_eq_Seps_add ε
    (fun β => shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)) α

/-! ## Item C6 — `eq:P08-leibniz` through the lattice sum -/

/-- **The `j`-th drop term of the moment Leibniz rule**, as a coefficient field:

    momentDropTerm t Ê c β j = Ê ⋆_t (β_j·δ_{·j})·c_{β − e_j} .

⚠ **The sign is `+`, recomputed from `Limit.dtMoment_apply` rather than transcribed.** The landed
`Limit.dtMoment` carries `+ (β j)·c_{β − e_j}`, while `eq:P08-leibniz` carries
`− γ_j 𝓕_{ε,j} v^{γ−e_j} h`; the two conventions differ by which side the transport operator is
moved to, and this definition states the repo's.

The multiplier `fun _ _ j' => if j' = j then (β j : ℂ) else 0` is constant in `(k, η)`, so
`Limit.shearMulCoeff`'s outer-frequency convention is vacuous here and the bound `‖μ‖ ≤ β j` that
Layer D spends is exact.

Faithfulness: exact relative to `Limit.dtMoment` (definition). -/
def momentDropTerm (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ) (j : Fin d) : MixedCoeffField d d :=
  shearMulCoeff t E (fun _ _ j' => if j' = j then (β j : ℂ) else 0) (c (β - Pi.single j 1))

theorem momentDropTerm_apply (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ) (j : Fin d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    momentDropTerm t E c β j k η
      = ∑' l : LatticeVec d,
          E l j * (β j : ℂ) * c (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l) := by
  classical
  rw [momentDropTerm, shearMulCoeff_apply]
  refine tsum_congr fun l => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **`eq:P08-leibniz` pushed through `shearDot`'s lattice sum.**

    Sh'_β(k,η) = (Ê ⋆_t 𝒟ₜ-symbol·c_β)(k,η) + Σ_j momentDropTerm t Ê c β j (k,η) .

Three moves: `dtMoment_apply` inside `shearDot_apply`; `Nonlinear.dtSymbol_shift` to read the
streaming symbol at the **outer** frequency (which is what makes the first summand a
`Limit.shearMulCoeff`, hence what makes P21's Bβ5 reachable); and the split of one `tsum` into
`1 + d` summands, which is what the two summability licences pay for — exactly as Bβ3 pays its
`h1`, `h2`.

Regime: every `t`, `E`, `c`, `β`, `k`, `η`, `d`.

Faithfulness: exact relative to `Limit.dtMoment`; see the ⚠ on `momentDropTerm` for the sign. -/
theorem shearDot_dtMoment_eq (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h1 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j * c β (k - l) (η - t • latticeToEuclidean l))
    (h2 : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      E l j * (β j : ℂ) * c (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l)) :
    shearDot t E (dtMoment t c β) k η
      = shearMulCoeff t E (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (c β) k η
        + ∑ j : Fin d, momentDropTerm t E c β j k η := by
  classical
  have hsum2 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * (β j : ℂ) * c (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l) :=
    summable_sum fun j _ => h2 j
  have hterm : ∀ l : LatticeVec d,
      (∑ j : Fin d, E l j * dtMoment t c β j (k - l) (η - t • latticeToEuclidean l))
        = (∑ j : Fin d,
              E l j * Nonlinear.dtSymbol t k η j * c β (k - l) (η - t • latticeToEuclidean l))
          + ∑ j : Fin d,
              E l j * (β j : ℂ)
                * c (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l) := by
    intro l
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dtMoment_apply, ← Nonlinear.dtSymbol_shift t k l η j]
    ring
  have hA : (∑' l : LatticeVec d, ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j * c β (k - l) (η - t • latticeToEuclidean l))
      = shearMulCoeff t E (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (c β) k η := by
    rw [shearMulCoeff_apply]
  have hB : (∑' l : LatticeVec d, ∑ j : Fin d,
        E l j * (β j : ℂ) * c (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l))
      = ∑ j : Fin d, momentDropTerm t E c β j k η := by
    rw [Summable.tsum_finsetSum fun j _ => h2 j]
    exact Finset.sum_congr rfl fun j _ => (momentDropTerm_apply t E c β j k η).symm
  rw [shearDot_apply]
  simp only [hterm]
  rw [Summable.tsum_add h1 hsum2, hA, hB]

/-! ## The cancellation licence, and P21's Bβ5 read at a `shearMulCoeff` -/

/-- **P21's `Limit.re_inner_symbolB_shear_eq_re_inner_comm` (Bβ5), its nine hypotheses bundled.**

The field list is a *citation* about that declaration's live signature and typechecks against
nothing on its own; it was written by reading Bβ5 side by side with it, not from notes
(`run_acceleration.md` §8.1). `re_coeffPairing_shearMulCoeff_eq_comm` is what makes the citation
checkable: it applies Bβ5 through this bundle, and would fail to elaborate if a field drifted. -/
structure ShearCancelLicence (P : LDParameters d) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d) : Prop where
  /-- `MATH-P08-Wreal`'s conjugate symmetry of the field row. -/
  hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j)
  /-- The shifted-symbol mode series converges. -/
  h1 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)
  /-- The commutator mode series converges. -/
  h2 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((symbolB P t k η
            - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)
  /-- Fibrewise measurability of the two-mode integrand. -/
  hmeas : ∀ k l : LatticeVec d,
    AEStronglyMeasurable (shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Fibrewise absolute convergence of the two-mode series. -/
  hint : ∀ k : LatticeVec d,
    (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ‖shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η‖ₑ) ≠ ⊤
  /-- Absolute convergence of the doubly-indexed pairing, which is what licenses the `l ↦ −l`
  reflection. -/
  habs : Summable fun p : LatticeVec d × LatticeVec d =>
    ‖shearPairing t E (weightMulCoeff (symbolB P t) g) p.1 p.2‖
  /-- Integrability of the `l`-summed integrand. -/
  hIA : ∀ k : LatticeVec d,
    Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
        ∑' l : LatticeVec d,
          shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Integrability of the commutator pairing's fibres. -/
  hIC : ∀ k : LatticeVec d,
    Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
        (starRingEnd ℂ) (weightMulCoeff (symbolB P t) g k η)
          * commCoeffW (symbolB P t) t E g k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Summability of the commutator pairing's mode series. -/
  hSC : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
    (starRingEnd ℂ) (weightMulCoeff (symbolB P t) g k η)
      * commCoeffW (symbolB P t) t E g k η

/-- **`lem:P08-drift` at a `Limit.shearMulCoeff`, in the real-part form.**

    Re ⟪𝖡 g , 𝖡 (Ê ⋆_t 𝒟ₜ-symbol·g)⟫ = Re ⟪𝖡 g , Ĉ_B[g]⟫ .

P21's Bβ5 verbatim, reached through Layer B's `shearMulCoeff_dtSymbol_eq_shearDot_dtMul` and
`Limit.gevreyMul_sigma_eq`. Nothing is spent: this is an *identity* of real parts.

⚠ This is the content of the label's clause **(i)** (`the pairing is purely imaginary`), not
of clause (ii) (`= 0` for real-valued `u`): there is no realness hypothesis here, and the source
needs (ii) only because it bounds the MODULUS of the pairing where the energy identity this feeds
sees the real part alone (`rem:P08-why-real`).

Faithfulness: exact relative to `Limit.re_inner_symbolB_shear_eq_re_inner_comm`. -/
theorem re_coeffPairing_shearMulCoeff_eq_comm (P : LDParameters d) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hL : ShearCancelLicence P t E g) :
    (coeffPairing (gevreyMul P t (P.sigma + 1) g)
        (gevreyMul P t (P.sigma + 1)
          (shearMulCoeff t E (fun k' η' j => Nonlinear.dtSymbol t k' η' j) g))).re
      = (coeffPairing (gevreyMul P t (P.sigma + 1) g)
          (commCoeffW (symbolB P t) t E g)).re := by
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      gevreyMul P t (P.sigma + 1)
          (shearMulCoeff t E (fun k' η' j => Nonlinear.dtSymbol t k' η' j) g) k η
        = ((symbolB P t k η : ℝ) : ℂ)
          * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η := by
    intro k η
    rw [shearMulCoeff_dtSymbol_eq_shearDot_dtMul, gevreyMul_sigma_eq, weightMulCoeff_apply]
  rw [coeffPairing_apply, coeffPairing_apply]
  simp only [hpt]
  rw [gevreyMul_sigma_eq]
  exact re_inner_symbolB_shear_eq_re_inner_comm P E g hL.hconj hL.h1 hL.h2 hL.hmeas hL.hint
    hL.habs hL.hIA hL.hIC hL.hSC

/-! ## Item C7 — the licence bundle of `eq:P08-decomp` -/

/-- **The analytic licences of `eq:P08-decomp`, bundled** (GATE P22-D branch (D-i)).

Five fields, one per place the identity moves something across an infinite sum or an integral:

* `hLeib` — `shearDot_dtMoment_eq`'s two summability slots, at every admissible `β`;
* `hSplitO` — the outer `S_ε` split of `regQuadMoment_eq_Seps_add`, in the **second** slot;
* `hSplitI` — the inner split of `Seps_eq_sepsMoment_sub`, in the **first** slot;
* `hSplitV` — the `1 + d` Leibniz split, in the second slot;
* `hCancel` — Bβ5's nine hypotheses at `g := sepsMoment ε a α` and `E := fieldCoeff ε W (a 0) t`.

`run_acceleration.md` §1.2 is explicit that re-carrying these per theorem is what cost P08 ~500
hypothesis occurrences; the structure is the alternative.

⚠ **This field list is a claim about four other declarations' signatures** and typechecks against
nothing until `re_coeffPairing_regQuadMoment_decomp` consumes it. It was written by reading
`shearDot_dtMoment_eq`, `PairingSplit` and `ShearCancelLicence` side by side with it.

**Nonvacuity is `regQuadLicence_of_field_eq_zero`, and it is not optional**
(`run_acceleration.md` §8.4). -/
structure RegQuadLicence (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : Prop where
  /-- `eq:P08-leibniz`'s two summability slots. -/
  hLeib : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
    ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (Summable fun l : LatticeVec d => ∑ j : Fin d,
          fieldCoeff ε W (a 0) t l j * Nonlinear.dtSymbol t k η j
            * sepsMoment ε a β (k - l) (η - t • latticeToEuclidean l))
        ∧ ∀ j : Fin d, Summable fun l : LatticeVec d =>
            fieldCoeff ε W (a 0) t l j * (β j : ℂ)
              * sepsMoment ε a (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l)
  /-- The outer `S_ε` split, second slot. -/
  hSplitO : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α,
    PairingSplit (gevreyMul P t (P.sigma + 1) (a α))
      (gevreyMul P t (P.sigma + 1)
        (sepsMomentTerm ε α γ
          (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t (sepsMoment ε a) (α - γ)))))
  /-- The inner `S_ε` split, first slot. -/
  hSplitI : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ γ ∈ Finset.Iic α,
    PairingSplit (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
      (gevreyMul P t (P.sigma + 1)
        (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t (sepsMoment ε a) α)))
  /-- The `1 + d` Leibniz split, second slot. -/
  hSplitV : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    PairingSplit (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
        (gevreyMul P t (P.sigma + 1)
          (shearMulCoeff t (fieldCoeff ε W (a 0) t)
            (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (sepsMoment ε a α)))
      ∧ ∀ j : Fin d,
          PairingSplit (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
            (gevreyMul P t (P.sigma + 1)
              (momentDropTerm t (fieldCoeff ε W (a 0) t) (sepsMoment ε a) α j))
  /-- Bβ5 at the smoothed moment. -/
  hCancel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearCancelLicence P t (fieldCoeff ε W (a 0) t) (sepsMoment ε a α)

/-! ## Item C8 — `eq:P08-decomp` -/

/-- **`eq:P08-decomp` on the coefficient carrier — the declaration that closes
`MATH-P22-moment-cancellation` by exit (a).**

The four terms are the source's own, in its order and with its signs: the exact cancellation `𝒞_α`
at `g := sepsMoment ε a α`, the drop family `𝒱_α`, and the two `S_ε`-mismatch families `𝒮^{in}_α`
(symbol in the first slot) and `𝒮^{out}_α` (symbol in the second).

Regime: every `d`, `P`, `ε`, `W`, real `t`, and every `α` with `|α| ≤ ⌊P.m⌋₊`. **No positivity of
`ε` is needed** — see the module docstring.

⚠ **This is the REAL-PART form.** `eq:P08-decomp` is an identity of the pairings themselves,
`𝒯_α = 𝒞_α − 𝒱_α − 𝒮^{in}_α + 𝒮^{out}_α`; what is proved here is `Re` of it. The narrowing is
forced and is not local to this declaration: the cancellation step quotes P21's
`Limit.re_inner_symbolB_shear_eq_re_inner_comm`, which is itself an identity of real parts, so no
complex-valued form of the `𝒞` term is available anywhere in the tree
(`Limit/Forcing/Commutator.lean`'s own `lem:P08-drift` row records the same thing). It costs
nothing downstream — the energy identity this feeds sees the real part alone — and it is exactly
what buys the removal of the source's realness hypothesis.

Faithfulness: weaker: the real-part form of `eq:P08-decomp`, at this project's `Limit.dtMoment`
sign convention, under the licence bundle `RegQuadLicence`. -/
theorem re_coeffPairing_regQuadMoment_decomp (P : LDParameters d) (ε : ℝ)
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL : RegQuadLicence P ε W t a)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    (coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α))).re
      = (coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
          (commCoeffW (symbolB P t) t (fieldCoeff ε W (a 0) t) (sepsMoment ε a α))).re
        + ∑ j : Fin d, (coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
            (gevreyMul P t (P.sigma + 1)
              (momentDropTerm t (fieldCoeff ε W (a 0) t) (sepsMoment ε a) α j))).re
        - ∑ γ ∈ (Finset.Iic α).erase 0, (coeffPairing
            (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
            (gevreyMul P t (P.sigma + 1) (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) α)))).re
        + ∑ γ ∈ (Finset.Iic α).erase 0, (coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
            (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ
              (shearDot t (fieldCoeff ε W (a 0) t)
                (dtMoment t (sepsMoment ε a) (α - γ)))))).re := by
  classical
  set F : LatticeVec d → Fin d → ℂ := fieldCoeff ε W (a 0) t with hF
  set w : (Fin d → ℕ) → MixedCoeffField d d := sepsMoment ε a with hw
  set Shp : (Fin d → ℕ) → MixedCoeffField d d :=
    fun β => shearDot t F (dtMoment t w β) with hShp
  have h0mem : (0 : Fin d → ℕ) ∈ Finset.Iic α := by
    rw [Finset.mem_Iic]
    intro j
    exact Nat.zero_le _
  have hsub0 : α - (0 : Fin d → ℕ) = α := by
    funext j
    simp
  -- Step 1 (C5): the outer `S_ε` split, in the second slot
  have hstep1 : coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α))
      = coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (Seps ε (Shp α)))
        + ∑ γ ∈ (Finset.Iic α).erase 0,
            coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
              (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (Shp (α - γ)))) := by
    have hexp : regQuadMoment ε W t a α
        = fun k η => ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (Shp (α - γ)) k η := by
      rw [hShp, hw, hF, regQuadMoment]
      exact sepsMoment_eq_finsetSum_term ε _ α
    rw [hexp, gevreyMul_finsetSum, coeffPairing_finsetSum_right (Finset.Iic α) _ _
      (fun γ hγ => hL.hSplitO α hα γ hγ)]
    have hz : coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
        (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α 0 (Shp (α - 0))))
        = coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (Seps ε (Shp α))) := by
      rw [hsub0, sepsMomentTerm_zero]
    rw [← Finset.add_sum_erase (Finset.Iic α)
      (fun γ => coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
        (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (Shp (α - γ))))) h0mem, hz]
  -- Step 2 (C2): the real symbol `σ_ε` changes slots for free
  have hstep2 : coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
        (gevreyMul P t (P.sigma + 1) (Seps ε (Shp α)))
      = coeffPairing (gevreyMul P t (P.sigma + 1) (Seps ε (a α)))
          (gevreyMul P t (P.sigma + 1) (Shp α)) := by
    rw [Seps_eq_weightMulCoeff, Seps_eq_weightMulCoeff]
    exact (coeffPairing_gevreyMul_realMul_symm P t (P.sigma + 1) (sepsSymbol ε)
      (a α) (Shp α)).symm
  -- Step 3 (C3): the inner `S_ε` split, in the first slot
  have hstep3 : coeffPairing (gevreyMul P t (P.sigma + 1) (Seps ε (a α)))
        (gevreyMul P t (P.sigma + 1) (Shp α))
      = coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
          (gevreyMul P t (P.sigma + 1) (Shp α))
        - ∑ γ ∈ (Finset.Iic α).erase 0,
            coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
              (gevreyMul P t (P.sigma + 1) (Shp α)) := by
    have hexp : w α = fun k η => ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (a (α - γ)) k η := by
      rw [hw]
      exact sepsMoment_eq_finsetSum_term ε a α
    have hfull : coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
          (gevreyMul P t (P.sigma + 1) (Shp α))
        = ∑ γ ∈ Finset.Iic α,
            coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
              (gevreyMul P t (P.sigma + 1) (Shp α)) := by
      rw [hexp, gevreyMul_finsetSum]
      exact coeffPairing_finsetSum_left (Finset.Iic α) _ _
        (fun γ hγ => hL.hSplitI α hα γ hγ)
    have hz : coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α 0 (a (α - 0))))
          (gevreyMul P t (P.sigma + 1) (Shp α))
        = coeffPairing (gevreyMul P t (P.sigma + 1) (Seps ε (a α)))
          (gevreyMul P t (P.sigma + 1) (Shp α)) := by
      rw [hsub0, sepsMomentTerm_zero]
    rw [← Finset.add_sum_erase (Finset.Iic α)
      (fun γ => coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
        (gevreyMul P t (P.sigma + 1) (Shp α))) h0mem, hz] at hfull
    linear_combination -hfull
  -- Step 4 (C6): the `1 + d` Leibniz split, in the second slot
  have hstep4 : coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
        (gevreyMul P t (P.sigma + 1) (Shp α))
      = coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
          (gevreyMul P t (P.sigma + 1)
            (shearMulCoeff t F (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (w α)))
        + ∑ j : Fin d, coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
            (gevreyMul P t (P.sigma + 1) (momentDropTerm t F w α j)) := by
    have hexp : Shp α
        = fun k η =>
            shearMulCoeff t F (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (w α) k η
            + ∑ j : Fin d, momentDropTerm t F w α j k η := by
      funext k η
      exact shearDot_dtMoment_eq t F w α k η ((hL.hLeib α hα k η).1) ((hL.hLeib α hα k η).2)
    rw [hexp, gevreyMul_add, gevreyMul_finsetSum]
    rw [coeffPairing_add_right _ _ _ (hL.hSplitV α hα).1
      (PairingSplit.finsetSum _ _ _ (fun j _ => (hL.hSplitV α hα).2 j))]
    rw [coeffPairing_finsetSum_right Finset.univ _ _ (fun j _ => (hL.hSplitV α hα).2 j)]
  -- Step 5 (Bβ5): the exact cancellation, at the level of real parts
  have hstep5 : (coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
        (gevreyMul P t (P.sigma + 1)
          (shearMulCoeff t F (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (w α)))).re
      = (coeffPairing (gevreyMul P t (P.sigma + 1) (w α))
          (commCoeffW (symbolB P t) t F (w α))).re :=
    re_coeffPairing_shearMulCoeff_eq_comm P t F (w α) (hL.hCancel α hα)
  rw [hstep1, hstep2, hstep3, hstep4]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, hstep5]
  ring

/-! ## Item C9 — the non-vacuity witness -/

/-- A shear against a vanishing field row vanishes. -/
theorem shearMulCoeff_eq_zero_of_field (t : ℝ) {E : LatticeVec d → Fin d → ℂ}
    (hE : E = fun _ _ => (0 : ℂ))
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (y : MixedCoeffField d d) :
    shearMulCoeff t E μ y = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [shearMulCoeff_apply, hE]
  simp

/-- `Limit.shearDot` against a vanishing field row vanishes. -/
theorem shearDot_eq_zero_of_field (t : ℝ) {E : LatticeVec d → Fin d → ℂ}
    (hE : E = fun _ _ => (0 : ℂ)) (u : Fin d → MixedCoeffField d d) :
    shearDot t E u = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [shearDot_apply, hE]
  simp

/-- `Limit.commCoeffW` against a vanishing field row vanishes. -/
theorem commCoeffW_eq_zero_of_field (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    {E : LatticeVec d → Fin d → ℂ} (hE : E = fun _ _ => (0 : ℂ)) (g : MixedCoeffField d d) :
    commCoeffW Ψ t E g = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [commCoeffW_apply, hE]
  simp

/-- `Limit.sepsMomentTerm` of a vanishing datum vanishes. -/
theorem sepsMomentTerm_eq_zero (ε : ℝ) (α γ : Fin d → ℕ) {c : MixedCoeffField d d}
    (hc : c = fun _ _ => (0 : ℂ)) : sepsMomentTerm ε α γ c = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [sepsMomentTerm, hc]
  simp

/-- `Limit.gevreyMul` of a vanishing datum vanishes. -/
theorem gevreyMul_eq_zero (P : LDParameters d) (t r : ℝ) {c : MixedCoeffField d d}
    (hc : c = fun _ _ => (0 : ℂ)) : gevreyMul P t r c = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [gevreyMul, weightMulCoeff_apply, hc]
  simp

/-- **`ShearCancelLicence` at a vanishing field row** — every hypothesis is a claim about an
expression each of whose summands carries the factor `E l j = 0`. -/
theorem shearCancelLicence_of_field_eq_zero (P : LDParameters d) (t : ℝ)
    {E : LatticeVec d → Fin d → ℂ} (hE : E = fun _ _ => (0 : ℂ)) (g : MixedCoeffField d d) :
    ShearCancelLicence P t E g where
  hconj := by intro l j; simp [hE]
  h1 := by intro k η; simp [hE]
  h2 := by intro k η; simp [hE]
  hmeas := by
    intro k l
    have hz : shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l
        = fun _ => (0 : ℂ) := by
      funext η
      rw [shearPairingIntegrand, hE]
      simp
    rw [hz]
    exact aestronglyMeasurable_const
  hint := by
    intro k
    have hz : ∀ l : LatticeVec d, ∀ η : EuclideanSpace ℝ (Fin d),
        shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η = 0 := by
      intro l η
      rw [shearPairingIntegrand, hE]
      simp
    simp [hz]
  habs := by
    have hz : ∀ p : LatticeVec d × LatticeVec d,
        ‖shearPairing t E (weightMulCoeff (symbolB P t) g) p.1 p.2‖ = 0 := by
      intro p
      rw [shearPairing]
      have hz' : ∀ η : EuclideanSpace ℝ (Fin d),
          shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) p.1 p.2 η = 0 := by
        intro η
        rw [shearPairingIntegrand, hE]
        simp
      simp [hz']
    simpa only [hz] using summable_zero
  hIA := by
    intro k
    have hz : (fun η : EuclideanSpace ℝ (Fin d) =>
          ∑' l : LatticeVec d,
            shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η)
        = fun _ => (0 : ℂ) := by
      funext η
      have hz' : ∀ l : LatticeVec d,
          shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η = 0 := by
        intro l
        rw [shearPairingIntegrand, hE]
        simp
      simp [hz']
    rw [hz]
    exact integrable_zero _ _ _
  hIC := by
    intro k
    have hz : commCoeffW (symbolB P t) t E g = fun _ _ => (0 : ℂ) :=
      commCoeffW_eq_zero_of_field _ t hE g
    simp [hz]
  hSC := by
    have hz : commCoeffW (symbolB P t) t E g = fun _ _ => (0 : ℂ) :=
      commCoeffW_eq_zero_of_field _ t hE g
    simp [hz]

/-- **`RegQuadLicence` is inhabited** — the non-vacuity witness for `eq:P08-decomp`'s bundle.

At a vanishing field coefficient every field of the bundle is a summability, integrability or
finiteness claim about an expression each of whose summands carries the factor `Ê(ℓ)_j = 0`, so
every integrand is `0` and every series is the zero series. This is
`Limit.regQuadComm_of_field_eq_zero`'s and `Limit.re_pairing_regProfileRhs_eq_zero`'s pattern, and
its live instance is `Limit.regProfileSolution_of_zeroMode` (where `bareFieldCoeff_zero` plus
spatial homogeneity kill the coefficient).

Faithfulness: exact (nonvacuity witness; no source label). **Not optional** —
`run_acceleration.md` §8.4. -/
theorem regQuadLicence_of_field_eq_zero (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ)
    (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hzero : fieldCoeff ε W (a 0) t = fun _ _ => (0 : ℂ)) :
    RegQuadLicence P ε W t a where
  hLeib := by
    intro β _ k η
    refine ⟨?_, ?_⟩
    · simp [hzero]
    · intro j
      simp [hzero]
  hSplitO := by
    intro α _ γ _
    refine pairingSplit_of_right_eq_zero _ _ ?_
    refine gevreyMul_eq_zero P t (P.sigma + 1) ?_
    exact sepsMomentTerm_eq_zero ε α γ (shearDot_eq_zero_of_field t hzero _)
  hSplitI := by
    intro α _ γ _
    refine pairingSplit_of_right_eq_zero _ _ ?_
    exact gevreyMul_eq_zero P t (P.sigma + 1) (shearDot_eq_zero_of_field t hzero _)
  hSplitV := by
    intro α _
    refine ⟨pairingSplit_of_right_eq_zero _ _ ?_, fun j => ?_⟩
    · exact gevreyMul_eq_zero P t (P.sigma + 1)
        (shearMulCoeff_eq_zero_of_field t hzero _ _)
    · refine pairingSplit_of_right_eq_zero _ _ ?_
      refine gevreyMul_eq_zero P t (P.sigma + 1) ?_
      rw [momentDropTerm]
      exact shearMulCoeff_eq_zero_of_field t hzero _ _
  hCancel := fun α _ => shearCancelLicence_of_field_eq_zero P t hzero _

end

end Limit

end LandauDamping
