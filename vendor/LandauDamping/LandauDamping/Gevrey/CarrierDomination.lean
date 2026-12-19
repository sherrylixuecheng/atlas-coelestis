import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.RegularizedVP.Carrier.Graph
import LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel

/-!
# The carrier/energy domination `‖f‖²_{X_*} ≤ Ener_ε`

Register entry `MATH-xast-ener`. The one inequality the endgame needs across the
coefficient/physical seam — and, the point of the entry, **not** the `c_mix = 1` isometry
of `D-5`.

## What this is for

The bootstrap layer (`Gevrey/BootstrapQuantities`) is coefficient-side: `Ener_ε` is built
from `gevreyNormB`, a weighted-coefficient-square functional. The regularized-VP layer
(`RegularizedVP/Carrier/Graph`) is physical: `X_* = L²(μ_M)` on `ZV d`, and
`RegularizedVP.regularizedVP_continuationCriterion` wants a bound on `‖f t‖` **there**.
Feeding a bootstrap bound into the continuation criterion therefore has to cross the seam.

It only ever has to cross it **one way**. The isometry — `Ener_ε` equals a physical operator
norm — is `D-5`, needs the Gevrey multiplier built (which is `DEC-7`), and is not used here.
A domination is enough, and it is elementary:

* both sides are already sums over velocity multi-indices of a norm of `v^α f`
  (`norm_sq_eq_sum_norm_Aalpha_sq` on the carrier side, `Ener_eps`'s sum over
  `multiIndexLeDeg` on the other), and the index sets are literally the same `Finset`
  (`Aindex d M` is `MultiIndex.multiIndexLeDeg d M` by definition);
* the Sobolev-Gevrey weight is `≥ 1`, so the weighted coefficient square dominates the
  unweighted one, which is `‖·‖²` by mixed Plancherel with constant `1`;
* and a sum of squares is dominated by the square of the sum of nonnegatives, which is the
  shape `Ener_ε` is in.

**The core inequality was already in the base.**
`CylinderFourier.enorm_sq_le_weightedFourierSq` is exactly `‖f‖ₑ² ≤ weightedFourierSq W f`
for `1 ≤ W`. Nothing here re-derives it.

## The obstruction this module found -- a `MeasureSpace UnitAddCircle` instance diamond -- and its
## resolution in `P16a`

`ZV d` and `CylinderFourier.Cylinder d d` really are the same `abbrev`, and
`cylinderMeasure d d` really is `volume` under `CylinderFourier`'s scoped instance — so it
looked as though `Aalpha`'s codomain `Lp ℂ 2 (volume : Measure (ZV d))` simply **was**
`CylinderL2 d d`. Before `P16a` it was not:

* `AnalysisBase` declares `scoped instance : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩`
  under `CylinderFourier` — deliberately, so its own layer has a single instance path.
* `RegularizedVP/Carrier/{Weight,Graph}.lean` did **not** `open scoped CylinderFourier`, so the
  `volume` in `Aalpha`'s codomain resolved to Mathlib's `AddCircle.measureSpace 1`.

The two `Lp` types therefore differed by an instance argument, and any term-level bridge failed
with `AddCircle.measureSpace 1` versus `instMeasureSpaceUnitAddCircle_analysisBase`. This was
the hazard `AnalysisBase`'s own cylinder blueprint logged as risk **A5** and recorded as
resolved *within* that repo; it was not resolved across repos, and `RegularizedVP` was on the
other side of it. Registered as `MATH-torus-instance`, **closed by `P16a` item 1**, which
pinned the carrier's base measure to the instance-free `CylinderFourier.cylinderMeasure d d`.

**Consequence for this module.** The carrier-level statements below still take the
cylinder-side moment family `F` as an input with `hF : ‖A_α x‖ = ‖F α‖` — a plain equation
between real numbers, which typechecked where a term identity did not — because that is the
general form and it costs nothing to keep. What `P16a` adds is that `hF` is now discharged by
`fun _ _ => rfl` at `F := fun α => Aalpha d M α x`, so each statement acquires a
**hypothesis-free** specialization: `xast_normSq_le_sum_gevreyNormB_sq_of_carrier` and
`xast_normSq_le_Ener_eps_sq_of_carrier` below. No mathematics was owed for it, exactly as this
docstring predicted.

## What stays open

Besides `hF`: `Ener_ε` takes its coefficient family as an **abstract input**
(`Q-HUMAN-1` / `OPQ-M009-3`), because the `f_ε` function space is deliberately not fixed. So
`xast_normSq_le_Ener_eps_sq` takes that identification as `hfc`, exactly as `CarrierBridge`
takes `physRep`. That one is `D-4`'s territory and is a genuine gap rather than a bridge.
`xast_normSq_le_sum_gevreyNormB_sq` is the form that needs no `hfc` at all.
-/

open MeasureTheory CylinderFourier FieldTrace MultiIndex

namespace LandauDamping

variable {d : ℕ}

/-! ## The type identification -/

/-- `CylinderL2 d d` is `L²(volume)` on `ZV d` — **when `volume` is read through
`CylinderFourier`'s scoped `MeasureSpace UnitAddCircle` instance**, which is the one in scope
in this file.

**Historical caveat, kept deliberately.** This was true and `rfl` before `P16a`, and it was
*not* the identification the carrier needed: `RegularizedVP.Aalpha`'s codomain was elaborated
in `Carrier/Graph.lean`, which does not `open scoped CylinderFourier`, so its `volume` on
`ZV d` carried Mathlib's `AddCircle.measureSpace 1` and this theorem silently compared the
cylinder space against the *other* one. `P16a` item 1 removed the ambiguity at the source by
pinning the carrier to `cylinderMeasure d d`; the statement the carrier actually needs is now
`RegularizedVP.hPhys_eq_cylinderL2`, which is `rfl` about `Aalpha`'s own codomain. This one is
kept as the record of the trap, since a reader who writes it and sees `rfl` succeed would
reasonably have concluded the seam was closed. -/
theorem cylinderL2_eq_physical (d : ℕ) :
    CylinderL2 d d = Lp ℂ 2 (volume : Measure (RegularizedVP.ZV d)) := rfl


/-! ## The core domination, in `ℝ≥0∞` and then in `ℝ` -/

/-- **The core inequality.** The unweighted `L²` norm of a cylinder function is dominated by
the Sobolev-Gevrey weighted coefficient square of its coefficient field, for any
nonnegative exponent and rate.

This is `CylinderFourier.enorm_sq_le_weightedFourierSq` at the Sobolev-Gevrey weight, whose
`1 ≤ W` hypothesis is `one_le_sobolevGevreyWeight`. Mixed Plancherel supplies the constant
`1`; `s` is unconstrained, since the weight is `≥ 1` whatever it is. -/
theorem enormSq_le_weightedCoeffSq_sobolevGevrey {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (F : CylinderL2 d d) :
    ‖F‖ₑ ^ 2
      ≤ weightedCoeffSq (sobolevGevreyWeight σ lam s) (mixedCoeffUncurry (coeffFieldOf F)) :=
  enorm_sq_le_weightedFourierSq (fun k η => one_le_sobolevGevreyWeight hσ hlam s k η) F

/-- The same inequality in `ℝ`, against `gevreyNormB` — i.e. against the summand of `Ener_ε`.

The finiteness hypothesis is not avoidable and is the module's one real side condition:
`gevreyNormB` is `√((·).toReal)`, and `toReal` sends `⊤` to `0`, so at an infinite weighted
square the right-hand side would collapse to `0` and the inequality would be false. This is
the guard `BootstrapQuantities`' own docstring warns downstream monotonicity steps to carry,
and the idiom `InitialBounds`' `SmallData.finite` already uses. -/
theorem norm_sq_le_gevreyNormB_sq (P : LDParameters d) (t : ℝ) (F : CylinderL2 d d)
    (hσ : 0 ≤ P.sigma + 1) (hlam : 0 ≤ lam P t)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (coeffFieldOf F)) ≠ ⊤) :
    ‖F‖ ^ 2 ≤ gevreyNormB P t (mixedCoeffUncurry (coeffFieldOf F)) ^ 2 := by
  have hcore := enormSq_le_weightedCoeffSq_sobolevGevrey (σ := P.sigma + 1)
    (lam := lam P t) (s := P.s) hσ hlam F
  have hofReal : ENNReal.ofReal (‖F‖ ^ 2) ≤ weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (coeffFieldOf F)) := by
    refine le_trans (le_of_eq ?_) hcore
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hreal : ‖F‖ ^ 2 ≤ (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (coeffFieldOf F))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hofReal
  rw [gevreyNormB_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hreal

/-! ## Summing over the velocity multi-indices -/

/-- `Aindex d M ⊆ multiIndexLeDeg d N` for `M ≤ N`: the carrier's index set sits inside the
bootstrap's. Both are `multiIndexLeDeg`, so this is monotonicity of the degree cut. -/
theorem Aindex_subset_multiIndexLeDeg {M N : ℕ} (hMN : M ≤ N) :
    RegularizedVP.Aindex d M ⊆ multiIndexLeDeg d N := by
  intro α hα
  rw [RegularizedVP.mem_Aindex] at hα
  exact mem_multiIndexLeDeg.mpr (hα.trans hMN)

/-- A finite sum of squares of nonnegatives is at most the square of their sum. The step
that matches `Ener_ε`'s shape: it sums the norms, not their squares. -/
theorem sum_sq_le_sq_sum {s : Finset (Fin d → ℕ)} {g : (Fin d → ℕ) → ℝ}
    (hg : ∀ α ∈ s, 0 ≤ g α) :
    ∑ α ∈ s, g α ^ 2 ≤ (∑ α ∈ s, g α) ^ 2 := by
  have h1 : ∀ α ∈ s, g α ^ 2 ≤ g α * ∑ β ∈ s, g β := by
    intro α hα
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hg hα) (hg α hα)
  calc ∑ α ∈ s, g α ^ 2
      ≤ ∑ α ∈ s, g α * ∑ β ∈ s, g β := Finset.sum_le_sum h1
    _ = (∑ α ∈ s, g α) * ∑ β ∈ s, g β := by rw [← Finset.sum_mul]
    _ = (∑ α ∈ s, g α) ^ 2 := (sq _).symm

/-! ## The carrier-level statements

Both take the cylinder-side moment family `F` as an **input**, with `hF` a plain equation
between real numbers. That is not a stylistic choice: `RegularizedVP.Aalpha d M α x` and
`CylinderL2 d d` are *different types* on the current instance paths
(`MATH-torus-instance`), so `F α = Aalpha d M α x` does not typecheck, while
`‖F α‖ = ‖Aalpha d M α x‖` does. Confining the diamond to one real-number hypothesis keeps
these theorems usable today and makes them trivially reusable once the instance paths are
unified — `hF` becomes `fun α _ => rfl`. -/

/-- **The carrier norm is dominated by the sum of `gevreyNormB` squares**, over the
bootstrap's index set.

`norm_sq_eq_sum_norm_Aalpha_sq` turns `‖x‖²` into `∑_{α ∈ 𝒜} ‖A_α x‖²`; `hF` transports each
summand to the cylinder side; `norm_sq_le_gevreyNormB_sq` dominates it; and the index set only
grows. **This is the strongest statement here that needs nothing from `D-4`** — the
coefficient fields are those of the moment family itself, not an assumed abstract input. -/
theorem xast_normSq_le_sum_gevreyNormB_sq (P : LDParameters d) (M : ℕ) (t : ℝ)
    (x : Lp ℂ 2 (RegularizedVP.muXast d M)) (F : (Fin d → ℕ) → CylinderL2 d d)
    (hF : ∀ α ∈ RegularizedVP.Aindex d M, ‖RegularizedVP.Aalpha d M α x‖ = ‖F α‖)
    (hMm : M ≤ Nat.floor P.m) (hσ : 0 ≤ P.sigma + 1) (hlam : 0 ≤ lam P t)
    (hfin : ∀ α ∈ RegularizedVP.Aindex d M,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (coeffFieldOf (F α))) ≠ ⊤) :
    ‖x‖ ^ 2
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (coeffFieldOf (F α))) ^ 2 := by
  rw [RegularizedVP.norm_sq_eq_sum_norm_Aalpha_sq]
  refine le_trans (Finset.sum_le_sum (fun α hα => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Aindex_subset_multiIndexLeDeg hMm)
      (fun α _ _ => sq_nonneg _))
  rw [hF α hα]
  exact norm_sq_le_gevreyNormB_sq P t (F α) hσ hlam (hfin α hα)

/-- **`‖f‖²_{X_*} ≤ Ener_ε(T)²`** — the statement `MATH-xast-ener` names.

Chains `xast_normSq_le_sum_gevreyNormB_sq` with `sum_sq_le_sq_sum` and then `le_csSup` on the
supremum defining `Ener_ε`.

**Two hypotheses are assumed rather than discharged, and they are different in kind.**

* `hfc` identifies the abstract coefficient family `Ener_ε` is defined over with the
  coefficient fields of the moment family. `Ener_ε` takes that family as an input on purpose —
  the `f_ε` function space is deliberately not fixed (`Q-HUMAN-1`), which is `D-4` — so this
  assumes the identification rather than inventing a moment map, exactly as `CarrierBridge`
  assumes `physRep`.
* `hF` is the instance-diamond bridge described above (`MATH-torus-instance`). Unlike `hfc` it
  is not a mathematical gap at all: it is `rfl` as soon as the two `MeasureSpace UnitAddCircle`
  paths agree.

`hbdd` is a genuine side condition, not a gap: `Ener_ε` is an `sSup` over a real image, so
`le_csSup` needs it and without it the supremum is the junk value `0`. -/
theorem xast_normSq_le_Ener_eps_sq (P : LDParameters d) (M : ℕ) {T t : ℝ}
    (x : Lp ℂ 2 (RegularizedVP.muXast d M)) (F : (Fin d → ℕ) → CylinderL2 d d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hfc : ∀ α, fcoeff t α = mixedCoeffUncurry (coeffFieldOf (F α)))
    (hF : ∀ α ∈ RegularizedVP.Aindex d M, ‖RegularizedVP.Aalpha d M α x‖ = ‖F α‖)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hMm : M ≤ Nat.floor P.m)
    (hσ : 0 ≤ P.sigma + 1) (hlam : 0 ≤ lam P t)
    (hfin : ∀ α ∈ RegularizedVP.Aindex d M,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (coeffFieldOf (F α))) ≠ ⊤)
    (hbdd : BddAbove ((fun r =>
      ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P r (fcoeff r α)) '' Set.Icc 0 T)) :
    ‖x‖ ^ 2 ≤ Ener_eps P fcoeff T ^ 2 := by
  have hstep := xast_normSq_le_sum_gevreyNormB_sq P M t x F hF hMm hσ hlam hfin
  have hsum_eq : ∀ α, gevreyNormB P t (mixedCoeffUncurry (coeffFieldOf (F α)))
      = gevreyNormB P t (fcoeff t α) := fun α => by rw [hfc α]
  have hnn : 0 ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α) :=
    Finset.sum_nonneg fun α _ => gevreyNormB_nonneg _ _ _
  have hpt : (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α))
      ≤ Ener_eps P fcoeff T :=
    le_csSup hbdd ⟨t, ht, rfl⟩
  calc ‖x‖ ^ 2
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (coeffFieldOf (F α))) ^ 2 := hstep
    _ = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α) ^ 2 := by
        exact Finset.sum_congr rfl fun α _ => by rw [hsum_eq α]
    _ ≤ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α)) ^ 2 :=
        sum_sq_le_sq_sum (fun α _ => gevreyNormB_nonneg _ _ _)
    _ ≤ Ener_eps P fcoeff T ^ 2 := pow_le_pow_left₀ hnn hpt 2

/-! ## `P16a` item 8b — the two statements above, with the instance-diamond hypothesis gone

Both specializations take `F := fun α => Aalpha d M α x`, at which `hF` is `rfl`. Nothing is
re-proved: these exist so that a downstream consumer never has to supply the bridge, and so
that `MATH-xast-ener`'s headline has an instance whose only remaining inputs are the genuine
side conditions (`hfin`, `hbdd`) and the `D-4` coefficient-family identification `hfc`. -/

/-- **`xast_normSq_le_sum_gevreyNormB_sq` with no instance-diamond hypothesis.**

The moment family is the carrier element's own graph images, so `hF` is `rfl`. This is the
strongest statement in this module that needs nothing from `D-4` *and* nothing from
`MATH-torus-instance`. -/
theorem xast_normSq_le_sum_gevreyNormB_sq_of_carrier (P : LDParameters d) (M : ℕ) (t : ℝ)
    (x : Lp ℂ 2 (RegularizedVP.muXast d M))
    (hMm : M ≤ Nat.floor P.m) (hσ : 0 ≤ P.sigma + 1) (hlam : 0 ≤ lam P t)
    (hfin : ∀ α ∈ RegularizedVP.Aindex d M,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (coeffFieldOf (RegularizedVP.Aalpha d M α x))) ≠ ⊤) :
    ‖x‖ ^ 2
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t
            (mixedCoeffUncurry (coeffFieldOf (RegularizedVP.Aalpha d M α x))) ^ 2 :=
  xast_normSq_le_sum_gevreyNormB_sq P M t x (fun α => RegularizedVP.Aalpha d M α x)
    (fun _ _ => rfl) hMm hσ hlam hfin

/-- **`MATH-xast-ener`'s headline, with the instance-diamond hypothesis gone.**

`‖f‖²_{X_*} ≤ Ener_ε(T)²` at the carrier element's own moment family. The remaining inputs are
exactly the two the module docstring classifies as *not* instance artefacts: `hfc`, the `D-4`
identification of `Ener_ε`'s abstract coefficient family, and `hfin`/`hbdd`, genuine side
conditions of a `toReal` and an `sSup`. -/
theorem xast_normSq_le_Ener_eps_sq_of_carrier (P : LDParameters d) (M : ℕ) {T t : ℝ}
    (x : Lp ℂ 2 (RegularizedVP.muXast d M))
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hfc : ∀ α, fcoeff t α
      = mixedCoeffUncurry (coeffFieldOf (RegularizedVP.Aalpha d M α x)))
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hMm : M ≤ Nat.floor P.m)
    (hσ : 0 ≤ P.sigma + 1) (hlam : 0 ≤ lam P t)
    (hfin : ∀ α ∈ RegularizedVP.Aindex d M,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (coeffFieldOf (RegularizedVP.Aalpha d M α x))) ≠ ⊤)
    (hbdd : BddAbove ((fun r =>
      ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P r (fcoeff r α)) '' Set.Icc 0 T)) :
    ‖x‖ ^ 2 ≤ Ener_eps P fcoeff T ^ 2 :=
  xast_normSq_le_Ener_eps_sq P M x (fun α => RegularizedVP.Aalpha d M α x) fcoeff hfc
    (fun _ _ => rfl) ht hMm hσ hlam hfin hbdd

end LandauDamping
