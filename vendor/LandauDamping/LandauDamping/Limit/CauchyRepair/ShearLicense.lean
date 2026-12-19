import LandauDamping.Limit.CauchyRepair.UniqClass

/-!
# `Limit.ShearSummable`, derived — the criteria the pair-level licences run on

`Limit.ShearSummable t E u` is what makes a shear product *equal to what it is written as*:
`Limit.shearDot` is a `tsum`, and a non-summable family sends it to Mathlib's junk value.  Until
now the repository had exactly two producers of it, and both are degenerate —
`Limit.shearSummable_of_eq_zero` (the field vanishes identically) and `Limit.shearSummable_reg`
(the *regularized* field `Limit.fieldCoeff ε` has finite mode support, `Limit.regModes`).  Neither
survives at `ε = 0`: `Limit.bareFieldCoeff` has full lattice support.  That is the content of
`MATH-P18-shearsummable-reg`, and it is why every unregularized consumer carries the predicate as a
hypothesis.

This module supplies the missing non-degenerate criterion, and it is elementary once the right two
facts are put next to each other:

* **the field has finite `ℓ¹` mass on the lattice** — `Limit.bareField_modeSums`, already derivable
  from `Limit.UnregClass`'s size data; and
* **the shear target is bounded uniformly in the summation variable** — which is exactly what the
  Sobolev sup trace gives (`Limit.norm_moment_le_xlowNorm_of_le`), *and* what survives the shift,
  because the streaming symbol is `l`-independent after it (`Nonlinear.dtSymbol_shift`).

`shearSummable_of_shift_bound` is the criterion; the four specialisations below cover every shape
`Limit.UnregDiffLicense`'s ten `ShearSummable` fields ask for.

## The equilibrium term needs nothing at all

`Limit.gradVCoeff f0 α` carries a bare `η_j` factor that the shift does **not** cancel, so the
uniform-bound route does not apply to it.  It does not have to: the equilibrium is homogeneous in
position (`UnregProfileSolution.hf0hom`), so `f̂⁰_β(k − l, ·)` vanishes for every `l ≠ k` and the
lattice sum has **one** term.  `shearSummable_gradVCoeff_of_zeroMode` is that observation, and it
uses no size data, no horizon and no class.

## Interval and regime

Every time `t ∈ ℝ` — no sign condition and no horizon — every lattice mode, every velocity
frequency, every component.  The bound `B` is a parameter bound outside every quantifier over
`k`, `η`, `j` and `l`, as `AGENTS.md` requires; the `dtMul`/`dtMoment` forms produce their own
`(k, η, j)`-dependent majorant *inside* the summability argument only, where the summation
variable is `l` and the majorant is constant in it.

## Source

No source label: these are the summability licences `eq:P15a-diff` and `eq:P15a-exact-cancel`
presuppose, stated as consequences rather than as hypotheses.  Register entries
`MATH-P15a-uniqueness-assembly` (residual (a)), `MATH-P18-shearsummable-reg`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The criterion -/

/-- **The summability criterion for a shear.**

If the field has finite `ℓ¹` mass on the lattice and the shear target is bounded *at the shifted
arguments*, uniformly in the summation variable `l`, then the shear is summable.

The bound is allowed to depend on `(k, η, j)` — it is a bound in `l` only — which is what makes the
criterion usable for `Limit.dtMul` and `Limit.dtMoment`, whose streaming factor is a constant in
`l` after `Nonlinear.dtSymbol_shift` but grows with the outer frequency.

Faithfulness: exact (helper; no source label). -/
theorem shearSummable_of_shift_bound {t : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {u : Fin d → MixedCoeffField d d}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hu : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      ∃ B : ℝ, ∀ l : LatticeVec d,
        ‖u j (k - l) (η - t • latticeToEuclidean l)‖ ≤ B) :
    ShearSummable t E u := by
  intro k η j
  obtain ⟨B, hB⟩ := hu k η j
  refine Summable.of_norm_bounded (g := fun l : LatticeVec d => ‖E l j‖ * B)
    ((hE j).mul_right B) ?_
  intro l
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB l) (norm_nonneg _)

/-- **The criterion at a uniform sup bound**, the shape the Sobolev sup trace produces directly. -/
theorem shearSummable_of_sup {t : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {u : Fin d → MixedCoeffField d d} {B : ℝ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hu : ∀ (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖u j k η‖ ≤ B) :
    ShearSummable t E u :=
  shearSummable_of_shift_bound hE fun _ _ j => ⟨B, fun _ => hu j _ _⟩

/-! ## The three streaming shapes -/

/-- **The top-order transport shear is summable**, from a uniform sup bound on the field it
transports.

`Limit.dtMul t g j (k−l, η−tl) = 𝒟ₜ(k, η)_j · g(k−l, η−tl)` — the streaming symbol moves to the
*outer* frequency (`Nonlinear.dtSymbol_shift`), so it is a constant of the lattice sum and the
whole `l`-dependence is `g`'s.

Faithfulness: exact (helper; no source label). -/
theorem shearSummable_dtMul {t : ℝ} {E : LatticeVec d → Fin d → ℂ} {g : MixedCoeffField d d}
    {B : ℝ} (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hg : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖g k η‖ ≤ B) :
    ShearSummable t E (dtMul t g) := by
  refine shearSummable_of_shift_bound hE fun k η j => ⟨‖Nonlinear.dtSymbol t k η j‖ * B, ?_⟩
  intro l
  rw [dtMul_apply, Nonlinear.dtSymbol_shift, norm_mul]
  exact mul_le_mul_of_nonneg_left (hg _ _) (norm_nonneg _)

/-- **The moment-bracket shear is summable**, from uniform sup bounds on the two moments the
bracket reads.

    (𝒟ₜc)_α^j  =  𝒟ₜ(k, η)_j · c_α  +  α_j · c_{α − e_j} ,

and after the shift the streaming symbol is again `l`-independent, so the majorant is
`(‖𝒟ₜ(k,η)_j‖ + α_j)·B`.

Faithfulness: exact (helper; no source label). -/
theorem shearSummable_dtMoment {t : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {c : (Fin d → ℕ) → MixedCoeffField d d} {α : Fin d → ℕ} {B : ℝ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hc : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖c α k η‖ ≤ B)
    (hclow : ∀ (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖c (α - Pi.single j 1) k η‖ ≤ B) :
    ShearSummable t E (dtMoment t c α) := by
  refine shearSummable_of_shift_bound hE fun k η j =>
    ⟨‖Nonlinear.dtSymbol t k η j‖ * B + ((α j : ℕ) : ℝ) * B, ?_⟩
  intro l
  have hB0 : (0 : ℝ) ≤ B := le_trans (norm_nonneg _) (hc 0 0)
  rw [dtMoment_apply, Nonlinear.dtSymbol_shift]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖Nonlinear.dtSymbol t k η j‖ * ‖c α (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ‖Nonlinear.dtSymbol t k η j‖ * B :=
    mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _)
  have hcast : ‖(((α j : ℕ) : ℂ))‖ = ((α j : ℕ) : ℝ) := by
    simp
  have h2 : ‖(((α j : ℕ) : ℂ))‖
        * ‖c (α - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ((α j : ℕ) : ℝ) * B := by
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (hclow j _ _) (Nat.cast_nonneg _)
  linarith

/-- **The lower-moment remainder shear is summable**, from a uniform sup bound on the moments one
step down.  No streaming symbol appears, so this is the criterion applied verbatim.

Faithfulness: exact (helper; no source label). -/
theorem shearSummable_lowerMoment {t : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {h : (Fin d → ℕ) → MixedCoeffField d d} {α : Fin d → ℕ} {B : ℝ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hh : ∀ (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖h (α - Pi.single j 1) k η‖ ≤ B) :
    ShearSummable t E (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
      ((α j : ℕ) : ℂ) * h (α - Pi.single j 1) k η) := by
  refine shearSummable_of_sup (B := ((Finset.univ.sup fun j : Fin d => α j : ℕ) : ℝ) * max B 0)
    hE ?_
  intro j k η
  have hB0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  have hj : ((α j : ℕ) : ℝ) ≤ ((Finset.univ.sup fun i : Fin d => α i : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i : Fin d => α i) (Finset.mem_univ j)
  have hcast : ‖(((α j : ℕ) : ℂ))‖ = ((α j : ℕ) : ℝ) := by simp
  rw [norm_mul, hcast]
  have h1 : ((α j : ℕ) : ℝ) * ‖h (α - Pi.single j 1) k η‖ ≤ ((α j : ℕ) : ℝ) * max B 0 :=
    mul_le_mul_of_nonneg_left (le_trans (hh j k η) (le_max_left _ _)) (Nat.cast_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right hj hB0)

/-! ## The two summability slots of `Limit.CancelLicense` -/

/-- **`Limit.CancelLicense.h1` — the top-order half of the weighted shear split is summable**, from
a pointwise envelope at the split's own order.

The summand carries the weight `⟨k−l, η−tl⟩^{q}` *inside*, so what it needs is not a bound on `g`
but a bound on `⟨·⟩^{q}·g` — i.e. `Limit.EnvBound q S g`, which is exactly what the Sobolev sup
trace produces from class data
(`Limit.sobolevWeight_mul_norm_moment_le_xlowNorm_of_le`).  The streaming symbol sits at the
*outer* frequency already, so it is a constant of the lattice sum.

Faithfulness: exact (`Limit.CancelLicense`'s `h1` field, derived; no source label). -/
theorem summable_weightedShear_of_envBound {t q : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {g : MixedCoeffField d d} {S : ℝ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hg : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ q * ‖g k η‖ ≤ S)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l) := by
  classical
  refine summable_sum (s := (Finset.univ : Finset (Fin d)))
    (f := fun (j : Fin d) (l : LatticeVec d) =>
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)) fun j _ => ?_
  refine Summable.of_norm_bounded
    (g := fun l : LatticeVec d => ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖ * S))
    ((hE j).mul_right _) ?_
  intro l
  set k' : LatticeVec d := k - l with hk'
  set η' : EuclideanSpace ℝ (Fin d) := η - t • latticeToEuclidean l with hη'
  have hw : ‖((mixedBracket k' η' ^ q : ℝ) : ℂ)‖ = mixedBracket k' η' ^ q := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k' η') q)]
  have hstep : mixedBracket k' η' ^ q * ‖g k' η'‖ ≤ S := hg k' η'
  have hnn : (0 : ℝ) ≤ ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖E l j * Nonlinear.dtSymbol t k η j * ((mixedBracket k' η' ^ q : ℝ) : ℂ) * g k' η'‖
      = ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
          * (mixedBracket k' η' ^ q * ‖g k' η'‖) := by
        rw [norm_mul, norm_mul, norm_mul, hw]; ring
    _ ≤ ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖ * S := by
        exact mul_le_mul_of_nonneg_left hstep hnn
    _ = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖ * S) := by ring

/-- **`Limit.CancelLicense.h2` — the commutator half of the weighted shear split is summable.**

The weight is now the *difference* `⟨k,η⟩^{q} − ⟨k−l, η−tl⟩^{q}`, whose first term is a constant of
the lattice sum and whose second is absorbed by the same envelope as `h1`.  So the majorant is
`(⟨k,η⟩^{q} + 1)·S` — no cancellation is used, and none is needed for summability.

Faithfulness: exact (`Limit.CancelLicense`'s `h2` field, derived; no source label). -/
theorem summable_commShear_of_envBound {t q : ℝ} (hq : 0 ≤ q) {E : LatticeVec d → Fin d → ℂ}
    {g : MixedCoeffField d d} {S : ℝ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hg : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ q * ‖g k η‖ ≤ S)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l) := by
  classical
  refine summable_sum (s := (Finset.univ : Finset (Fin d)))
    (f := fun (j : Fin d) (l : LatticeVec d) =>
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)) fun j _ => ?_
  refine Summable.of_norm_bounded
    (g := fun l : LatticeVec d =>
      ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖ * ((mixedBracket k η ^ q + 1) * S)))
    ((hE j).mul_right _) ?_
  intro l
  set k' : LatticeVec d := k - l with hk'
  set η' : EuclideanSpace ℝ (Fin d) := η - t • latticeToEuclidean l with hη'
  have hb : (0 : ℝ) < mixedBracket k' η' := mixedBracket_pos k' η'
  have hbq : (0 : ℝ) ≤ mixedBracket k' η' ^ q := Real.rpow_nonneg hb.le q
  have hbq1 : (1 : ℝ) ≤ mixedBracket k' η' ^ q := one_le_mixedBracket_rpow hq k' η'
  have hkq : (0 : ℝ) ≤ mixedBracket k η ^ q :=
    Real.rpow_nonneg (mixedBracket_nonneg k η) q
  have hgS : mixedBracket k' η' ^ q * ‖g k' η'‖ ≤ S := hg k' η'
  have hg0 : ‖g k' η'‖ ≤ S := by nlinarith [norm_nonneg (g k' η')]
  have hw : ‖((mixedBracket k η ^ q - mixedBracket k' η' ^ q : ℝ) : ℂ)‖
      = |mixedBracket k η ^ q - mixedBracket k' η' ^ q| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hdiff : |mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖
      ≤ (mixedBracket k η ^ q + 1) * S := by
    have habs : |mixedBracket k η ^ q - mixedBracket k' η' ^ q|
        ≤ mixedBracket k η ^ q + mixedBracket k' η' ^ q := by
      rw [abs_sub_le_iff]
      constructor <;> nlinarith
    have hsplit : (mixedBracket k η ^ q + mixedBracket k' η' ^ q) * ‖g k' η'‖
        ≤ (mixedBracket k η ^ q + 1) * S := by
      nlinarith [norm_nonneg (g k' η')]
    exact le_trans (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) hsplit
  have hnn : (0 : ℝ) ≤ ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ q - mixedBracket k' η' ^ q : ℝ) : ℂ) * g k' η'‖
      = ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
          * (|mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖) := by
        rw [norm_mul, norm_mul, norm_mul, hw]; ring
    _ ≤ ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖ * ((mixedBracket k η ^ q + 1) * S) :=
        mul_le_mul_of_nonneg_left hdiff hnn
    _ = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖ * ((mixedBracket k η ^ q + 1) * S)) := by
        ring

/-! ## The equilibrium term, from homogeneity alone -/

/-- **The equilibrium shear is summable unconditionally**, because the equilibrium is homogeneous
in position.

`UnregProfileSolution.hf0hom` says `f̂⁰_β(k, ·) = 0` for every `k ≠ 0`, so
`(∇_v f̂⁰)_α^j(k − l, ·)` vanishes for every `l ≠ k` and the lattice sum reduces to the single term
`l = k`.  No field data, no size data, no horizon and no bound on `η` enters — which is what makes
the three `∇_v f̂⁰` slots of `Limit.UnregDiffLicense` free.

Faithfulness: exact (helper; no source label). -/
theorem shearSummable_gradVCoeff_of_zeroMode (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (hf0hom : ∀ (β : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β k η = 0) :
    ShearSummable t E (gradVCoeff f0 α) := by
  classical
  intro k η j
  refine summable_of_ne_finset_zero (s := ({k} : Finset (LatticeVec d))) ?_
  intro l hl
  have hne : k - l ≠ 0 := sub_ne_zero_of_ne fun hkl => hl (by simp [hkl])
  rw [gradVCoeff_apply, hf0hom α (k - l) hne, hf0hom (α - Pi.single j 1) (k - l) hne]
  ring

end

end Limit

end LandauDamping
