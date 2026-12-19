import LandauDamping.Limit.AdmissibleWitness
import LandauDamping.Limit.EpsilonLimit.Instance

/-!
# R8 follow-up — `EpsilonLimitSetup` is not an empty type

`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-inhabitation` observes that every theorem
of the epsilon-limit layer is a statement *about* a term of `Limit.EpsilonLimitSetup P`, and that
no declaration in the tree exhibits one — so an axiom audit on any of those theorems is clean for
the same reason an unsatisfiable hypothesis block is.

This module answers the strict half of that question: the field list is **not contradictory**.
`Limit.nonempty_epsilonLimitEquationSetup` exhibits a term at every parameter set with
`d < 2⌊m⌋`, on every horizon.

## ⚠ What this witness does and does not say

**Degenerate by design, exactly like `Limit.scatteringData_zero`.** The witness is the vanishing
profile at the vanishing potential and the vanishing equilibrium; the bundled constants are
`M = 0`, `C_W = 1`, `γ = 1`. It certifies that `Limit.EpsilonLimitSetup` and
`Limit.EpsilonLimitEquationSetup` have inhabitants, so no theorem quantified over one of them is
vacuous in the logical sense — and it says **nothing whatever** about Landau damping, because every
quantity it bounds is zero.

The mathematically substantive inhabitation is `Limit.exists_epsilonLimitEquationSetup_of_classes`
(`Limit/EpsilonLimit/Instance.lean`), which builds the bundle at the *constructed* regularized
solutions of `eq:reg-profile` from the admissible classes. That one is still conditional on the
epsilon-uniform analytic licence `Limit.RegClassResidual`; read that module's docstring. **Nothing
here discharges it, and no headline may cite this module as evidence that the epsilon-limit results
are unconditional.**

`run_acceleration.md` §7 records twice that an all-zero family satisfying a bundle is the standard
way an inhabitation claim becomes worthless. That is precisely the status of this module: it is a
consistency check on the field list, filed where the register asks for it.

## Main results

* `Limit.nonempty_epsilonLimitSetup`, `Limit.nonempty_epsilonLimitEquationSetup`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## Values of the P15 functionals at the vanishing coefficient field -/

/-- The uncurried vanishing fibre is the zero coefficient function. -/
theorem mixedCoeffUncurry_zero_fun :
    mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
      = (0 : CoeffIndex d d → ℂ) := rfl

/-- `‖·‖_{X_low}` vanishes at the vanishing family, at every Sobolev order. -/
theorem xlowNorm_zero_fun (P : LDParameters d) (q : ℝ) :
    xlowNorm P q (fun _ : Fin d → ℕ => (0 : CoeffIndex d d → ℂ)) = 0 :=
  Finset.sum_eq_zero fun _ _ => sobolevNormQ_zero_field q

/-- The Gevrey surrogate norm vanishes at the vanishing coefficient field, at every time. -/
theorem gevreyNormB_zero_fun (P : LDParameters d) (t : ℝ) :
    gevreyNormB P t (0 : CoeffIndex d d → ℂ) = 0 := by
  simp [gevreyNormB]

/-- The mixed `ℓ¹_k L²_η` norm vanishes at the vanishing fibre. -/
theorem l1L2Norm_zero_fun :
    l1L2Norm (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) = 0 := by
  simp [l1L2Norm]

/-- `‖·‖_{X_mid}` vanishes at the vanishing family. -/
theorem xmidNorm_zero_fun (P : LDParameters d) (q0 : ℝ) :
    xmidNorm P q0 (fun _ : Fin d → ℕ => (0 : CoeffIndex d d → ℂ)) = 0 :=
  xlowNorm_zero_fun P (pmidOf q0 d)

/-- The vanishing fibre carries the `S3RegX` regularity bundle at every order. -/
theorem S3RegX_zero_fun (q : ℕ) : S3RegX q (fun _ : X d => (0 : ℂ)) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · intro beta _
    rw [iteratedCoordDerivX_zero_fun]
    simp
  · intro beta _
    rw [iteratedCoordDerivX_zero_fun]
    simp

/-- The Sobolev multiplier of the vanishing fibre vanishes. -/
theorem sobolevMulCoeff_zero_fun (q : ℝ) :
    sobolevMulCoeff q (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
      = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ) := by
  funext k eta
  simp [sobolevMulCoeff]

/-- The coefficient pairing vanishes when its left slot does. -/
theorem coeffPairing_zero_left (b : MixedCoeffField d d) :
    coeffPairing (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) b = 0 := by
  simp [coeffPairing]

/-! ## The residual class data at the vanishing profile -/

/-- **`Limit.RegClassResidual` at the vanishing profile and the vanishing equilibrium, with
`M = 0`.** Every one of its fourteen clauses is a size, regularity, measurability or finiteness
statement, and all of them are trivial when the family is identically zero. -/
theorem regClassResidual_zero (P : LDParameters d) {eps q0 T : ℝ} (W : LatticeVec d → ℂ)
    (S : RegProfileSolution P eps W)
    (ha : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      S.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
    (hzf0 : ∀ alpha : Fin d → ℕ,
      S.f0 alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) :
    RegClassResidual P eps W q0 T 0 S := by
  have hfam : ∀ t : ℝ, (fun alpha : Fin d → ℕ => mixedCoeffUncurry (S.a t alpha))
      = fun _ : Fin d → ℕ => (0 : CoeffIndex d d → ℂ) := by
    intro t
    funext alpha
    rw [ha t alpha, mixedCoeffUncurry_zero_fun]
  have hf0fam : (fun alpha : Fin d → ℕ => mixedCoeffUncurry (S.f0 alpha))
      = fun _ : Fin d → ℕ => (0 : CoeffIndex d d → ℂ) := by
    funext alpha
    rw [hzf0 alpha, mixedCoeffUncurry_zero_fun]
  refine
    { hbconj := ?_, hL2 := ?_, hL2Top := ?_, hfin := ?_,
      hfinTop := ?_, hboundMid := ?_, hbound := ?_, hl1L2 := ?_,
      hf0 := ?_, hf0meas := ?_, hf0bound := ?_, hf0boundOne := ?_, hener := ?_,
      henerTop := ?_ }
  · intro t _ k eta
    simp [ha t 0]
  · intro t _ k alpha _
    simp [ha t alpha]
  · intro t _ k alpha _
    simp [ha t alpha]
  · intro t _ alpha _
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero, weightedCoeffSq_zero]
    exact ⟨ENNReal.zero_ne_top, ENNReal.zero_ne_top⟩
  · intro t _ alpha _
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top
  · intro t _
    rw [hfam t, xmidNorm_zero_fun]
  · intro t _
    rw [hfam t, xlowNorm_zero_fun]
  · intro t _ alpha _
    rw [ha t alpha, l1L2Norm_zero_fun]
    exact ENNReal.zero_ne_top
  · intro alpha _
    rw [hzf0 alpha, l1L2Norm_zero_fun, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ⟨ENNReal.zero_ne_top, ENNReal.zero_ne_top⟩
  · intro alpha
    rw [hzf0 alpha, mixedCoeffUncurry_zero_fun]
    exact aestronglyMeasurable_const
  · rw [hf0fam, xmidNorm_zero_fun]
  · rw [hf0fam, xlowNorm_zero_fun]
  · intro t _
    refine le_of_eq (Finset.sum_eq_zero fun alpha _ => ?_)
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, gevreyNormB_zero_fun]
  · intro t _
    refine le_of_eq (Finset.sum_eq_zero fun alpha _ => ?_)
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, gevreyNormB_zero_fun]

/-! ## The remaining two analytic slots at the vanishing profile -/

/-- **`Limit.RegEnergyInput` at a vanishing pair.** The squared difference energy is the constant
zero function and the pairing that names its derivative has a vanishing left slot, so the clause is
`hasDerivAt_const`. -/
theorem regEnergyInput_zero (P : LDParameters d) {eps eps' q0 T : ℝ} (W : LatticeVec d → ℂ)
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W)
    (ha : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      S.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
    (ha' : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      S'.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) :
    RegEnergyInput P W q0 T S S' := by
  constructor
  · have hz : (fun t => sqXlow P q0 (S.a t - S'.a t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t
      have hzero : mixedCoeffUncurry (0 : MixedCoeffField d d)
          = (0 : CoeffIndex d d → ℂ) := rfl
      simp [sqXlow_def, Pi.sub_apply, ha, ha', hzero]
    rw [hz]
    exact continuousOn_const
  intro t _ alpha _
  have hdiff : ∀ s : ℝ, (S.a s - S'.a s) alpha
      = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ) := by
    intro s
    funext k eta
    simp [Pi.sub_apply, ha s alpha, ha' s alpha]
  have hL : (fun s : ℝ =>
      sobolevNormQ q0 (mixedCoeffUncurry ((S.a s - S'.a s) alpha)) ^ 2)
      = fun _ : ℝ => (0 : ℝ) := by
    funext s
    rw [hdiff s, mixedCoeffUncurry_zero_fun, sobolevNormQ_zero_field]
    ring
  rw [hL, hdiff t, sobolevMulCoeff_zero_fun, coeffPairing_zero_left]
  simpa using hasDerivAt_const t (0 : ℝ)

/-- **The regularized right-hand side vanishes along a vanishing solution**, on the forward
half-line where the structure records its equation. Read off the equation itself: a constant
trajectory has derivative `0`, and the derivative of a function at a point is unique. -/
theorem regProfileRhs_eq_zero_of_zero_solution (P : LDParameters d) {eps : ℝ}
    (W : LatticeVec d → ℂ) (S : RegProfileSolution P eps W)
    (ha : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      S.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    regProfileRhs eps W S.f0 t (S.a t) alpha k eta = 0 := by
  have h1 : HasDerivAt (fun s => S.a s alpha k eta)
      (regProfileRhs eps W S.f0 t (S.a t) alpha k eta) t := by
    simpa only [regProfileRhs_apply] using S.heqn t ht alpha halpha k eta
  have hconstfun : (fun s : ℝ => S.a s alpha k eta) = fun _ : ℝ => (0 : ℂ) := by
    funext s
    rw [ha s alpha]
  have h2 : HasDerivAt (fun s => S.a s alpha k eta) 0 t := by
    rw [hconstfun]
    exact hasDerivAt_const t (0 : ℂ)
  exact h1.unique h2

/-! ## The witness

The vanishing equilibrium's admissibility is already landed as `Limit.equilibriumClass_zero`
(`Limit/AdmissibleWitness.lean`), where it exists as a *warning* about class-quantified headlines;
it is reused here rather than restated. -/

/-- **`Limit.EpsilonLimitEquationSetup P` is inhabited**, at every parameter set with
`d < 2⌊m⌋` and on every horizon `T ≥ 0`.

The witness is the vanishing profile at the vanishing potential and the vanishing equilibrium, with
`q₀ = d + 1`, `C_W = γ = 1` and `M = 0`. Its purpose is to certify that the forty-odd clauses
bundled by `Limit.EpsilonLimitSetup` and its equation extension are jointly satisfiable — so that
no theorem quantified over one of them is vacuous — and **nothing else**: every quantity it bounds
is zero, and the module docstring says why it must not be read as evidence about damping.

Faithfulness: exact (inhabitation; no source label). -/
theorem nonempty_epsilonLimitEquationSetup (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {T : ℝ} (hT0 : 0 ≤ T) :
    Nonempty (EpsilonLimitEquationSetup P) := by
  classical
  choose S hSa hSf0 using fun eps : ℝ =>
    regProfileSolution_of_zeroMode P eps (fun _ : LatticeVec d => (0 : ℂ))
      (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d))
      (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d))
      isVelocityMomentFamily_zero (fun _ => aestronglyMeasurable_const)
      (fun _ _ _ _ => rfl) isVelocityMomentFamily_zero (fun _ _ _ _ => rfl)
  have ha : ∀ (eps t : ℝ) (alpha : Fin d → ℕ),
      (S eps).a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ) := by
    intro eps t alpha
    rw [hSa eps]
  have hzf0 : ∀ (eps : ℝ) (alpha : Fin d → ℕ),
      (S eps).f0 alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ) := by
    intro eps alpha
    rw [hSf0 eps]
  have hq0 : q0Admissible P ((d : ℝ) + 1) := q0Admissible_dPlusOne P
  have hN : ((d + 2 : ℕ) : ℝ) = ((d : ℝ) + 1) + 1 := by push_cast; ring
  have hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖(fun _ : LatticeVec d => (0 : ℂ)) k‖ ≤ 1 * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    intro k _
    simp only [norm_zero, one_mul]
    exact Real.rpow_nonneg (latticeNorm_nonneg k) _
  have hWconj : ∀ l : LatticeVec d,
      (fun _ : LatticeVec d => (0 : ℂ)) (-l)
        = (starRingEnd ℂ) ((fun _ : LatticeVec d => (0 : ℂ)) l) := by
    intro l
    simp
  have Cfam : ∀ eps : ℝ, 0 < eps →
      RegClass P eps (fun _ : LatticeVec d => (0 : ℂ)) ((d : ℝ) + 1) T 0 1 1 (d + 2) (S eps) := by
    intro eps heps
    refine regClass_of_globalData P heps hq hq0 hN one_pos le_rfl hW hWconj ?_ ?_ ?_ ?_
      (regClassResidual_zero P (fun _ : LatticeVec d => (0 : ℂ)) (S eps) (ha eps) (hzf0 eps))
    · intro t _
      simp only [hSa eps]
      exact isVelocityMomentFamily_zero
    · intro t _ k
      simp only [ha eps t 0]
      exact contDiff_const
    · intro t _ k
      simp only [ha eps t 0, mul_zero]
      exact S3RegX_zero_fun _
    · intro t _ k
      simp only [ha eps t 0, mul_zero]
      exact S3RegX_zero_fun _
  have henergyFam : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P (fun _ : LatticeVec d => (0 : ℂ)) ((d : ℝ) + 1) T (S eps) (S eps') :=
    fun eps eps' _ _ =>
      regEnergyInput_zero P (fun _ : LatticeVec d => (0 : ℂ)) (S eps) (S eps') (ha eps) (ha eps')
  refine ⟨{ toEpsilonLimitSetup :=
              epsilonLimitSetupOf P S Cfam henergyFam hSf0 (fun eps _ alpha => ha eps 0 alpha)
                hT0 (le_refl (regRemConst d P ((d : ℝ) + 1) 0 1 1 (d + 2)))
            equil := ?_
            rhs_intervalIntegrable := ?_ }⟩
  · change EquilibriumClass P (fun _ : LatticeVec d => (0 : ℂ)) 1 ((S 0).f0)
    rw [hSf0 0]
    exact equilibriumClass_zero P (fun _ : LatticeVec d => (0 : ℂ))
  · intro eps heps t ht alpha halpha k eta
    have hzz : ∀ s : ℝ, 0 ≤ s →
        regProfileRhs eps (fun _ : LatticeVec d => (0 : ℂ)) ((S eps).f0) s ((S eps).a s)
            alpha k eta = 0 :=
      fun s hs => regProfileRhs_eq_zero_of_zero_solution P
        (fun _ : LatticeVec d => (0 : ℂ)) (S eps) (ha eps) hs halpha k eta
    have hbase : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 t := intervalIntegrable_const
    refine hbase.congr ?_
    rw [Set.uIoc_of_le ht.1]
    intro s hs
    exact (hzz s hs.1.le).symm

/-- **`Limit.EpsilonLimitSetup P` is inhabited** — the base half of
`Limit.nonempty_epsilonLimitEquationSetup`, with the same disclosure.

Faithfulness: exact (inhabitation; no source label). -/
theorem nonempty_epsilonLimitSetup (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {T : ℝ} (hT0 : 0 ≤ T) :
    Nonempty (EpsilonLimitSetup P) :=
  (nonempty_epsilonLimitEquationSetup P hq hT0).map EpsilonLimitEquationSetup.toEpsilonLimitSetup

end

end Limit

end LandauDamping
