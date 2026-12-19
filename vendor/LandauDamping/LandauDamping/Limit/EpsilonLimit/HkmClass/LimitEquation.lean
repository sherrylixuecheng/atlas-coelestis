import LandauDamping.Limit.EpsilonLimit.HkmClass.EquationDeriv
import LandauDamping.Limit.EpsilonLimit.HkmClass.Naming
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentGevrey
import LandauDamping.Limit.EpsilonLimit.JointRegularity.Uniform

/-!
# R9 item (c) — `eq:unreg-profile` at every retained moment of the `ε` limit

`MATH-R9-limit-class-membership`'s restatement lists three remaining obstacles, of which (c) is
"the per-moment equation at `α ≠ 0`, still the hardest".  This module lands it, at the truncated
order the same entry's sixth-attempt arithmetic identified as sufficient.

## What is assembled here

`HkmClass/EquationDeriv.lean` reduces the per-moment equation to five inputs.  Four are already in
the tree at the `ε` limit:

* the `α = 0` equation — `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep`, transported to the
  moment family by `EpsilonLimitSetup.limitMomentRep_zero`;
* the naming identity — `EpsilonLimitSetup.hasFDerivAt_limitMomentRep`, restricted to a coordinate
  line;
* a sup bound on the retained moments — `EpsilonLimitSetup.norm_limitMomentRep_gevrey_le` with the
  exponential discarded and the amplitude read at the initial time;
* the field's `ℓ¹` mass on the lattice — `norm_bareFieldCoeff_le_of_gevrey` at the horizon-uniform
  Gevrey pair, against `summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`.

The fifth is **not** in the tree and is carried as a hypothesis: the equilibrium's *higher* velocity
moments.  `Limit.EquilibriumClass` controls `f̂⁰` and its first derivative only (`hf0dec`, `hG0bd`),
and `ass:P07-f0` (`hf0vel`) is a naming identity that supplies neither differentiability nor a
size bound at order `≥ 2`.  Every term of `eq:unreg-profile` at index `γ` reads
`(∇_v f̂⁰)_γ`, so the equation at `γ ≠ 0` cannot be stated, let alone proved, without them.  The two
hypotheses `hf0bd` and `hf0line` are exactly that gap, made visible in the signature; they are
satisfied by every Gaussian equilibrium and are conditions on the *datum*, not on the solution.
See `MATH-R9-equilibrium-higher-moments`.

## The budget

Two orders are in play and both are conditions on the parameters.  `q` is the Sobolev trace order
of the naming identity (`d < 2q`), and `N` is the order to which the equation is obtained; the
constraint is `N + q ≤ ⌊P.m⌋`, and the conclusion runs at every `|γ| + 1 ≤ N`.  Reading `N` at the
value `q_trace + 1` with `q_trace = ⌊d/2⌋ + 1` gives the truncated range the energy argument of
`MATH-R9-order-zero-gronwall` needs, at the cost `⌊P.m⌋ ≥ q_trace + 1 + q` the register already
records.

Interval and regime: the open horizon `(0, T)`, every lattice mode, every velocity frequency.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The horizon-uniform sup bound at a retained moment -/

/-- The Gevrey sup amplitude at a retained moment is largest at the initial time.
`Uniform.lean`'s `gevreySupConst_le_zero` at a general trace order. -/
theorem gevreyMomentSupConst_le_zero (P : LDParameters d) {q : ℕ} {t M : ℝ} (ht : 0 ≤ t)
    (hM : 0 ≤ M) : gevreyMomentSupConst d P q t M ≤ gevreyMomentSupConst d P q 0 M := by
  have hmu : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hle : lam P t ≤ lam P 0 := lam_le_lam_of_le P ht
  have hCsup : Csup d q (lam P t) P.s (gevreySupOrder d P)
      ≤ Csup d q (lam P 0) P.s (gevreySupOrder d P) :=
    Csup_mono_mu d q hmu hle P.s (gevreySupOrder_pos P).le
  exact mul_le_mul_of_nonneg_right hCsup hM

/-- **A single sup bound for every retained limiting moment, on the whole horizon.**

The Gevrey bound with the exponential discarded and the amplitude read at the initial time.  This
is `hAbd` of `HkmClass/RhsLineDeriv.lean`, and the only property of it that matters downstream is
that the right-hand side mentions neither `t`, nor `k`, nor `η`, nor `β`. -/
theorem EpsilonLimitSetup.norm_limitMomentRep_le_horizon {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.limitMomentRep beta t k eta‖ ≤ gevreyMomentSupConst d P q 0 D.M := by
  refine le_trans (D.norm_limitMomentRep_gevrey_le ht hq hbeta k eta) ?_
  have hexp : Real.exp (-(lam P t * mixedBracket k eta ^ P.s)) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have hbr : (0 : ℝ) ≤ mixedBracket k eta ^ P.s :=
      (Real.rpow_pos_of_pos (mixedBracket_pos k eta) P.s).le
    have := mul_nonneg (lam_pos P t).le hbr
    linarith
  have hamp0 : (0 : ℝ) ≤ gevreyMomentSupConst d P q t D.M :=
    gevreyMomentSupConst_nonneg d P hq t D.M_nonneg
  calc gevreyMomentSupConst d P q t D.M * Real.exp (-(lam P t * mixedBracket k eta ^ P.s))
      ≤ gevreyMomentSupConst d P q t D.M * 1 := mul_le_mul_of_nonneg_left hexp hamp0
    _ = gevreyMomentSupConst d P q t D.M := by ring
    _ ≤ gevreyMomentSupConst d P q 0 D.M := gevreyMomentSupConst_le_zero P ht.1 D.M_nonneg

/-! ## The field's `ℓ¹` mass on the lattice, uniformly on the horizon -/

/-- The lattice profile the bare field coefficient is dominated by, at the horizon-uniform Gevrey
rate. -/
def limitFieldProfile (P : LDParameters d) (T : ℝ) (l : LatticeVec d) : ℝ :=
  latticeNorm l * Real.exp (-(lam P T * latticeBracket l ^ P.s))

theorem limitFieldProfile_nonneg (P : LDParameters d) (T : ℝ) (l : LatticeVec d) :
    0 ≤ limitFieldProfile P T l :=
  mul_nonneg (latticeNorm_nonneg l) (Real.exp_pos _).le

theorem summable_limitFieldProfile (P : LDParameters d) (T : ℝ) :
    Summable (limitFieldProfile P T) :=
  summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (lam_pos P T) (s_pos P)

/-- **The horizon-uniform `ℓ¹` mass of the bare field coefficient of the `ε` limit.** -/
def limitFieldMass {P : LDParameters d} (D : EpsilonLimitSetup P) : ℝ :=
  (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) * (∑' l : LatticeVec d, limitFieldProfile P D.T l)

theorem limitFieldMass_nonneg {P : LDParameters d} (D : EpsilonLimitSetup P) :
    0 ≤ limitFieldMass D := by
  have hq : d < 2 * Nat.floor P.m := (D.C 1 one_pos).hq
  have h1 : (0 : ℝ) ≤ (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) :=
    mul_nonneg (Nat.cast_nonneg d)
      (mul_nonneg (D.C 1 one_pos).hCW.le (gevreySupConst_nonneg d P hq 0 D.M_nonneg))
  have h2 : (0 : ℝ) ≤ ∑' l : LatticeVec d, limitFieldProfile P D.T l :=
    tsum_nonneg fun l => limitFieldProfile_nonneg P D.T l
  exact mul_nonneg h1 h2

/-- The bare field coefficient of the `ε` limit is dominated by the lattice profile, at every
horizon time and with a `t`-free right-hand side. -/
theorem EpsilonLimitSetup.norm_bareFieldCoeff_limitCoeffRep_le_profile {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (l : LatticeVec d)
    (j : Fin d) :
    ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖
      ≤ D.C_W * gevreySupConst d P 0 D.M * limitFieldProfile P D.T l := by
  have hC := D.C 1 one_pos
  have hCa : (0 : ℝ) ≤ gevreySupConst d P 0 D.M :=
    gevreySupConst_nonneg d P hC.hq 0 D.M_nonneg
  have hbase := norm_bareFieldCoeff_le_of_gevrey hC.hgam hC.hCW.le hC.hW hCa
    (fun m xi => D.norm_limitCoeffRep_gevrey_le_horizon ht m xi) t l j
  refine hbase.trans ?_
  have hbr : latticeBracket l ≤ mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) :=
    latticeBracket_le_mixedBracket_onLine t l
  have hbr0 : (0 : ℝ) ≤ latticeBracket l := le_trans zero_le_one (one_le_latticeBracket l)
  have hrpow : latticeBracket l ^ P.s
      ≤ mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ P.s :=
    Real.rpow_le_rpow hbr0 hbr (s_pos P).le
  have hexp : Real.exp (-(lam P D.T
        * mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ P.s))
      ≤ Real.exp (-(lam P D.T * latticeBracket l ^ P.s)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hrpow (lam_pos P D.T).le
    linarith
  rw [limitFieldProfile]
  have hfac : (0 : ℝ) ≤ D.C_W * gevreySupConst d P 0 D.M := mul_nonneg hC.hCW.le hCa
  have hln : (0 : ℝ) ≤ latticeNorm l := latticeNorm_nonneg l
  have hmul : latticeNorm l
        * Real.exp (-(lam P D.T
          * mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ P.s))
      ≤ latticeNorm l * Real.exp (-(lam P D.T * latticeBracket l ^ P.s)) :=
    mul_le_mul_of_nonneg_left hexp hln
  exact mul_le_mul_of_nonneg_left hmul hfac

/-- The `j`-summed field coefficient is summable on the lattice, at every horizon time. -/
theorem EpsilonLimitSetup.summable_bareFieldCoeff_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    Summable fun l : LatticeVec d =>
      ∑ j : Fin d, ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖ := by
  refine Summable.of_nonneg_of_le (fun l => Finset.sum_nonneg fun j _ => norm_nonneg _)
    (f := fun l : LatticeVec d =>
      (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) * limitFieldProfile P D.T l) ?_ ?_
  · intro l
    calc ∑ j : Fin d, ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖
        ≤ ∑ _j : Fin d, D.C_W * gevreySupConst d P 0 D.M * limitFieldProfile P D.T l :=
          Finset.sum_le_sum fun j _ =>
            D.norm_bareFieldCoeff_limitCoeffRep_le_profile ht l j
      _ = (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) * limitFieldProfile P D.T l := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · exact (summable_limitFieldProfile P D.T).mul_left _

/-- The `ℓ¹` mass of the field coefficient is bounded by `limitFieldMass`, uniformly on the
horizon. -/
theorem EpsilonLimitSetup.tsum_bareFieldCoeff_limitCoeffRep_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    (∑' l : LatticeVec d, ∑ j : Fin d, ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖)
      ≤ limitFieldMass D := by
  have hle : ∀ l : LatticeVec d,
      (∑ j : Fin d, ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖)
        ≤ (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) * limitFieldProfile P D.T l := by
    intro l
    calc ∑ j : Fin d, ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖
        ≤ ∑ _j : Fin d, D.C_W * gevreySupConst d P 0 D.M * limitFieldProfile P D.T l :=
          Finset.sum_le_sum fun j _ =>
            D.norm_bareFieldCoeff_limitCoeffRep_le_profile ht l j
      _ = (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) * limitFieldProfile P D.T l := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum := D.summable_bareFieldCoeff_limitCoeffRep ht
  have hmaj : Summable fun l : LatticeVec d =>
      (d : ℝ) * (D.C_W * gevreySupConst d P 0 D.M) * limitFieldProfile P D.T l :=
    (summable_limitFieldProfile P D.T).mul_left _
  rw [limitFieldMass, ← tsum_mul_left]
  exact hsum.tsum_le_tsum hle hmaj

/-! ## The naming identity along a coordinate line -/

/-- **The naming identity of `HkmClass/Naming.lean`, restricted to a velocity coordinate line.**

`hasFDerivAt_limitMomentRep` is a Fréchet statement on the sup-normed carrier `X d`; every consumer
in `HkmClass/EquationDeriv.lean` needs it as a one-dimensional derivative along
`r ↦ η + r·e_i` in the Euclidean fibre.  The two carriers are the same vector space with two norms,
so the transport is the chain rule through the re-norming and costs nothing. -/
theorem EpsilonLimitSetup.hasDerivAt_limitMomentRep_line {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + 1 + q ≤ Nat.floor P.m) (i : Fin d) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ) :
    HasDerivAt (fun r : ℝ => D.limitMomentRep beta t k (xi + r • EuclideanSpace.single i (1 : ℝ)))
      (Complex.I * D.limitMomentRep (beta + Pi.single i 1) t k
        (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau := by
  classical
  have hxL : ∀ r : ℝ,
      xToEuclidean (euclideanToX xi + r • (Pi.single i (1 : ℝ) : X d))
        = xi + r • EuclideanSpace.single i (1 : ℝ) := by
    intro r
    have h1 : xToEuclidean (euclideanToX xi + r • (Pi.single i (1 : ℝ) : X d))
        = xToEuclidean (euclideanToX xi) + r • EuclideanSpace.single i (1 : ℝ) := rfl
    rw [h1, xToEuclidean_euclideanToX]
  have hLderiv : ∀ r : ℝ,
      HasDerivAt (fun r' : ℝ => euclideanToX xi + r' • (Pi.single i (1 : ℝ) : X d))
        (Pi.single i (1 : ℝ) : X d) r := by
    intro r
    have h1 : HasDerivAt (fun r' : ℝ => r' • (Pi.single i (1 : ℝ) : X d))
        (Pi.single i (1 : ℝ) : X d) r := by
      simpa using (hasDerivAt_id r).smul_const (Pi.single i (1 : ℝ) : X d)
    exact h1.const_add (euclideanToX xi)
  have hfd := D.hasFDerivAt_limitMomentRep hq ht hbeta k
    (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d))
  have hcomp := hfd.comp_hasDerivAt tau (hLderiv tau)
  have hval : D.limitMomentFDeriv beta t k
        (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d)) (Pi.single i (1 : ℝ))
      = Complex.I * D.limitMomentRep (beta + Pi.single i 1) t k
          (xToEuclidean (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d))) := by
    have hcd := congrFun (D.coordDerivX_limitMomentRep hq ht hbeta k i)
      (euclideanToX xi + tau • (Pi.single i (1 : ℝ) : X d))
    rw [CoordSobolev.coordDerivX_def, hfd.fderiv] at hcd
    exact hcd
  rw [hval, hxL tau] at hcomp
  have hfun : (fun r : ℝ => D.limitMomentRep beta t k (xi + r • EuclideanSpace.single i (1 : ℝ)))
      = (fun z : X d => D.limitMomentRep beta t k (xToEuclidean z))
        ∘ (fun r' : ℝ => euclideanToX xi + r' • (Pi.single i (1 : ℝ) : X d)) := by
    funext r
    simp only [Function.comp_apply, hxL r]
  rw [hfun]
  exact hcomp

/-! ## The `α = 0` equation, transported to the moment family -/

/-- `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` read at `limitMomentRep 0`, with the
right-hand side spelled as `unregProfileRhs` of the moment family.

Both spellings read the family only through its zeroth member (`unregQuad_zero`), so the transport
is `limitMomentRep_zero` and nothing else. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_zero {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep 0 r k eta)
      (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) 0 k eta) t := by
  classical
  have htIcc : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self ht
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      D.toEpsilonLimitSetup.limitMomentRep 0 s = D.toEpsilonLimitSetup.limitCoeffRep s :=
    fun s hs => D.toEpsilonLimitSetup.limitMomentRep_zero hq hq0 hs
  have hbase := D.hasDerivAt_limitCoeffRep ht k eta
  have hev : (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep 0 r k eta)
      =ᶠ[𝓝 t] fun r : ℝ => D.toEpsilonLimitSetup.limitCoeffRep r k eta := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) ?_
    intro s hs
    show D.toEpsilonLimitSetup.limitMomentRep 0 s k eta
      = D.toEpsilonLimitSetup.limitCoeffRep s k eta
    rw [hzero s (Set.Ioo_subset_Icc_self hs)]
  have hval : unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) 0 k eta
      = -(shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
            (D.toEpsilonLimitSetup.limitCoeffRep t) t)
          (gradVCoeff D.toEpsilonLimitSetup.f0 0)) k eta
        - unregQuad D.toEpsilonLimitSetup.W t
            (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) 0 k eta := by
    rw [unregProfileRhs_apply, unregQuad_zero, unregQuad_zero, hzero t htIcc]
  rw [hval]
  exact hbase.congr_of_eventuallyEq hev

end

end Limit

end LandauDamping
