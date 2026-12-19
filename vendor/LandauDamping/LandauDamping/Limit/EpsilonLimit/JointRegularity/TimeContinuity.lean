import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeDeriv

/-!
# R8 Stage 2i — joint continuity of `(t, η) ↦ â₀(t, k, η)`

The register entry `MATH-R8-time-derivative-decay` names **two** shortfalls with one root.  The
first — no size bound on `∂_t â₀` — is closed by `RhsLimit.lean`.  This module closes the second:

> continuity of `∂_t F` would need continuity of `t ↦ unregProfileRhs(t, k, η)`, whose terms
> evaluate `â₀` at the *moving* points `(ℓ, tℓ)` and `(k − ℓ, η − tℓ)`, i.e. it needs the **joint**
> continuity of `(t, η) ↦ â₀(t, k, η)` […] no equicontinuity bridges them, because a modulus in `t`
> uniform in `η` is again a bound on `∂_t â₀`.

That is exactly right, and the missing modulus is now available: the horizon-uniform bound
`‖unregProfileRhs …‖ ≤ C′` makes `t ↦ â₀(t, k, η)` Lipschitz with a constant **independent of
`η`** (mean value inequality on the convex interval `(0,T)`).  Lipschitz-in-`t` uniformly in `η`
plus continuity in `η` at each frozen `t` is joint continuity — the elementary two-term estimate
`continuousOn_uncurry_of_lipschitz` below — and `RegClass` already supplies the second half
(`EpsilonLimitSetup.continuous_limitCoeffRep_freq`).

The interval is the open horizon, because that is where the equation, hence the modulus, lives.

Interval and regime: `(0, T)` in the time, all of `ℝ^d` in the velocity frequency, every lattice
mode.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Lipschitz in one slot, continuous in the other -/

/-- **A modulus in the first variable uniform in the second, plus continuity in the second, is
joint continuity.**

The two-term estimate `‖f(t,y) − f(t₀,y₀)‖ ≤ ‖f(t,y) − f(t₀,y)‖ + ‖f(t₀,y) − f(t₀,y₀)‖`, the first
summand controlled by the uniform Lipschitz bound and the second by continuity at frozen `t₀`.

Stated at a general metric second factor and a general normed target, because nothing in it is
about coefficient fields; it is the standard fact the deferral register says is unavailable *until*
a `t`-modulus uniform in `η` exists. -/
theorem continuousOn_uncurry_of_lipschitz {β γ : Type*} [PseudoMetricSpace β]
    [NormedAddCommGroup γ] {f : ℝ → β → γ} {S : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ S, ∀ t' ∈ S, ∀ y : β, ‖f t y - f t' y‖ ≤ L * |t - t'|)
    (hcont : ∀ t ∈ S, Continuous (f t)) :
    ContinuousOn (fun p : ℝ × β => f p.1 p.2) (S ×ˢ (Set.univ : Set β)) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨delta1, hdelta1, h1⟩ :=
    Metric.continuousAt_iff.1 ((hcont p.1 hp.1).continuousAt (x := p.2)) (eps / 2) (by linarith)
  refine ⟨min delta1 (eps / (2 * (L + 1))), by positivity, ?_⟩
  intro q hq hdist
  have hd1 : dist q.1 p.1 ≤ dist q p := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist q.2 p.2 ≤ dist q p := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hlt1 : dist q.1 p.1 < eps / (2 * (L + 1)) :=
    lt_of_le_of_lt hd1 (lt_of_lt_of_le hdist (min_le_right _ _))
  have hlt2 : dist q.2 p.2 < delta1 :=
    lt_of_le_of_lt hd2 (lt_of_lt_of_le hdist (min_le_left _ _))
  have hA : dist (f q.1 q.2) (f p.1 q.2) ≤ L * dist q.1 p.1 := by
    rw [dist_eq_norm, Real.dist_eq]
    exact hlip q.1 hq.1 p.1 hp.1 q.2
  have hA' : L * dist q.1 p.1 ≤ eps / 2 := by
    have hstep : L * dist q.1 p.1 ≤ L * (eps / (2 * (L + 1))) :=
      mul_le_mul_of_nonneg_left hlt1.le hL
    have hLpos : (0 : ℝ) < L + 1 := by linarith
    have hfin : L * (eps / (2 * (L + 1))) ≤ eps / 2 := by
      have hkey : L * (eps / (2 * (L + 1))) = (L / (L + 1)) * (eps / 2) := by
        field_simp
      have hratio : L / (L + 1) ≤ 1 := by
        rw [div_le_one hLpos]
        linarith
      have hmul : (L / (L + 1)) * (eps / 2) ≤ 1 * (eps / 2) :=
        mul_le_mul_of_nonneg_right hratio (by linarith)
      rw [hkey]
      linarith
    linarith
  have hB : dist (f p.1 q.2) (f p.1 p.2) < eps / 2 := h1 hlt2
  calc dist (f q.1 q.2) (f p.1 p.2)
      ≤ dist (f q.1 q.2) (f p.1 q.2) + dist (f p.1 q.2) (f p.1 p.2) := dist_triangle _ _ _
    _ < eps := by linarith

/-! ## The `t`-modulus of the `ε`-limit representative, uniform in the frequency -/

/-- The amplitude of the right-hand side's bound is nonnegative — it dominates a norm. -/
theorem limitRhsConst_nonneg {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (hT : (0 : ℝ) ≤ D.toEpsilonLimitSetup.T) : 0 ≤ limitRhsConst D := by
  have h := D.norm_unregProfileRhs_limit_le (t := 0) ⟨le_refl 0, hT⟩ 0 0
  have hpos : (0 : ℝ) < Real.exp (-(limitRhsRate D
      * mixedBracket (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) ^ P.s)) := Real.exp_pos _
  nlinarith [norm_nonneg (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 0
    (fun _ => D.toEpsilonLimitSetup.limitCoeffRep 0) 0 0 0)]

/-- **`t ↦ â₀(t, k, η)` is Lipschitz on the open horizon, with a constant free of `k` and `η`.**

The mean value inequality `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the convex set
`(0,T)`, with the derivative supplied by `hasDerivAt_limitCoeffRep` and bounded by
`norm_unregProfileRhs_limit_le` after the Gevrey factor is discarded against `1`.

**This is the modulus the register entry says does not exist**, and it exists now for exactly the
reason recorded there: it *is* a bound on `∂_t â₀`. -/
theorem EpsilonLimitEquationSetup.norm_limitCoeffRep_sub_le {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t t' : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (ht' : t' ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.toEpsilonLimitSetup.limitCoeffRep t k eta
        - D.toEpsilonLimitSetup.limitCoeffRep t' k eta‖
      ≤ limitRhsConst D * |t - t'| := by
  have hsub : Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T
      ⊆ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T,
      HasDerivWithinAt (fun r' : ℝ => D.toEpsilonLimitSetup.limitCoeffRep r' k eta)
        (D.rhsFamily r k eta) (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) r := by
    intro r hr
    exact (D.hasDerivAt_limitCoeffRep hr k eta).hasDerivWithinAt
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T,
      ‖D.rhsFamily r k eta‖ ≤ limitRhsConst D := by
    intro r hr
    have hle := D.norm_unregProfileRhs_limit_le (hsub hr) k eta
    have hC0 : (0 : ℝ) ≤ limitRhsConst D :=
      limitRhsConst_nonneg D D.toEpsilonLimitSetup.hT0
    have hexp : Real.exp (-(limitRhsRate D * mixedBracket k eta ^ P.s)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have hbr : (0 : ℝ) ≤ mixedBracket k eta ^ P.s :=
        (Real.rpow_pos_of_pos (mixedBracket_pos k eta) P.s).le
      have := (limitRhsRate_pos D).le
      nlinarith
    have hstep : limitRhsConst D * Real.exp (-(limitRhsRate D * mixedBracket k eta ^ P.s))
        ≤ limitRhsConst D := by
      have := mul_le_mul_of_nonneg_left hexp hC0
      linarith
    exact le_trans hle hstep
  have hconv : Convex ℝ (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :=
    convex_Ioo (0 : ℝ) D.toEpsilonLimitSetup.T
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound ht' ht
  calc ‖D.toEpsilonLimitSetup.limitCoeffRep t k eta
          - D.toEpsilonLimitSetup.limitCoeffRep t' k eta‖
      ≤ limitRhsConst D * ‖t - t'‖ := hmvt
    _ = limitRhsConst D * |t - t'| := by rw [Real.norm_eq_abs]

/-- **The joint continuity the register entry records as unavailable, established.**

`(t, η) ↦ â₀(t, k, η)` is continuous on `(0,T) × ℝ^d` simultaneously, at every lattice mode.  Both
inputs are now landed: the `η`-uniform `t`-modulus above, and `RegClass`'s continuity in `η` at a
frozen time. -/
theorem EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_prod {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (k : LatticeVec d) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        D.toEpsilonLimitSetup.limitCoeffRep p.1 k p.2)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hsub : Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T
      ⊆ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self
  refine continuousOn_uncurry_of_lipschitz
    (f := fun (r : ℝ) (xi : EuclideanSpace ℝ (Fin d)) =>
      D.toEpsilonLimitSetup.limitCoeffRep r k xi)
    (limitRhsConst_nonneg D D.toEpsilonLimitSetup.hT0) ?_ ?_
  · intro t ht t' ht' xi
    exact D.norm_limitCoeffRep_sub_le ht ht' k xi
  · intro t ht
    exact D.toEpsilonLimitSetup.continuous_limitCoeffRep_freq (hsub ht) k

/-! ## The coefficient field at the two moving evaluation points -/

/-- `t ↦ â₀(t, m, η − t·ℓ)` is continuous on the open horizon — the *shifted* evaluation point of
the shear sum.  This is the composition of the joint continuity with the continuous curve
`t ↦ (t, η − t·ℓ)`, and it is the step that was impossible before. -/
theorem EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_shift {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (m : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (l : LatticeVec d) :
    ContinuousOn (fun t : ℝ => D.toEpsilonLimitSetup.limitCoeffRep t m
        (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  have hcurve : ContinuousOn (fun t : ℝ =>
      ((t, eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d)))
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :=
    (continuous_id.prodMk (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
  have hmaps : Set.MapsTo (fun t : ℝ =>
      ((t, eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d)))
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := fun t ht => ⟨ht, Set.mem_univ _⟩
  exact (D.continuousOn_limitCoeffRep_prod m).comp hcurve hmaps

/-- `t ↦ â₀(t, ℓ, t·ℓ)` is continuous on the open horizon — the *on-line* evaluation point of the
bare density trace.  Same composition, at the curve `t ↦ (t, t·ℓ)`. -/
theorem EpsilonLimitEquationSetup.continuousOn_bareTrace_time {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (l : LatticeVec d) :
    ContinuousOn (fun t : ℝ => D.toEpsilonLimitSetup.limitCoeffRep t l
        (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  have hcurve : ContinuousOn (fun t : ℝ =>
      ((t, t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d)))
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :=
    (continuous_id.prodMk (continuous_id.smul continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun t : ℝ =>
      ((t, t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d)))
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := fun t ht => ⟨ht, Set.mem_univ _⟩
  exact (D.continuousOn_limitCoeffRep_prod l).comp hcurve hmaps

/-- **The bare field coefficient is continuous in the time.**  It is the on-line trace times a
`t`-free symbol, so this is `continuousOn_bareTrace_time` scaled. -/
theorem EpsilonLimitEquationSetup.continuousOn_bareFieldCoeff_time {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (l : LatticeVec d) (j : Fin d) :
    ContinuousOn (fun t : ℝ => bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitCoeffRep t) t l j)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  have heq : (fun t : ℝ => bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitCoeffRep t) t l j)
      = fun t : ℝ => (-Complex.I * ((l j : ℤ) : ℂ) * D.toEpsilonLimitSetup.W l)
          * D.toEpsilonLimitSetup.limitCoeffRep t l
            (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := rfl
  rw [heq]
  exact continuousOn_const.mul (D.continuousOn_bareTrace_time l)

/-! ## The right-hand side is continuous in the time -/

/-- **The background term is continuous in the time.**  The homogeneous collapse makes it a finite
`j`-sum of products of the bare field coefficient (continuous by
`continuousOn_bareFieldCoeff_time`) and the equilibrium's gradient at the moving point `η − t·k`
(continuous because `f̂⁰` is). -/
theorem EpsilonLimitEquationSetup.continuousOn_shearDot_gradVCoeff_time {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ =>
        shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.limitCoeffRep t) t) (gradVCoeff D.toEpsilonLimitSetup.f0 0) k eta)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  classical
  have hhom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), D.toEpsilonLimitSetup.f0 alpha m xi = 0 :=
    fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi
  have hshift : Continuous (fun t : ℝ =>
      eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have heq : (fun t : ℝ =>
        shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.limitCoeffRep t) t) (gradVCoeff D.toEpsilonLimitSetup.f0 0) k eta)
      = fun t : ℝ => ∑ j : Fin d,
          bareFieldCoeff D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t k j
            * (Complex.I * ((((eta - t • latticeToEuclidean k) j : ℝ)) : ℂ)
              * D.toEpsilonLimitSetup.f0 0 0 (eta - t • latticeToEuclidean k)) := by
    funext t
    rw [shearDot_gradVCoeff_of_homogeneous hhom t _ 0 k eta]
    exact Finset.sum_congr rfl fun j _ => by rw [gradVCoeff_zero_apply]
  rw [heq]
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine (D.continuousOn_bareFieldCoeff_time k j).mul ?_
  refine ContinuousOn.mul ?_ ((D.continuous_f0_zeroMode.comp hshift).continuousOn)
  refine continuousOn_const.mul ?_
  exact (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hshift)).continuousOn

/-- **The quadratic term is continuous in the time.**

Uniform convergence of the internal-mode series in `t` — the majorant of `RhsDecay.lean` is
`t`-free once its `e^{−(λ/4)⟨k,η⟩^s} ≤ 1` factor is discarded — plus continuity of each summand,
whose two `â₀` factors sit at the *moving* points `(ℓ, tℓ)` and `(k−ℓ, η−tℓ)`.  Those are exactly
the evaluations the register entry says cannot be handled without joint continuity; they are
handled by `continuousOn_bareTrace_time` and `continuousOn_limitCoeffRep_shift`.

The streaming symbol contributes nothing to the difficulty: `Nonlinear.dtSymbol_shift` makes it the
`ℓ`-independent `i(η − tk)`, continuous in `t` by the landed `continuous_dtSymbol_time`. -/
theorem EpsilonLimitEquationSetup.continuousOn_shearDot_dtMul_time {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ =>
        shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
            (D.toEpsilonLimitSetup.limitCoeffRep t) t)
          (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  classical
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  have hsub : Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T
      ⊆ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self
  have hT : (0 : ℝ) ≤ D.toEpsilonLimitSetup.T := D.toEpsilonLimitSetup.hT0
  set Ca : ℝ := gevreySupConst d P 0 D.toEpsilonLimitSetup.M with hCa'
  have hCa : (0 : ℝ) ≤ Ca :=
    gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg
  set lamH : ℝ := lam P D.toEpsilonLimitSetup.T with hlamH'
  have hlamH : (0 : ℝ) < lamH := lam_pos P D.toEpsilonLimitSetup.T
  have hK : (0 : ℝ) < gevreyTailConst (lamH / 4) P.s 1 :=
    gevreyTailConst_pos (by linarith) (s_pos P) zero_le_one
  set Amp : ℝ := (d : ℝ) * (D.toEpsilonLimitSetup.C_W * Ca ^ 2)
      * ((1 + D.toEpsilonLimitSetup.T) * gevreyTailConst (lamH / 4) P.s 1) with hAmp
  have hAmp0 : (0 : ℝ) ≤ Amp := by
    rw [hAmp]
    have h1 : (0 : ℝ) ≤ (d : ℝ) * (D.toEpsilonLimitSetup.C_W * Ca ^ 2) := by
      have := hC.hCW.le
      positivity
    exact mul_nonneg h1 (mul_nonneg (by linarith) hK.le)
  have hsum : Summable (fun l : LatticeVec d =>
      Amp * (latticeNorm l * Real.exp (-(lamH / 2 * latticeBracket l ^ P.s)))) :=
    (summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d)
      (c := lamH / 2) (s := P.s) (by linarith) (s_pos P)).mul_left Amp
  have hbnd : ∀ (l : LatticeVec d), ∀ t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T,
      ‖shearTerm t (bareFieldCoeff D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.limitCoeffRep t) t)
        (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta l‖
        ≤ Amp * (latticeNorm l * Real.exp (-(lamH / 2 * latticeBracket l ^ P.s))) := by
    intro l t ht
    have hbase := norm_shearTerm_dtMul_gevrey_le (d := d) hC.hgam hC.hCW.le hC.hW hCa hlamH
      (s_pos P) (s_le_one P)
      (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon (hsub ht) m xi)
      (hsub ht) k eta l
    refine hbase.trans ?_
    have hle1 : Real.exp (-(lamH / 4 * mixedBracket k eta ^ P.s)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have hbr : (0 : ℝ) ≤ mixedBracket k eta ^ P.s :=
        (Real.rpow_pos_of_pos (mixedBracket_pos k eta) P.s).le
      nlinarith
    have hfac : (0 : ℝ) ≤ latticeNorm l * Real.exp (-(lamH / 2 * latticeBracket l ^ P.s)) :=
      mul_nonneg (latticeNorm_nonneg l) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right ?_ hfac
    calc (d : ℝ) * (D.toEpsilonLimitSetup.C_W * Ca ^ 2)
            * ((1 + D.toEpsilonLimitSetup.T) * gevreyTailConst (lamH / 4) P.s 1)
          * Real.exp (-(lamH / 4 * mixedBracket k eta ^ P.s))
        ≤ (d : ℝ) * (D.toEpsilonLimitSetup.C_W * Ca ^ 2)
            * ((1 + D.toEpsilonLimitSetup.T) * gevreyTailConst (lamH / 4) P.s 1) * 1 := by
          refine mul_le_mul_of_nonneg_left hle1 ?_
          rw [hAmp] at hAmp0
          exact hAmp0
      _ = Amp := by rw [hAmp]; ring
  have hterm : ∀ l : LatticeVec d, ContinuousOn (fun t : ℝ =>
      shearTerm t (bareFieldCoeff D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.limitCoeffRep t) t)
        (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta l)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
    intro l
    have heq : (fun t : ℝ =>
          shearTerm t (bareFieldCoeff D.toEpsilonLimitSetup.W
              (D.toEpsilonLimitSetup.limitCoeffRep t) t)
            (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta l)
        = fun t : ℝ => ∑ j : Fin d,
            bareFieldCoeff D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t l j
              * (Nonlinear.dtSymbol t k eta j
                * D.toEpsilonLimitSetup.limitCoeffRep t (k - l)
                  (eta - t • latticeToEuclidean l)) := by
      funext t
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dtMul_apply, Nonlinear.dtSymbol_shift]
    rw [heq]
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (D.continuousOn_bareFieldCoeff_time l j).mul
      (((continuous_dtSymbol_time k eta j).continuousOn).mul
        (D.continuousOn_limitCoeffRep_shift (k - l) eta l))
  have huc := tendstoUniformlyOn_tsum (f := fun (l : LatticeVec d) (t : ℝ) =>
    shearTerm t (bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitCoeffRep t) t)
      (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta l) hsum hbnd
  refine huc.continuousOn ((Filter.Eventually.of_forall fun L => ?_).frequently)
  exact continuousOn_finsetSum L (fun l _ => hterm l)

/-- **The profile equation's right-hand side is continuous in the time**, at every frequency —
the second shortfall of `MATH-R8-time-derivative-decay`, discharged. -/
theorem EpsilonLimitEquationSetup.continuousOn_rhsFamily_time {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => D.rhsFamily t k eta)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  have heq : (fun t : ℝ => D.rhsFamily t k eta)
      = fun t : ℝ =>
          -(shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
              (D.toEpsilonLimitSetup.limitCoeffRep t) t)
            (gradVCoeff D.toEpsilonLimitSetup.f0 0) k eta)
          - shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
              (D.toEpsilonLimitSetup.limitCoeffRep t) t)
            (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta := by
    funext t
    exact unregProfileRhs_zero_eq D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
      (D.toEpsilonLimitSetup.limitCoeffRep t) k eta
  rw [heq]
  exact (D.continuousOn_shearDot_gradVCoeff_time k eta).neg.sub
    (D.continuousOn_shearDot_dtMul_time k eta)

/-! ## Continuity of the joint derivative -/

/-- **The `(t, z)`-differentiated lattice series is continuous in `(t, z)`.**  Uniform convergence
against the `(t,z)`-free `latticeProdTermBound`, with the termwise continuity coming from the
coefficient family and from the equation's right-hand side — the second being what
`continuousOn_rhsFamily_time` supplies. -/
theorem continuousOn_latticeProfileProdFDeriv {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (hcontA : ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k xi) S)
    (hcontR : ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => R t k xi) S)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun q : ℝ × X d => latticeProfileProdFDeriv A R q eta)
      (S ×ˢ (Set.univ : Set (X d))) := by
  classical
  have hsum : Summable (latticeProdTermBound C lam s d) :=
    summable_latticeProdTermBound (d := d) hlam hs
  have hbnd : ∀ (k : LatticeVec d), ∀ q ∈ S ×ˢ (Set.univ : Set (X d)),
      ‖latticeProdTermFDeriv A R k eta q‖ ≤ latticeProdTermBound C lam s d k :=
    fun k q hq => norm_latticeProdTermFDeriv_le hdec hdecR k eta hq.1
  have huc := tendstoUniformlyOn_tsum (f := fun (k : LatticeVec d) (q : ℝ × X d) =>
    latticeProdTermFDeriv A R k eta q) hsum hbnd
  refine huc.continuousOn ((Filter.Eventually.of_forall fun L => ?_).frequently)
  refine continuousOn_finsetSum L fun k _ => ?_
  have hA : ContinuousOn (fun q : ℝ × X d => A q.1 k eta) (S ×ˢ (Set.univ : Set (X d))) :=
    (hcontA k eta).comp continuousOn_fst (fun q hq => hq.1)
  have hR : ContinuousOn (fun q : ℝ × X d => R q.1 k eta) (S ×ˢ (Set.univ : Set (X d))) :=
    (hcontR k eta).comp continuousOn_fst (fun q hq => hq.1)
  refine ContinuousOn.add ?_ ?_
  · refine hA.smul ?_
    exact (((continuous_fourierModeFDeriv k).comp continuous_snd).clm_comp
      continuous_const).continuousOn
  · have hmode : Continuous (fun q : ℝ × X d => PeriodicSynthesis.fourierMode k q.2) :=
      (fourierMode_contDiff k).continuous.comp continuous_snd
    exact hmode.continuousOn.smul
      ((StrongDual.smulRightL ℝ (ℝ × X d) ℂ
        (ContinuousLinearMap.fst ℝ ℝ (X d))).continuous.comp_continuousOn hR)

/-- **The joint derivative of the reconstruction is continuous in `(t, x, v)`.**

Dominated convergence in the operator-norm space, against the same `timeDerivBound` the
differentiation ran on.  With `hasFDerivAt_reconstruction_prod` this is the full `C¹_{t,x,v}`
statement. -/
theorem continuousOn_reconstructionProdFDeriv {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (hcontA : ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k xi) S)
    (hcontR : ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => R t k xi) S) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) => reconstructionProdFDeriv A R p)
      (S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  classical
  set Sp : Set (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
    S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))) with hSp
  let toTX : ℝ × X d × EuclideanSpace ℝ (Fin d) → ℝ × X d := fun p => (p.1, p.2.1)
  have hcontProj : Continuous toTX :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hmap : Set.MapsTo toTX Sp (S ×ˢ (Set.univ : Set (X d))) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hint : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      ∫ eta : EuclideanSpace ℝ (Fin d), profileIntegrandProdFDeriv A R eta p) Sp := by
    refine continuousOn_of_dominated (bound := timeDerivBound C lam s d)
      (fun p hp => ?_) (fun p hp => ?_) (integrable_timeDerivBound hlam hs C) ?_
    · exact (continuous_profileIntegrandProdFDeriv_freq hdec hdecR hlam hs
        (p := p) hp.1).aestronglyMeasurable
    · filter_upwards with eta
      exact norm_profileIntegrandProdFDeriv_le hdec hdecR hlam hs eta hp.1
    · filter_upwards with eta
      have hvm : Continuous (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          velocityMode eta p.2.2) :=
        (continuous_velocityMode_pos eta).comp (continuous_snd.comp continuous_snd)
      have hP : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          latticeProfile (A p.1) p.2.1 eta) Sp := by
        change ContinuousOn ((fun q : ℝ × X d => latticeProfile (A q.1) q.2 eta) ∘ toTX) Sp
        exact (continuousOn_latticeProfile_prod hlam hs hdec hcontA eta).comp
          hcontProj.continuousOn hmap
      have hDP : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          latticeProfileProdFDeriv A R (p.1, p.2.1) eta) Sp := by
        change ContinuousOn ((fun q : ℝ × X d => latticeProfileProdFDeriv A R q eta) ∘ toTX) Sp
        exact (continuousOn_latticeProfileProdFDeriv hlam hs hdec hdecR hcontA hcontR eta).comp
          hcontProj.continuousOn hmap
      refine ContinuousOn.add ?_ ?_
      · refine hP.smul ?_
        exact ((hvm.smul (continuous_const (y := Complex.I • velocityInnerCLM eta))).clm_comp
          (continuous_const (y := velProj d))).continuousOn
      · exact hvm.continuousOn.smul (hDP.clm_comp (continuousOn_const (c := timeSpaceProj d)))
  unfold reconstructionProdFDeriv
  exact (continuousOn_const (c := (velocitySynthesisNormalization d : ℂ))).smul hint

/-! ## `F ∈ C¹(t, x, v)` at the landed `ε`-limit -/

/-- **The joint derivative of the classical reconstruction is continuous in `(t, x, v)`.** -/
theorem EpsilonLimitEquationSetup.continuousOn_classicalReconstructionProdFDeriv
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.classicalReconstructionProdFDeriv p)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  have hsub : Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T
      ⊆ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self
  exact continuousOn_reconstructionProdFDeriv (A := D.coeffFamily) (R := D.rhsFamily)
    D.jointRate_pos (s_pos P)
    (fun t ht => D.hasMixedGevreyDecay_coeffFamily (hsub ht))
    (fun t ht => D.hasMixedGevreyDecay_rhsFamily (hsub ht))
    (fun k xi => (D.toEpsilonLimitSetup.continuousOn_limitCoeffRep k xi).mono hsub)
    (fun k xi => D.continuousOn_rhsFamily_time k xi)

/-- **Blueprint Checkpoint 2 in full: `F ∈ C¹` in `(t, x, v)` jointly**, at every interior horizon
time, with no hypothesis beyond the setup.

`contDiffAt_one_iff`, at the derivative `classicalReconstructionProdFDeriv`: it exists everywhere on
the open set `(0,T) × T^d × ℝ^d` (`hasFDerivAt_classicalReconstruction_prod`) and is continuous
there (`continuousOn_classicalReconstructionProdFDeriv`).

Both halves rest on the one estimate this packet adds, the pointwise Gevrey bound on
`unregProfileRhs`: the derivative's existence on its *size*, and the derivative's continuity on the
`η`-uniform `t`-modulus it forces. -/
theorem EpsilonLimitEquationSetup.contDiffAt_one_classicalReconstruction_prod
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    {p : ℝ × X d × EuclideanSpace ℝ (Fin d)}
    (hp : p.1 ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    ContDiffAt ℝ 1 (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.toEpsilonLimitSetup.classicalReconstruction r.1 r.2.1 r.2.2) p := by
  rw [contDiffAt_one_iff]
  refine ⟨fun r => D.classicalReconstructionProdFDeriv r,
    Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
      (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))), ?_,
    D.continuousOn_classicalReconstructionProdFDeriv, ?_⟩
  · exact (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ _⟩
  · exact fun r hr => D.hasFDerivAt_classicalReconstruction_prod hr.1

/-- **`F ∈ C¹` on the whole open horizon slab**, the `ContDiffOn` form. -/
theorem EpsilonLimitEquationSetup.contDiffOn_one_classicalReconstruction_prod
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    ContDiffOn ℝ 1 (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.toEpsilonLimitSetup.classicalReconstruction r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  fun _p hp => (D.contDiffAt_one_classicalReconstruction_prod hp.1).contDiffWithinAt

end

end Limit

end LandauDamping
