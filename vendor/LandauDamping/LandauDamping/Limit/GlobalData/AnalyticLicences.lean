import LandauDamping.Limit.GlobalData.GevWindowRhs
import LandauDamping.Limit.GlobalData.Integrability
import LandauDamping.Limit.Forcing.PairingSplit
import LandauDamping.Limit.Forcing.QuadRhs
import LandauDamping.Limit.Profile.VolterraIntegrability.Continuity
import LandauDamping.Limit.EquilibriumBridge.Embedding
import LandauDamping.Limit.EpsilonLimit.HkmClass.Shift

/-!
# Direct analytic licences for the constructed regularized profile

These lemmas derive the time-measurability and finite-window integrability used by the final
assembly directly from `RegProfileSolution.heqn` and the local Gevrey envelope.  They introduce no
provider structure and no additional field on the public data.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-- Joint measurability of the complexified Sobolev–Gevrey weight in the triple
(measurable parameter, lattice mode, velocity frequency), the Gevrey radius being read off the
parameter through a measurable clock.  The lattice mode is countable, so the joint statement
reduces to the mode-by-mode one; `fun_prop` has no rule for `sobolevGevreyWeight` and cannot do
this on its own. -/
theorem measurable_gevreyWeight_clock {X : Type*} [MeasurableSpace X]
    (P : LDParameters d) (r : ℝ) {clock : X → ℝ} (hclock : Measurable clock) :
    Measurable fun z : X × CoeffIndex d d =>
      ((sobolevGevreyWeight r (lam P (clock z.1)) P.s z.2.1 z.2.2 : ℝ) : ℂ) := by
  have hlam : Measurable fun z : X × CoeffIndex d d => lam P (clock z.1) :=
    ((continuous_lam P).measurable.comp hclock).comp measurable_fst
  have hbr : ∀ sigma : ℝ, Measurable fun z : X × CoeffIndex d d =>
      mixedBracket z.2.1 z.2.2 ^ sigma := fun sigma =>
    (measurable_weight_uncurry (d := d) (n := d)
      (W := fun (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) =>
        mixedBracket k eta ^ sigma)
      (fun k => measurable_mixedBracket_rpow (n := d) sigma k)).comp measurable_snd
  have hreal : Measurable fun z : X × CoeffIndex d d =>
      sobolevGevreyWeight r (lam P (clock z.1)) P.s z.2.1 z.2.2 := by
    simpa only [sobolevGevreyWeight] using (hbr r).fun_mul ((hlam.fun_mul (hbr P.s)).exp)
  exact Complex.measurable_ofReal.comp hreal

/-- Global-time counterpart used at the constructed solution, whose constructor retains the
two-sided equation before `RegProfileSolution` forgets its negative-time half. -/
theorem regMoment_joint_measurable_global_of_solution {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (heqnR : ∀ (t : ℝ) (alpha : Fin d → ℕ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S.a s alpha k eta)
        (regProfileRhs eps W S.f0 t (S.a t) alpha k eta) t)
    (alpha : Fin d → ℕ) (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Measurable fun p : ℝ × CoeffIndex d d => S.a p.1 alpha p.2.1 p.2.2 := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ) (p : CoeffIndex d d) => S.a t alpha p.1 p.2) ?_ ?_
  · intro p
    exact continuous_iff_continuousAt.mpr fun t => (heqnR t alpha p.1 p.2).continuousAt
  · intro t
    exact measurable_from_prod_countable_right fun k =>
      (continuous_of_comp_xToEuclidean
        (contDiff_moment_fibre (fun beta hbeta => S.hvel t beta hbeta)
          (hsm t) ha k).continuous).measurable

/-- The constructed solution's retained RHS is jointly measurable on all real times. -/
theorem regRhs_joint_measurable_global_of_solution {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (heqnR : ∀ (t : ℝ) (alpha : Fin d → ℕ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S.a s alpha k eta)
        (regProfileRhs eps W S.f0 t (S.a t) alpha k eta) t)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Measurable fun z : ℝ × CoeffIndex d d =>
      regProfileRhs eps W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
  let h : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  let q : ℕ → ℝ × CoeffIndex d d → ℂ := fun n z =>
    (h n)⁻¹ • (S.a (z.1 + h n) alpha z.2.1 z.2.2 - S.a z.1 alpha z.2.1 z.2.2)
  have hhpos : ∀ n, 0 < h n := by intro n; dsimp [h]; positivity
  have hm := regMoment_joint_measurable_global_of_solution S hsm heqnR alpha ha
  have hq : ∀ n, Measurable (q n) := by
    intro n
    have hm1 := hm.comp (show Measurable (fun z : ℝ × CoeffIndex d d =>
      (z.1 + h n, z.2)) by fun_prop)
    exact (hm1.sub hm).const_smul ((h n)⁻¹ : ℝ)
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.mpr ?_)
  intro z
  have hune : ∀ n, z.1 + h n ≠ z.1 := fun n hn => by have := hhpos n; linarith
  have hutend : Tendsto (fun n => z.1 + h n) atTop (𝓝[≠] z.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hune)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [q, h, Function.comp_def, slope_def_module, add_sub_cancel_left] using
    (hasDerivAt_iff_tendsto_slope.mp (heqnR z.1 alpha z.2.1 z.2.2)).comp hutend

/-- Homogeneity collapses every graded background moment to the zero lattice mode. -/
theorem regBg_moment_apply (eps : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b : MixedCoeffField d d) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ beta m, m ≠ 0 → ∀ eta, f0 beta m eta = 0)
    (alpha : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    regBg eps W t b (gradVCoeff f0 alpha) k eta =
      ∑ j : Fin d, fieldCoeff eps W b t k j *
        gradVCoeff f0 alpha j 0 (eta - t • latticeToEuclidean k) := by
  have hg : ∀ j m, m ≠ 0 → ∀ xi,
      gradVCoeff f0 alpha j m xi = 0 := by
    intro j m hm xi
    rw [gradVCoeff_apply, hf0hom alpha m hm xi,
      hf0hom (alpha - Pi.single j 1) m hm xi]
    ring
  rw [regBg]
  exact shearDot_of_homogeneous t (fieldCoeff eps W b t) (gradVCoeff f0 alpha) hg k eta

/-- Joint continuity of every graded background moment at the constructed profile. -/
theorem continuous_regBgMoment_of_envBound {eps q0 : ℝ} (heps : 0 < eps)
    (hd : (d : ℝ) < q0) (W : LatticeVec d → ℂ) {A : ℝ → MixedCoeffField d d}
    {Sb : ℝ → ℝ} (henv : ∀ t, EnvBound q0 (Sb t) (A t))
    (hSloc : ∀ T, ∃ M, ∀ t, |t| ≤ T → Sb t ≤ M)
    (hcont : ∀ k : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 k p.2)
    {Sf0 Sin : ℕ → ℝ} {f0 fin : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d q0 Sf0 Sin f0 fin) (hf0hom : ∀ beta m, m ≠ 0 → ∀ eta, f0 beta m eta = 0)
    (alpha : Fin d → ℕ) (k : LatticeVec d) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      regBg eps W p.1 (A p.1) (gradVCoeff f0 alpha) k p.2 := by
  have hshift : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.2 - p.1 • latticeToEuclidean (d := d) k :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      regBg eps W p.1 (A p.1) (gradVCoeff f0 alpha) k p.2) = fun p =>
      ∑ j : Fin d, fieldCoeff eps W (A p.1) p.1 k j *
        gradVCoeff f0 alpha j 0 (p.2 - p.1 • latticeToEuclidean k) by
      funext p; exact regBg_moment_apply eps W p.1 (A p.1) hf0hom alpha k p.2]
  refine continuous_finsetSum _ fun j _ => Continuous.mul
    ((continuous_fieldCoeff_of_envBound heps hd W henv hSloc hcont k j).comp continuous_fst) ?_
  simp only [gradVCoeff_apply]
  exact (((continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp hshift))).mul
      ((MD.hf0contAll alpha 0).comp hshift)).add
    (continuous_const.mul ((MD.hf0contAll (alpha - Pi.single j 1) 0).comp hshift)))

/-- A coefficient pairing is measurable in a parameter when both coefficient fields are jointly
measurable and its defining fibre integrals and lattice series converge at every parameter.  The
proof follows the definition: first integrate the jointly measurable integrand in `eta`, then take
the limit of measurable finite lattice sums. -/
theorem measurable_coeffPairing_of_joint {X : Type*} [MeasurableSpace X]
    (a b : X → MixedCoeffField d d)
    (ha : Measurable fun z : X × CoeffIndex d d => a z.1 z.2.1 z.2.2)
    (hb : Measurable fun z : X × CoeffIndex d d => b z.1 z.2.1 z.2.2)
    (hint : ∀ t : X, ∀ k : LatticeVec d, Integrable fun eta : EuclideanSpace ℝ (Fin d) =>
      (starRingEnd ℂ) (a t k eta) * b t k eta)
    (hsum : ∀ t : X, Summable fun k : LatticeVec d =>
      ∫ eta : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a t k eta) * b t k eta) :
    Measurable fun t => coeffPairing (a t) (b t) := by
  have hmode : ∀ k : LatticeVec d, Measurable fun t : X =>
      ∫ eta : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a t k eta) * b t k eta := by
    intro k
    have hak : Measurable fun z : X × EuclideanSpace ℝ (Fin d) => a z.1 k z.2 :=
      ha.comp (show Measurable (fun z : X × EuclideanSpace ℝ (Fin d) =>
        (z.1, (k, z.2))) by fun_prop)
    have hbk : Measurable fun z : X × EuclideanSpace ℝ (Fin d) => b z.1 k z.2 :=
      hb.comp (show Measurable (fun z : X × EuclideanSpace ℝ (Fin d) =>
        (z.1, (k, z.2))) by fun_prop)
    exact ((Complex.continuous_conj.measurable.comp hak).mul
      hbk).stronglyMeasurable.integral_prod_right'.measurable
  rw [show (fun t => coeffPairing (a t) (b t)) = fun t => ∑' k : LatticeVec d,
      ∫ eta : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a t k eta) * b t k eta by
    funext t
    exact coeffPairing_apply (a t) (b t)]
  refine measurable_of_tendsto_metrizable'
    (Filter.atTop : Filter (Finset (LatticeVec d))) (fun s => ?_)
    (tendsto_pi_nhds.mpr fun t => (hsum t).hasSum)
  exact Finset.measurable_sum _ fun k _ => hmode k

/-- The absolute sum defining `forcingGQ` is measurable once the three concrete coefficient
families are jointly measurable.  `PairingSplit` supplies exactly the fibre-integrability and
lattice-summability needed by `measurable_coeffPairing_of_joint`; no one-sided energy inequality is
used. -/
theorem measurable_forcingGQ_of_joint (P : LDParameters d) (eps : ℝ)
    (W : LatticeVec d → ℂ) (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Measurable fun z : ℝ × CoeffIndex d d => A z.1 alpha z.2.1 z.2.2)
    (hBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Measurable fun z : ℝ × CoeffIndex d d => Bg z.1 alpha z.2.1 z.2.2)
    (hQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Measurable fun z : ℝ × CoeffIndex d d =>
        regQuadMoment eps W z.1 (A z.1) alpha z.2.1 z.2.2)
    (hBgSplit : ∀ t alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (Bg t alpha)))
    (hQSplit : ∀ t alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha))) :
    Measurable (forcingGQ P eps W Bg A) := by
  classical
  have hweight : Measurable fun z : ℝ × CoeffIndex d d =>
      (((sobolevGevreyWeight (P.sigma + 1) (lam P z.1) P.s z.2.1 z.2.2 : ℝ) : ℂ)) :=
    measurable_gevreyWeight_clock P (P.sigma + 1) (clock := fun t : ℝ => t) measurable_id
  have hAw : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => gevreyMul P z.1 (P.sigma + 1)
        (A z.1 alpha) z.2.1 z.2.2 := by
    intro alpha halpha
    exact hweight.mul (hA alpha halpha)
  have hBgw : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => gevreyMul P z.1 (P.sigma + 1)
        (Bg z.1 alpha) z.2.1 z.2.2 := by
    intro alpha halpha
    exact hweight.mul (hBg alpha halpha)
  have hQw : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => gevreyMul P z.1 (P.sigma + 1)
        (regQuadMoment eps W z.1 (A z.1) alpha) z.2.1 z.2.2 := by
    intro alpha halpha
    exact hweight.mul (hQ alpha halpha)
  have hpairBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun t =>
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (Bg t alpha)) := by
    intro alpha halpha
    exact measurable_coeffPairing_of_joint _ _ (hAw alpha halpha) (hBgw alpha halpha)
      (fun t => (hBgSplit t alpha halpha).hint) (fun t => (hBgSplit t alpha halpha).hsum)
  have hpairQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun t =>
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha)) := by
    intro alpha halpha
    exact measurable_coeffPairing_of_joint _ _ (hAw alpha halpha) (hQw alpha halpha)
      (fun t => (hQSplit t alpha halpha).hint) (fun t => (hQSplit t alpha halpha).hsum)
  unfold forcingGQ
  exact ((Complex.measurable_re.comp
      (Finset.measurable_sum _ fun alpha halpha => hpairBg alpha halpha)).abs).add
    ((Complex.measurable_re.comp
      (Finset.measurable_sum _ fun alpha halpha => hpairQ alpha halpha)).abs)

/-- Joint measurability of the graded background moment in (time, lattice mode, velocity
frequency).  The lattice mode is the countable leg of `CoeffIndex`, so it is peeled off first and
the remaining slice is the joint continuity above. -/
theorem measurable_regBgMoment_of_envBound {eps q0 : ℝ} (heps : 0 < eps)
    (hd : (d : ℝ) < q0) (W : LatticeVec d → ℂ) {A : ℝ → MixedCoeffField d d}
    {Sb : ℝ → ℝ} (henv : ∀ t, EnvBound q0 (Sb t) (A t))
    (hSloc : ∀ T, ∃ M, ∀ t, |t| ≤ T → Sb t ≤ M)
    (hcont : ∀ k : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 k p.2)
    {Sf0 Sin : ℕ → ℝ} {f0 fin : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d q0 Sf0 Sin f0 fin) (hf0hom : ∀ beta m, m ≠ 0 → ∀ eta, f0 beta m eta = 0)
    (alpha : Fin d → ℕ) :
    Measurable fun z : ℝ × CoeffIndex d d =>
      regBg eps W z.1 (A z.1) (gradVCoeff f0 alpha) z.2.1 z.2.2 := by
  have hprod : Measurable fun w : LatticeVec d × (ℝ × EuclideanSpace ℝ (Fin d)) =>
      regBg eps W w.2.1 (A w.2.1) (gradVCoeff f0 alpha) w.1 w.2.2 :=
    measurable_from_prod_countable_right fun k =>
      (continuous_regBgMoment_of_envBound heps hd W henv hSloc hcont MD hf0hom alpha k).measurable
  have hswap : Measurable fun z : ℝ × CoeffIndex d d =>
      ((z.2.1, (z.1, z.2.2)) : LatticeVec d × (ℝ × EuclideanSpace ℝ (Fin d))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  -- `Function.comp` has to be unfolded before the two sides are compared: matching it against
  -- the goal up to defeq makes the elaborator unfold `regBg` and diverge.
  simpa only [Function.comp_def] using hprod.comp hswap

/-- Concrete forcing measurability at the constructed solution.  Every premise is an existing
constructor output or a pairing licence already used by the energy estimate. -/
theorem measurable_forcingGQ_of_solution (P : LDParameters d) {eps q0 : ℝ}
    (heps : 0 < eps) (hd : (d : ℝ) < q0) {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) {Sb : ℝ → ℝ}
    (henv : ∀ t, EnvBound q0 (Sb t) (S.a t 0))
    (hSloc : ∀ T, ∃ M, ∀ t, |t| ≤ T → Sb t ≤ M)
    (hsm : ∀ t k, ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (heqnR : ∀ t alpha k eta, HasDerivAt (fun s => S.a s alpha k eta)
      (regProfileRhs eps W S.f0 t (S.a t) alpha k eta) t)
    {Sf0 Sin : ℕ → ℝ} {fin : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d q0 Sf0 Sin S.f0 fin)
    (hcont0 : ∀ k, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.a p.1 0 k p.2)
    (hBgSplit : ∀ t alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1)
          (regBg eps W t (S.a t 0) (gradVCoeff S.f0 alpha))))
    (hQSplit : ∀ t alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (S.a t) alpha))) :
    Measurable (forcingGQ P eps W
      (fun t alpha => regBg eps W t (S.a t 0) (gradVCoeff S.f0 alpha)) S.a) := by
  have hA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => S.a z.1 alpha z.2.1 z.2.2 :=
    fun alpha ha => regMoment_joint_measurable_global_of_solution S hsm heqnR alpha ha
  have hBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d =>
        regBg eps W z.1 (S.a z.1 0) (gradVCoeff S.f0 alpha) z.2.1 z.2.2 := by
    intro alpha _ha
    exact measurable_regBgMoment_of_envBound heps hd W henv hSloc hcont0 MD S.hf0hom alpha
  have hR : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d =>
        regProfileRhs eps W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 :=
    fun alpha ha => regRhs_joint_measurable_global_of_solution S hsm heqnR ha
  have hQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => regQuadMoment eps W z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
    intro alpha ha
    have hm := (hBg alpha ha).neg.sub (hR alpha ha)
    convert hm using 1
    funext z
    change regQuadMoment eps W z.1 (S.a z.1) alpha z.2.1 z.2.2 =
      -regBg eps W z.1 (S.a z.1 0) (gradVCoeff S.f0 alpha) z.2.1 z.2.2 -
        regProfileRhs eps W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2
    simp only [regProfileRhs_apply]
    ring
  exact measurable_forcingGQ_of_joint P eps W _ S.a hA hBg hQ hBgSplit hQSplit

/-- Forward-time version of `measurable_forcingGQ_of_joint`.  The measurable parameter may be a
subtype (in particular `Set.Ici 0`), and `clock` records the real time used by the weights and
coefficient families. -/
theorem measurable_forcingGQ_comp_of_joint {X : Type*} [MeasurableSpace X]
    (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (clock : X → ℝ) (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hclock : Measurable clock)
    (hA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => A (clock z.1) alpha z.2.1 z.2.2)
    (hBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => Bg (clock z.1) alpha z.2.1 z.2.2)
    (hQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d =>
        regQuadMoment eps W (clock z.1) (A (clock z.1)) alpha z.2.1 z.2.2)
    (hBgSplit : ∀ x alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1) (Bg (clock x) alpha)))
    (hQSplit : ∀ x alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regQuadMoment eps W (clock x) (A (clock x)) alpha))) :
    Measurable fun x => forcingGQ P eps W Bg A (clock x) := by
  classical
  have hweight : Measurable fun z : X × CoeffIndex d d =>
      (((sobolevGevreyWeight (P.sigma + 1) (lam P (clock z.1)) P.s
        z.2.1 z.2.2 : ℝ) : ℂ)) :=
    measurable_gevreyWeight_clock P (P.sigma + 1) hclock
  have hAw : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => gevreyMul P (clock z.1) (P.sigma + 1)
        (A (clock z.1) alpha) z.2.1 z.2.2 :=
    fun alpha ha => hweight.mul (hA alpha ha)
  have hBgw : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => gevreyMul P (clock z.1) (P.sigma + 1)
        (Bg (clock z.1) alpha) z.2.1 z.2.2 :=
    fun alpha ha => hweight.mul (hBg alpha ha)
  have hQw : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => gevreyMul P (clock z.1) (P.sigma + 1)
        (regQuadMoment eps W (clock z.1) (A (clock z.1)) alpha) z.2.1 z.2.2 :=
    fun alpha ha => hweight.mul (hQ alpha ha)
  have hpairBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun x =>
      coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1) (Bg (clock x) alpha)) := by
    intro alpha ha
    exact measurable_coeffPairing_of_joint _ _ (hAw alpha ha) (hBgw alpha ha)
      (fun x => (hBgSplit x alpha ha).hint) (fun x => (hBgSplit x alpha ha).hsum)
  have hpairQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun x =>
      coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regQuadMoment eps W (clock x) (A (clock x)) alpha)) := by
    intro alpha ha
    exact measurable_coeffPairing_of_joint _ _ (hAw alpha ha) (hQw alpha ha)
      (fun x => (hQSplit x alpha ha).hint) (fun x => (hQSplit x alpha ha).hsum)
  unfold forcingGQ
  exact ((Complex.measurable_re.comp
      (Finset.measurable_sum _ fun alpha ha => hpairBg alpha ha)).abs).add
    ((Complex.measurable_re.comp
      (Finset.measurable_sum _ fun alpha ha => hpairQ alpha ha)).abs)

/-- The constructed solution's forcing is measurable on forward time.  Pairing convergence is
needed only at the forward parameter itself; no negative-time pairing licence is introduced. -/
theorem measurable_forcingGQ_forward_of_solution (P : LDParameters d) {eps q0 : ℝ}
    (heps : 0 < eps) (hd : (d : ℝ) < q0) {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) {Sb : ℝ → ℝ}
    (henv : ∀ t, EnvBound q0 (Sb t) (S.a t 0))
    (hSloc : ∀ T, ∃ M, ∀ t, |t| ≤ T → Sb t ≤ M)
    (hsm : ∀ t k, ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (heqnR : ∀ t alpha k eta, HasDerivAt (fun s => S.a s alpha k eta)
      (regProfileRhs eps W S.f0 t (S.a t) alpha k eta) t)
    {Sf0 Sin : ℕ → ℝ} {fin : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d q0 Sf0 Sin S.f0 fin)
    (hcont0 : ∀ k, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.a p.1 0 k p.2)
    (hBgSplit : ∀ t : Set.Ici (0 : ℝ), ∀ alpha,
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1)
          (regBg eps W t (S.a t 0) (gradVCoeff S.f0 alpha))))
    (hQSplit : ∀ t : Set.Ici (0 : ℝ), ∀ alpha,
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (S.a t) alpha))) :
    Measurable fun t : Set.Ici (0 : ℝ) => forcingGQ P eps W
      (fun tau alpha => regBg eps W tau (S.a tau 0) (gradVCoeff S.f0 alpha)) S.a t := by
  let Bg : ℝ → (Fin d → ℕ) → MixedCoeffField d d := fun t alpha =>
    regBg eps W t (S.a t 0) (gradVCoeff S.f0 alpha)
  have hAglobal : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => S.a z.1 alpha z.2.1 z.2.2 :=
    fun alpha ha => regMoment_joint_measurable_global_of_solution S hsm heqnR alpha ha
  have hBgglobal : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => Bg z.1 alpha z.2.1 z.2.2 := by
    intro alpha _ha
    exact measurable_regBgMoment_of_envBound heps hd W henv hSloc hcont0 MD S.hf0hom alpha
  have hRglobal : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d =>
        regProfileRhs eps W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 :=
    fun alpha ha => regRhs_joint_measurable_global_of_solution S hsm heqnR ha
  have hsub : Measurable fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
      ((z.1 : ℝ), z.2) := by fun_prop
  -- `Function.comp` is unfolded at every restriction: leaving it folded makes the elaborator
  -- try to unfold `regBg`/`regProfileRhs` while checking defeq, and it diverges.
  have hA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d => S.a z.1 alpha z.2.1 z.2.2 := by
    intro alpha ha
    simpa only [Function.comp_def] using (hAglobal alpha ha).comp hsub
  have hBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d => Bg z.1 alpha z.2.1 z.2.2 := by
    intro alpha ha
    simpa only [Function.comp_def] using (hBgglobal alpha ha).comp hsub
  have hRsub : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
        regProfileRhs eps W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
    intro alpha ha
    simpa only [Function.comp_def] using (hRglobal alpha ha).comp hsub
  have hQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
        regQuadMoment eps W z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
    intro alpha ha
    have hm := (hBg alpha ha).neg.sub (hRsub alpha ha)
    have hfun : (fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
          regQuadMoment eps W z.1 (S.a z.1) alpha z.2.1 z.2.2)
        = fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
          -Bg z.1 alpha z.2.1 z.2.2 -
            regProfileRhs eps W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
      funext z
      simp only [Bg, regProfileRhs_apply]
      ring
    rw [hfun]
    exact hm
  exact measurable_forcingGQ_comp_of_joint P eps W Subtype.val Bg S.a
    continuous_subtype_val.measurable hA hBg hQ hBgSplit hQSplit

/-- The signed RHS energy pairing is dominated in absolute value by `forcingGQ`.  Both component
absolute values are retained; this is stronger than the existing one-sided energy inequality. -/
theorem abs_re_pairing_regProfileRhs_le_forcingGQ (P : LDParameters d) (eps : ℝ)
    (W : LatticeVec d → ℂ) (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    (hbgS : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha))))
    (hnlS : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha))) :
    |(∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
          (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W f0 t (A t) alpha))).re|
      ≤ forcingGQ P eps W
        (fun tau alpha => regBg eps W tau (A tau 0) (gradVCoeff f0 alpha)) A t := by
  classical
  have hterm : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
          (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W f0 t (A t) alpha))
        = -coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
              (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha)))
          - coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
              (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha)) := by
    intro alpha halpha
    rw [show regProfileRhs eps W f0 t (A t) alpha = fun k eta =>
      -(regBg eps W t (A t 0) (gradVCoeff f0 alpha) k eta) -
        regQuadMoment eps W t (A t) alpha k eta from rfl, gevreyMul_neg_sub]
    exact coeffPairing_neg_sub_right _ _ _ (hbgS alpha halpha) (hnlS alpha halpha)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Complex.sub_re, Complex.neg_re, forcingGQ]
  exact (abs_sub _ _).trans_eq (by rw [abs_neg])

/-- Measurability of the signed retained energy pairing, assembled from the same two component
pairings used in `forcingGQ`. -/
theorem measurable_energyPairing_of_joint (P : LDParameters d) (eps : ℝ)
    (W : LatticeVec d → ℂ) (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => A z.1 alpha z.2.1 z.2.2)
    (hBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d =>
        regBg eps W z.1 (A z.1 0) (gradVCoeff f0 alpha) z.2.1 z.2.2)
    (hQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : ℝ × CoeffIndex d d => regQuadMoment eps W z.1 (A z.1) alpha z.2.1 z.2.2)
    (hBgSplit : ∀ t alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha))))
    (hQSplit : ∀ t alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha))) :
    Measurable fun t => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W f0 t (A t) alpha))).re := by
  classical
  have hw : Measurable fun z : ℝ × CoeffIndex d d =>
      (((sobolevGevreyWeight (P.sigma + 1) (lam P z.1) P.s z.2.1 z.2.2 : ℝ) : ℂ)) :=
    measurable_gevreyWeight_clock P (P.sigma + 1) (clock := fun t : ℝ => t) measurable_id
  have hpBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun t =>
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha))) := by
    intro alpha ha
    exact measurable_coeffPairing_of_joint _ _ (hw.mul (hA alpha ha)) (hw.mul (hBg alpha ha))
      (fun t => (hBgSplit t alpha ha).hint) (fun t => (hBgSplit t alpha ha).hsum)
  have hpQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun t =>
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha)) := by
    intro alpha ha
    exact measurable_coeffPairing_of_joint _ _ (hw.mul (hA alpha ha)) (hw.mul (hQ alpha ha))
      (fun t => (hQSplit t alpha ha).hint) (fun t => (hQSplit t alpha ha).hsum)
  have hterm : ∀ t : ℝ, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
          (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W f0 t (A t) alpha))
        = -coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
              (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha)))
          - coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
              (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha)) := by
    intro t alpha halpha
    rw [show regProfileRhs eps W f0 t (A t) alpha = fun k eta =>
      -(regBg eps W t (A t 0) (gradVCoeff f0 alpha) k eta) -
        regQuadMoment eps W t (A t) alpha k eta from rfl, gevreyMul_neg_sub]
    exact coeffPairing_neg_sub_right _ _ _ (hBgSplit t alpha halpha) (hQSplit t alpha halpha)
  have hm : Measurable fun t : ℝ =>
      (-(∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
              (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha))))
        - ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
              (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha))).re :=
    Complex.measurable_re.comp
      ((Finset.measurable_sum _ fun alpha ha => hpBg alpha ha).neg.sub
        (Finset.measurable_sum _ fun alpha ha => hpQ alpha ha))
  have hfun : (fun t : ℝ => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
          (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W f0 t (A t) alpha))).re)
      = fun t : ℝ =>
        (-(∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
                (gevreyMul P t (P.sigma + 1) (regBg eps W t (A t 0) (gradVCoeff f0 alpha))))
          - ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              coeffPairing (gevreyMul P t (P.sigma + 1) (A t alpha))
                (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (A t) alpha))).re := by
    funext t
    rw [Finset.sum_congr rfl (hterm t), Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hfun]
  exact hm

/-- Parameterized form of signed-pairing measurability, used on the forward-time subtype. -/
theorem measurable_energyPairing_comp_of_joint {X : Type*} [MeasurableSpace X]
    (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (clock : X → ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hclock : Measurable clock)
    (hA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => A (clock z.1) alpha z.2.1 z.2.2)
    (hBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d => regBg eps W (clock z.1) (A (clock z.1) 0)
        (gradVCoeff f0 alpha) z.2.1 z.2.2)
    (hQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : X × CoeffIndex d d =>
        regQuadMoment eps W (clock z.1) (A (clock z.1)) alpha z.2.1 z.2.2)
    (hBgSplit : ∀ x alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regBg eps W (clock x) (A (clock x) 0) (gradVCoeff f0 alpha))))
    (hQSplit : ∀ x alpha, alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regQuadMoment eps W (clock x) (A (clock x)) alpha))) :
    Measurable fun x => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regProfileRhs eps W f0 (clock x) (A (clock x)) alpha))).re := by
  classical
  have hw : Measurable fun z : X × CoeffIndex d d =>
      (((sobolevGevreyWeight (P.sigma + 1) (lam P (clock z.1)) P.s
        z.2.1 z.2.2 : ℝ) : ℂ)) :=
    measurable_gevreyWeight_clock P (P.sigma + 1) hclock
  have hpBg : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun x =>
      coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regBg eps W (clock x) (A (clock x) 0) (gradVCoeff f0 alpha))) := by
    intro alpha ha
    exact measurable_coeffPairing_of_joint _ _ (hw.mul (hA alpha ha)) (hw.mul (hBg alpha ha))
      (fun x => (hBgSplit x alpha ha).hint) (fun x => (hBgSplit x alpha ha).hsum)
  have hpQ : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable fun x =>
      coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
        (gevreyMul P (clock x) (P.sigma + 1)
          (regQuadMoment eps W (clock x) (A (clock x)) alpha)) := by
    intro alpha ha
    exact measurable_coeffPairing_of_joint _ _ (hw.mul (hA alpha ha)) (hw.mul (hQ alpha ha))
      (fun x => (hQSplit x alpha ha).hint) (fun x => (hQSplit x alpha ha).hsum)
  have hterm : ∀ x : X, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
          (gevreyMul P (clock x) (P.sigma + 1)
            (regProfileRhs eps W f0 (clock x) (A (clock x)) alpha))
        = -coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
              (gevreyMul P (clock x) (P.sigma + 1)
                (regBg eps W (clock x) (A (clock x) 0) (gradVCoeff f0 alpha)))
          - coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
              (gevreyMul P (clock x) (P.sigma + 1)
                (regQuadMoment eps W (clock x) (A (clock x)) alpha)) := by
    intro x alpha halpha
    rw [show regProfileRhs eps W f0 (clock x) (A (clock x)) alpha = fun k eta =>
      -(regBg eps W (clock x) (A (clock x) 0) (gradVCoeff f0 alpha) k eta) -
        regQuadMoment eps W (clock x) (A (clock x)) alpha k eta from rfl,
      gevreyMul_neg_sub]
    exact coeffPairing_neg_sub_right _ _ _ (hBgSplit x alpha halpha) (hQSplit x alpha halpha)
  have hm : Measurable fun x : X =>
      (-(∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
              (gevreyMul P (clock x) (P.sigma + 1)
                (regBg eps W (clock x) (A (clock x) 0) (gradVCoeff f0 alpha))))
        - ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
              (gevreyMul P (clock x) (P.sigma + 1)
                (regQuadMoment eps W (clock x) (A (clock x)) alpha))).re :=
    Complex.measurable_re.comp
      ((Finset.measurable_sum _ fun alpha ha => hpBg alpha ha).neg.sub
        (Finset.measurable_sum _ fun alpha ha => hpQ alpha ha))
  have hfun : (fun x : X => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
          (gevreyMul P (clock x) (P.sigma + 1)
            (regProfileRhs eps W f0 (clock x) (A (clock x)) alpha))).re)
      = fun x : X =>
        (-(∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
                (gevreyMul P (clock x) (P.sigma + 1)
                  (regBg eps W (clock x) (A (clock x) 0) (gradVCoeff f0 alpha))))
          - ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              coeffPairing (gevreyMul P (clock x) (P.sigma + 1) (A (clock x) alpha))
                (gevreyMul P (clock x) (P.sigma + 1)
                  (regQuadMoment eps W (clock x) (A (clock x)) alpha))).re := by
    funext x
    rw [Finset.sum_congr rfl (hterm x), Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hfun]
  exact hm

/-- Item 7: the signed retained RHS energy pairing is integrable on every finite forward window.
The forcing scalar is first made integrable by the existing scalar theorem, then the exact
two-component absolute bound gives domination. -/
theorem integrable_energyPairing_of_forcingGQ (P : LDParameters d) {eps : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (hgev : ∀ T, ∃ lam' G, lam P 0 < lam' ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound lam' P.s G (S.a t alpha))
    (hrho : ∀ k, Measurable fun t => densityTrace eps (S.a t 0) t k)
    {CT Cstar Csharp Cflat kap : ℝ}
    (hTr : ∀ t ∈ Set.Ici (0 : ℝ), traceRreg P eps S.a t ≤
      CT * EnergyBootstrap.enerFun P (fun tau alpha => mixedCoeffUncurry (S.a tau alpha)) t)
    (hCstar : 0 ≤ Cstar) (hCsharp : 0 ≤ Csharp) (hCflat : 0 ≤ Cflat)
    (hGmeas : Measurable fun t : Set.Ici (0 : ℝ) => forcingGQ P eps W
      (fun tau alpha => regBg eps W tau (S.a tau 0) (gradVCoeff S.f0 alpha)) S.a t)
    (hpre : ∀ t ∈ Set.Ici (0 : ℝ), 2 * forcingGQ P eps W
      (fun tau alpha => regBg eps W tau (S.a tau 0) (gradVCoeff S.f0 alpha)) S.a t ≤
        2 * Cstar * jbr t * traceRreg P eps S.a t *
            EnergyBootstrap.enerFun P (fun tau alpha => mixedCoeffUncurry (S.a tau alpha)) t +
        2 * Csharp * jbr t ^ (2 : ℝ) * traceRreg P eps S.a t *
            EnergyBootstrap.enerSqFun P (fun tau alpha => mixedCoeffUncurry (S.a tau alpha)) t +
        2 * (Cflat * lam P t * jbr t ^ (2 - kap) * traceRreg P eps S.a t) *
            dissD P (fun tau alpha => mixedCoeffUncurry (S.a tau alpha)) t)
    (hpairMeas : Measurable fun t : Set.Ici (0 : ℝ) =>
      (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W S.f0 t (S.a t) alpha))).re)
    (hBgSplit : ∀ t : Set.Ici (0 : ℝ), ∀ alpha,
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1)
          (regBg eps W t (S.a t 0) (gradVCoeff S.f0 alpha))))
    (hQSplit : ∀ t : Set.Ici (0 : ℝ), ∀ alpha,
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment eps W t (S.a t) alpha))) :
    ∀ T, 0 ≤ T → IntegrableOn (fun t => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1) (regProfileRhs eps W S.f0 t (S.a t) alpha))).re)
      (Set.Ioc 0 T) volume := by
  have hscalars := integrable_of_solution_scalars_of_forcing P S hgev hrho hTr _
    hCstar hCsharp hCflat (forcingGQ_nonneg P eps W _ S.a) hGmeas hpre
  intro T hT
  have hpairMeasIoc : AEStronglyMeasurable
      (fun t => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t alpha))
          (gevreyMul P t (P.sigma + 1)
            (regProfileRhs eps W S.f0 t (S.a t) alpha))).re)
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    have hclamp : Measurable (fun t : ℝ =>
        (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ))) :=
      (measurable_id.max measurable_const).subtype_mk
    have hambient : AEStronglyMeasurable
        (fun t : ℝ => (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          coeffPairing (gevreyMul P (max t 0) (P.sigma + 1) (S.a (max t 0) alpha))
            (gevreyMul P (max t 0) (P.sigma + 1)
              (regProfileRhs eps W S.f0 (max t 0) (S.a (max t 0)) alpha))).re) volume :=
      (hpairMeas.comp hclamp).aestronglyMeasurable
    refine hambient.restrict.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => ?_)
    simp only [max_eq_left (le_of_lt ht.1)]
  refine (hscalars.2.2.2.2.2 T hT).mono' hpairMeasIoc ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun t htIoc => ?_)
  simpa only [Real.norm_eq_abs] using
    abs_re_pairing_regProfileRhs_le_forcingGQ P eps W S.f0 S.a t
      (hBgSplit ⟨t, le_of_lt htIoc.1⟩) (hQSplit ⟨t, le_of_lt htIoc.1⟩)

/-- A retained moment of an actual regularized solution is jointly measurable in time and
coefficient space.  Time continuity is supplied by the equation and spatial measurability by the
stored fibre licence. -/
theorem regMoment_joint_measurable_of_solution {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Measurable (fun p : Set.Ici (0 : ℝ) × CoeffIndex d d =>
      S.a p.1 alpha p.2.1 p.2.2) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : Set.Ici (0 : ℝ)) (p : CoeffIndex d d) => S.a t alpha p.1 p.2) ?_ ?_
  · intro p
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (S.heqn t t.property alpha ha p.1 p.2).continuousAt.comp
      continuous_subtype_val.continuousAt
  · intro t
    exact measurable_from_prod_countable_right fun k =>
      (continuous_of_comp_xToEuclidean
        (contDiff_moment_fibre (fun beta hbeta => S.hvel t beta hbeta)
          (hsm t) ha k).continuous).measurable

/-- At a fixed coefficient, the retained right-hand side is measurable in forward time.  It is
the pointwise limit of forward difference quotients of the measurable moment curve. -/
theorem measurable_regProfileRhs_of_solution {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Measurable fun t : Set.Ici (0 : ℝ) =>
      regProfileRhs eps W S.f0 t (S.a t) alpha k eta := by
  let h : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  let q : ℕ → Set.Ici (0 : ℝ) → ℂ := fun n t =>
    (h n)⁻¹ • (S.a (t + h n) alpha k eta - S.a t alpha k eta)
  have hhpos : ∀ n, 0 < h n := by
    intro n
    dsimp [h]
    positivity
  have hq : ∀ n, Measurable (q n) := by
    intro n
    have hm := regMoment_joint_measurable_of_solution S hsm ha
    have hm1 : Measurable (fun t : Set.Ici (0 : ℝ) => S.a (t + h n) alpha k eta) :=
      hm.comp (show Measurable (fun t : Set.Ici (0 : ℝ) =>
        ((⟨t + h n, add_nonneg t.property (hhpos n).le⟩ : Set.Ici (0 : ℝ)), (k, eta))) by
          fun_prop)
    have hm0 : Measurable (fun t : Set.Ici (0 : ℝ) => S.a t alpha k eta) :=
      hm.comp (show Measurable (fun t : Set.Ici (0 : ℝ) => (t, (k, eta))) by fun_prop)
    exact (hm1.sub hm0).const_smul ((h n)⁻¹ : ℝ)
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.mpr ?_)
  intro t
  have hune : ∀ n, (t : ℝ) + h n ≠ t := fun n hn => by
    have := hhpos n
    linarith
  have hutend : Tendsto (fun n => (t : ℝ) + h n) atTop (𝓝[≠] (t : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hune)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd := S.heqn t t.property alpha ha k eta
  simpa only [q, h, Function.comp_def, slope_def_module, add_sub_cancel_left, regProfileRhs] using
    (hasDerivAt_iff_tendsto_slope.mp hd).comp hutend

/-- The retained pointwise right-hand side is interval-integrable on every forward finite
interval.  The measurable derivative above is dominated by the constant from the existing
window-uniform Gevrey bound. -/
theorem regProfileRhs_intervalIntegrable_of_solution {P : LDParameters d} {eps : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t alpha) ∧
          GevBound lam' P.s G (regProfileRhs eps W S.f0 t (S.a t) alpha))
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun tau => regProfileRhs eps W S.f0 tau (S.a tau) alpha k eta)
      volume 0 t := by
  obtain ⟨lam', G, hlam', hG⟩ := hgev t
  have hlam : 0 ≤ lam' := (le_trans (lam_pos P 0).le hlam'.le)
  have hmeas : AEStronglyMeasurable
      (fun tau : ℝ => regProfileRhs eps W S.f0 tau (S.a tau) alpha k eta)
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    have hm := measurable_regProfileRhs_of_solution S hsm ha k eta
    have hclamp : Measurable (fun tau : ℝ =>
        (⟨max tau 0, le_max_right tau 0⟩ : Set.Ici (0 : ℝ))) :=
      (measurable_id.max measurable_const).subtype_mk
    have hambient : AEStronglyMeasurable
        (fun tau : ℝ => regProfileRhs eps W S.f0 (max tau 0)
          (S.a (max tau 0)) alpha k eta) volume :=
      (hm.comp hclamp).aestronglyMeasurable
    refine hambient.restrict.congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun tau htau => ?_)
    simp only [max_eq_left htau.1]
  have hconst : IntegrableOn (fun _ : ℝ => G) (Set.Icc (0 : ℝ) t) volume := by
    exact integrableOn_const (measure_Icc_lt_top.ne)
  have hint : IntegrableOn
      (fun tau : ℝ => regProfileRhs eps W S.f0 tau (S.a tau) alpha k eta)
      (Set.Icc (0 : ℝ) t) volume := by
    refine hconst.mono' hmeas ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun tau htau => ?_)
    exact GevBound.norm_le hlam (hG tau htau alpha ha).2 k eta
  have huIcc : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht
  exact (huIcc ▸ hint : IntegrableOn _ (Set.uIcc (0 : ℝ) t) volume).intervalIntegrable

end

end Limit

end LandauDamping
