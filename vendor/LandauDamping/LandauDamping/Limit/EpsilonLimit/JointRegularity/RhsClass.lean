import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsDecay

/-!
# R8 Stage 2f — the profile equation's right-hand side belongs to the decay class

`JointRegularity/RhsDecay.lean` bounds the two terms of `eq:unreg-profile` at `α = 0` separately.
This module adds them, supplies the fibre continuity the class also asks for, and concludes

    HasMixedGevreyDecay (unregProfileRhs W f⁰ t (fun _ => â₀) 0) C′ λ′ s ,

first at abstract data and then at the landed `ε`-limit with **no** hypothesis beyond the setup.

That packaging is the point.  `∂_t â₀` is now a member of exactly the class Stage 1 runs on, so
every consequence already proved for a coefficient field — velocity-moment integrability of every
fibre, lattice summability of the fibre masses, continuity and differentiability of the double
inversion — applies to the time derivative verbatim, and the time direction of the reconstruction
costs no further estimate.

## The rate

`λ′ = min(λ, λ₀)/4`.  Three quarters of the exponent are spent: one half on the shear splitting
(one half becomes the answer's decay, one half pays for the internal-mode sum) and one further
quarter on the polynomial factors.  `λ₀` enters through the equilibrium's analytic localization and
is independent of `λ`, whence the minimum.  Nothing here tries to be sharp in the rate: the
register entry asks for a bound *at any* `λ′ > 0`, because every downstream use is a summability or
integrability statement.

## Fibre continuity, and why it is free here

The class carries `fiber_cont`, continuity of `η ↦ (∂_t â₀)(k, η)`.  For the background term this
is the equilibrium's own regularity; for the quadratic term it needs the internal-mode series to
converge *uniformly in* `η`, which the estimate of `RhsDecay.lean` gives outright: its
`(k,η)`-factor `‖η − tk‖·e^{−(λ/2)⟨k,η⟩^s}` is bounded by the `η`-free constant
`(1+T)·K(λ/4, s, 1)`, so `continuous_tsum` applies against an `η`-free majorant.  This is the same
absorption that produces the decay, read at `η` fixed and `ℓ` summed.

Interval and regime: the horizon `[0, T]`, every lattice mode, every velocity frequency; Gevrey
order `s ∈ (0,1]`, at the `ε`-limit `P.s ∈ (1/3,1)`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The combined constants -/

/-- The Gevrey rate of the right-hand side: a quarter of the smaller of the profile's and the
equilibrium's rates. -/
def rhsGevreyRate (lam lam0 : ℝ) : ℝ := min lam lam0 / 4

/-- The Gevrey amplitude of the right-hand side: background plus quadratic. -/
def rhsGevreyConst (d : ℕ) (C_W Ca C_f0 lam lam0 s T : ℝ) : ℝ :=
  bgGevreyConst d C_W Ca C_f0 lam lam0 s T + quadGevreyConst d C_W Ca lam s T

theorem rhsGevreyRate_pos {lam lam0 : ℝ} (hlam : 0 < lam) (hlam0 : 0 < lam0) :
    0 < rhsGevreyRate lam lam0 := by
  have : (0 : ℝ) < min lam lam0 := lt_min hlam hlam0
  rw [rhsGevreyRate]
  linarith

theorem rhsGevreyRate_le_quad (lam lam0 : ℝ) :
    rhsGevreyRate lam lam0 ≤ lam / 4 := by
  have h : min lam lam0 ≤ lam := min_le_left _ _
  rw [rhsGevreyRate]
  linarith

theorem rhsGevreyRate_le_bg {lam lam0 : ℝ} (hlam : 0 ≤ lam) (hlam0 : 0 ≤ lam0) :
    rhsGevreyRate lam lam0 ≤ bgGevreyRate lam lam0 := by
  have h : (0 : ℝ) ≤ min lam lam0 := le_min hlam hlam0
  rw [rhsGevreyRate, bgGevreyRate]
  linarith

theorem quadGevreyConst_nonneg (d : ℕ) {C_W Ca lam s T : ℝ} (hCW0 : 0 ≤ C_W)
    (hlam : 0 < lam) (hs0 : 0 < s) (hT : 0 ≤ T) :
    0 ≤ quadGevreyConst d C_W Ca lam s T := by
  have hK : (0 : ℝ) < gevreyTailConst (lam / 4) s 1 :=
    gevreyTailConst_pos (by linarith) hs0 zero_le_one
  have hmass := shearGevreyMass_nonneg d lam s
  rw [quadGevreyConst]
  have h1 : (0 : ℝ) ≤ (d : ℝ) * (C_W * Ca ^ 2) := by positivity
  have h2 : (0 : ℝ) ≤ (1 + T) * gevreyTailConst (lam / 4) s 1 := by
    have : (0 : ℝ) ≤ 1 + T := by linarith
    exact mul_nonneg this hK.le
  exact mul_nonneg (mul_nonneg h1 h2) hmass

theorem bgGevreyConst_nonneg (d : ℕ) {C_W Ca C_f0 lam lam0 s T : ℝ} (hCW0 : 0 ≤ C_W)
    (hCa : 0 ≤ Ca) (hCf0 : 0 ≤ C_f0) (hlam : 0 < lam) (hlam0 : 0 < lam0) (hs0 : 0 < s)
    (hT : 0 ≤ T) :
    0 ≤ bgGevreyConst d C_W Ca C_f0 lam lam0 s T := by
  have hnu : (0 : ℝ) < min lam lam0 := lt_min hlam hlam0
  have hK : (0 : ℝ) < gevreyTailConst (bgGevreyRate lam lam0) s 2 := by
    refine gevreyTailConst_pos ?_ hs0 (by norm_num)
    rw [bgGevreyRate]
    linarith
  rw [bgGevreyConst]
  have h1 : (0 : ℝ) ≤ (d : ℝ) * (C_W * Ca * C_f0) := by positivity
  have h2 : (0 : ℝ) ≤ (1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2 := by
    have : (0 : ℝ) ≤ 1 + T := by linarith
    exact mul_nonneg this hK.le
  exact mul_nonneg (mul_nonneg h1 (Real.exp_pos _).le) h2

/-! ## The right-hand side, at `α = 0`, split into its two terms -/

/-- `eq:unreg-profile`'s right-hand side at `α = 0` and at a *constant* moment family, written as
the difference of the two terms `RhsDecay.lean` estimates.

`unregQuad_zero` is the unconditional `α = 0` collapse of the quadratic binder; the two `Pi.neg`
unfoldings are the only other content. -/
theorem unregProfileRhs_zero_eq (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) (b : MixedCoeffField d d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    unregProfileRhs W f0 t (fun _ => b) 0 k eta
      = -(shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta)
        - shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta := by
  rw [unregProfileRhs_apply, unregQuad_zero]

/-! ## The pointwise Gevrey bound -/

/-- **The deferral `MATH-R8-time-derivative-decay`'s missing estimate.**

    ‖unregProfileRhs W f⁰ t (fun _ => b) 0 (k, η)‖ ≤ C′·e^{−λ′⟨k,η⟩^s} ,   `λ′ = min(λ,λ₀)/4` ,

for every `t ∈ [0,T]`, every lattice mode and every velocity frequency, with `C′` and `λ′` free of
all three.  The register entry asks for exactly this, "on the horizon, at any `λ′ > 0`".

The two summands are `norm_shearDot_gradVCoeff_gevrey_le` and `norm_shearDot_dtMul_gevrey_le`; the
only work here is relaxing their two different rates to their common lower bound. -/
theorem norm_unregProfileRhs_zero_gevrey_le {W : LatticeVec d → ℂ}
    {C_W gamma Ca C_f0 lam lam0 s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), f0 alpha m xi = 0)
    (hlam0 : 0 < lam0)
    (hf0dec : ∀ xi : EuclideanSpace ℝ (Fin d), ‖f0 0 0 xi‖ ≤ C_f0 * Real.exp (-(lam0 * ‖xi‖)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖unregProfileRhs W f0 t (fun _ => b) 0 k eta‖
      ≤ rhsGevreyConst d C_W Ca C_f0 lam lam0 s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hCf0 : (0 : ℝ) ≤ C_f0 := by
    have h := hf0dec 0
    have hpos : (0 : ℝ) < Real.exp (-(lam0 * ‖(0 : EuclideanSpace ℝ (Fin d))‖)) := Real.exp_pos _
    nlinarith [norm_nonneg (f0 0 0 (0 : EuclideanSpace ℝ (Fin d)))]
  have hMB : (0 : ℝ) ≤ mixedBracket k eta ^ s :=
    (Real.rpow_pos_of_pos (mixedBracket_pos k eta) s).le
  have hbg := norm_shearDot_gradVCoeff_gevrey_le (d := d) hgam hCW0 hW hCa hlam hs0 hs1 hb
    hf0hom hlam0 hf0dec ht k eta
  have hq := norm_shearDot_dtMul_gevrey_le (d := d) hgam hCW0 hW hCa hlam hs0 hs1 hb ht k eta
  have hbgC := bgGevreyConst_nonneg d hCW0 hCa hCf0 hlam hlam0 hs0 hT
  have hqC := quadGevreyConst_nonneg d (Ca := Ca) hCW0 hlam hs0 hT
  -- relax the two rates to their common lower bound
  have hrelax : ∀ r : ℝ, rhsGevreyRate lam lam0 ≤ r →
      Real.exp (-(r * mixedBracket k eta ^ s))
        ≤ Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
    intro r hr
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hr hMB
    linarith
  have hbg' : ‖shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta‖
      ≤ bgGevreyConst d C_W Ca C_f0 lam lam0 s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
    hbg.trans (mul_le_mul_of_nonneg_left
      (hrelax _ (rhsGevreyRate_le_bg hlam.le hlam0.le)) hbgC)
  have hq' : ‖shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta‖
      ≤ quadGevreyConst d C_W Ca lam s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
    hq.trans (mul_le_mul_of_nonneg_left
      (hrelax _ (rhsGevreyRate_le_quad lam lam0)) hqC)
  rw [unregProfileRhs_zero_eq]
  calc ‖-(shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta)
        - shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta‖
      ≤ ‖-(shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta)‖
          + ‖shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta‖ := norm_sub_le _ _
    _ = ‖shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta‖
          + ‖shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta‖ := by rw [norm_neg]
    _ ≤ bgGevreyConst d C_W Ca C_f0 lam lam0 s T
            * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s))
          + quadGevreyConst d C_W Ca lam s T
            * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
        add_le_add hbg' hq'
    _ = rhsGevreyConst d C_W Ca C_f0 lam lam0 s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
        rw [rhsGevreyConst]
        ring

/-! ## Fibre continuity of the right-hand side -/

/-- **The background fibre is continuous in the velocity frequency.**  The homogeneous collapse
makes it a finite `j`-sum; each summand is the equilibrium's own fibre composed with the shift
`η ↦ η − t·k`, times a coordinate. -/
theorem continuous_shearDot_gradVCoeff_freq {W : LatticeVec d → ℂ} {b : MixedCoeffField d d}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), f0 alpha m xi = 0)
    (hf0cont : Continuous (f0 0 0)) (t : ℝ) (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta) := by
  classical
  have hshift : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) :=
    continuous_id.sub continuous_const
  have heq : (fun eta : EuclideanSpace ℝ (Fin d) =>
        shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta)
      = fun eta : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d,
          bareFieldCoeff W b t k j
            * (Complex.I * ((((eta - t • latticeToEuclidean k) j : ℝ)) : ℂ)
              * f0 0 0 (eta - t • latticeToEuclidean k)) := by
    funext eta
    rw [shearDot_gradVCoeff_of_homogeneous hf0hom t (bareFieldCoeff W b t) 0 k eta]
    exact Finset.sum_congr rfl fun j _ => by rw [gradVCoeff_zero_apply]
  rw [heq]
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  refine Continuous.mul (continuous_const.mul ?_) (hf0cont.comp hshift)
  exact Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hshift)

/-- **The quadratic fibre is continuous in the velocity frequency.**

`continuous_tsum` against an `η`-free majorant.  That majorant exists because the estimate of
`RhsDecay.lean` already absorbed the only `η`-growing factor: discarding its
`e^{−(λ/4)⟨k,η⟩^s} ≤ 1` leaves `d·C_W·C_a²·(1+T)·K(λ/4,s,1)` times the summable `ℓ`-profile. -/
theorem continuous_shearDot_dtMul_freq {W : LatticeVec d → ℂ} {C_W gamma Ca lam s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hbcont : ∀ m : LatticeVec d, Continuous (b m))
    (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta) := by
  classical
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hK : (0 : ℝ) < gevreyTailConst (lam / 4) s 1 :=
    gevreyTailConst_pos (by linarith) hs0 zero_le_one
  set A : ℝ := (d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1) with hA
  have hA0 : (0 : ℝ) ≤ A := by
    rw [hA]
    have h1 : (0 : ℝ) ≤ (d : ℝ) * (C_W * Ca ^ 2) := by positivity
    have h2 : (0 : ℝ) ≤ (1 + T) * gevreyTailConst (lam / 4) s 1 :=
      mul_nonneg (by linarith) hK.le
    exact mul_nonneg h1 h2
  have hsum : Summable (fun l : LatticeVec d =>
      A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) :=
    (summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d)
      (c := lam / 2) (s := s) (by linarith) hs0).mul_left A
  have hbnd : ∀ (l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖
        ≤ A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
    intro l eta
    refine (norm_shearTerm_dtMul_gevrey_le hgam hCW0 hW hCa hlam hs0 hs1 hb ht k eta l).trans ?_
    have hle1 : Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have hb1 : (0 : ℝ) ≤ mixedBracket k eta ^ s :=
        (Real.rpow_pos_of_pos (mixedBracket_pos k eta) s).le
      nlinarith
    have hfac : (0 : ℝ) ≤ latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)) :=
      mul_nonneg (latticeNorm_nonneg l) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right ?_ hfac
    have hA0' : (0 : ℝ) ≤ (d : ℝ) * (C_W * Ca ^ 2)
        * ((1 + T) * gevreyTailConst (lam / 4) s 1) := by
      rw [hA] at hA0
      exact hA0
    calc (d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s))
        ≤ (d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1) * 1 :=
          mul_le_mul_of_nonneg_left hle1 hA0'
      _ = A := by rw [hA]; ring
  have hcont : ∀ l : LatticeVec d, Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l) := by
    intro l
    have hshift : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
        eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) :=
      continuous_id.sub continuous_const
    refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
    have heq : (fun eta : EuclideanSpace ℝ (Fin d) =>
          dtMul t b j (k - l) (eta - t • latticeToEuclidean l))
        = fun eta : EuclideanSpace ℝ (Fin d) =>
            Nonlinear.dtSymbol t (k - l) (eta - t • latticeToEuclidean l) j
              * b (k - l) (eta - t • latticeToEuclidean l) := by
      funext eta
      rw [dtMul_apply]
    rw [heq]
    exact ((continuous_dtSymbol_fibre t (k - l) j).comp hshift).mul ((hbcont (k - l)).comp hshift)
  exact continuous_tsum hcont hsum hbnd

/-- **The right-hand side's fibre is continuous in the velocity frequency.** -/
theorem continuous_unregProfileRhs_zero_freq {W : LatticeVec d → ℂ}
    {C_W gamma Ca lam s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hbcont : ∀ m : LatticeVec d, Continuous (b m))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), f0 alpha m xi = 0)
    (hf0cont : Continuous (f0 0 0))
    (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      unregProfileRhs W f0 t (fun _ => b) 0 k eta) := by
  have heq : (fun eta : EuclideanSpace ℝ (Fin d) =>
        unregProfileRhs W f0 t (fun _ => b) 0 k eta)
      = fun eta : EuclideanSpace ℝ (Fin d) =>
          -(shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta)
            - shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta := by
    funext eta
    exact unregProfileRhs_zero_eq W f0 t b k eta
  rw [heq]
  exact (continuous_shearDot_gradVCoeff_freq hf0hom hf0cont t k).neg.sub
    (continuous_shearDot_dtMul_freq hgam hCW0 hW hCa hlam hs0 hs1 hb hbcont ht k)

/-! ## The decay class, at abstract data -/

/-- **The register entry `MATH-R8-time-derivative-decay`, discharged.**

`∂_t â₀ = unregProfileRhs W f⁰ t â₀ 0` belongs to the *same* joint Gevrey decay class the
reconstruction's Stage-1 hypotheses are stated at, at the rate `min(λ, λ₀)/4` and with a constant
free of the time, the mode and the velocity frequency.

Everything `ClassicalReconstruction.lean` and `JointRegularity/*.lean` prove for a member of the
class therefore holds for the time derivative of the coefficient field, which is exactly what the
`∂_t` direction of the reconstruction needs. -/
theorem hasMixedGevreyDecay_unregProfileRhs_zero {W : LatticeVec d → ℂ}
    {C_W gamma Ca C_f0 lam lam0 s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hbcont : ∀ m : LatticeVec d, Continuous (b m))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), f0 alpha m xi = 0)
    (hf0cont : Continuous (f0 0 0)) (hlam0 : 0 < lam0)
    (hf0dec : ∀ xi : EuclideanSpace ℝ (Fin d), ‖f0 0 0 xi‖ ≤ C_f0 * Real.exp (-(lam0 * ‖xi‖)))
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasMixedGevreyDecay (unregProfileRhs W f0 t (fun _ => b) 0)
      (rhsGevreyConst d C_W Ca C_f0 lam lam0 s T) (rhsGevreyRate lam lam0) s where
  lam_pos := rhsGevreyRate_pos hlam hlam0
  s_pos := hs0
  fiber_cont := fun k =>
    continuous_unregProfileRhs_zero_freq hgam hCW0 hW hCa hlam hs0 hs1 hb hbcont
      hf0hom hf0cont ht k
  norm_le := fun k eta =>
    norm_unregProfileRhs_zero_gevrey_le hgam hCW0 hW hCa hlam hs0 hs1 hb hf0hom hlam0 hf0dec ht
      k eta

end

end Limit

end LandauDamping
