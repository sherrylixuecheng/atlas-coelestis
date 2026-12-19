import LandauDamping.Limit.EpsilonLimit.Instance
import LandauDamping.Limit.RegLicence.Numerical
import LandauDamping.Limit.RegLicence.QualFibre

/-!
# Original-parameter epsilon-uniform class bounds

The construction consumes retained energy at `P`, without shifted initial, Gevrey or smallness
data. It uses the trace-order condition `d / 2 + 2 ≤ floor P.m`, implied by the public
`m > d + 4` budget. The class's qualitative range is `max (floor P.m) (d / 2 + 2)` and its
numerical trace sum stops at `d / 2 + 2`; both follow by restriction of retained data here.

The two equilibrium fields in `RegClassQual` remain antecedents at the returned family.
Forcing measurability and signed pairing integrability also remain antecedents until the
concrete analytic construction is connected. The class is asserted on the positive closure
window; padding outside it does not assert initial pinning there and does not solve the
remaining scale-window interface of `EpsilonLimitSetup`.

These are tracked by `MATH-P15D-regclass-globaldata`,
`MATH-R8-epsilonlimitsetup-uniform-regclass` and `DEC-P23-headline-licences`.
Source implementation only; Lean verification is deferred for the combined packet.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The qualitative half of the residual -/

/-- **The fields of `Limit.RegClassResidual` that are neither numerical nor consequences of the
top-range Gevrey finiteness.**

Two statements, neither mentioning the class constant `M`, and both about the equilibrium `S.f0`:
its own finiteness and its measurability.  Every other field of the residual is a theorem at the
constructed solution — see `Limit.regClassResidual_of_qual`.

A third field, `hint`, stood here until 2026-09-05 and was **deleted, not narrowed**: it was
redundant at `α = 0` (`Limit.RegClass.hint_zero_at`) and no consumer in the tree ever spent it at
any other index.  See the module docstring and `MATH-P15D-regclass-globaldata`.

Interval and regime: no time binder survives; the retained moment range `|α| ≤ ⌊m⌋`; the Sobolev
order `q₀ + 1` for the equilibrium's finiteness. -/
structure RegClassQual (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (q0 : ℝ) (S : RegProfileSolution P eps W) where
  hf0 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    l1L2Norm (S.f0 alpha) ≠ ⊤
      ∧ weightedCoeffSq (sobolevWeight (q0 + 1))
          (mixedCoeffUncurry (S.f0 alpha)) ≠ ⊤
  hf0meas : ∀ alpha : Fin d → ℕ,
    AEStronglyMeasurable (mixedCoeffUncurry (S.f0 alpha)) (coeffMeasure d d)

/-- **`Limit.RegClassResidual.hfin` costs nothing beyond the top-range Gevrey finiteness.**

The Gevrey conjunct is the restriction of `hfinTop` to the retained range; the bare Sobolev conjunct
is the pointwise domination `Limit.sobolevWeight_le_sobolevGevreyWeight` at `p_mid ≤ σ + 1`, which
is `Limit.pmidAdmissible`, fed to `weightedCoeffSq_mono_weight`.

Interval and regime: the forward half-line; the retained moment range; `pmidAdmissible P q₀`. -/
theorem hfin_of_hfinTop (P : LDParameters d) {eps q0 : ℝ} {W : LatticeVec d → ℂ}
    {S : RegProfileSolution P eps W} (hpm : pmidAdmissible P q0)
    (hfinTop : ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf q0 d))
          (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤
        ∧ weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤ := by
  intro t ht alpha halpha
  have hmem : alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
    rw [mem_multiIndexLeDeg] at halpha ⊢
    omega
  have hgev := hfinTop t ht alpha hmem
  refine ⟨?_, hgev⟩
  refine ne_top_of_le_ne_top hgev ?_
  exact weightedCoeffSq_mono_weight
    (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t hpm.2.le k eta) _

/-- **The residual, from its qualitative half and the construction's own output.**

The twelve fields this supplies are the nine that `Limit/RegLicence/Numerical.lean` and the
construction between them prove — `hbconj`, `hfinTop`, the two conjuncts of `hfin`, and the six
numerical bounds — together with the three that `Limit/RegLicence/QualFibre.lean` reads off
`hfinTop` alone: `hL2`, `hL2Top` and `hl1L2`.  Nothing here is an estimate; it is the bookkeeping
that lets `Limit.regClass_of_globalData` be reached without an `M`-carrying hypothesis.

Interval and regime: as `Limit.RegClassResidual`; `pmidAdmissible P q₀`. -/
def regClassResidual_of_qual (P : LDParameters d) {eps q0 T M : ℝ} {W : LatticeVec d → ℂ}
    {S : RegProfileSolution P eps W} (hpm : pmidAdmissible P q0)
    (Q : RegClassQual P eps W q0 S)
    (hbconj : ∀ t ∈ Set.Ici (0 : ℝ), ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta))
    (hfinTop : ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤)
    (hf0bound : xmidNorm P q0 (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M)
    (hf0boundOne : xlowNorm P (q0 + 1) (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M)
    (henerTop : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ alpha ∈ multiIndexLeDeg d (d / 2 + 2),
        gevreyNormB P t (mixedCoeffUncurry (S.a t alpha)) ≤ M)
    (hener : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P t (mixedCoeffUncurry (S.a t alpha)) ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P (q0 + 1) (fun alpha => mixedCoeffUncurry (S.a t alpha)) ≤ M)
    (hboundMid : ∀ t ∈ Set.Icc (0 : ℝ) T,
      xmidNorm P q0 (fun alpha => mixedCoeffUncurry (S.a t alpha)) ≤ M) :
    RegClassResidual P eps W q0 T M S where
  hbconj := hbconj
  hL2 := by
    intro t ht k alpha halpha
    have hmem : alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
      rw [mem_multiIndexLeDeg] at halpha ⊢
      omega
    exact fibreL2_pmid_of_gevrey_fin P hpm S (max (Nat.floor P.m) (d / 2 + 2)) hfinTop t ht k alpha hmem
  hL2Top := fibreL2_pmid_of_gevrey_fin P hpm S (max (Nat.floor P.m) (d / 2 + 2)) hfinTop
  hfin := hfin_of_hfinTop P hpm hfinTop
  hfinTop := hfinTop
  hboundMid := hboundMid
  hbound := hbound
  hl1L2 := by
    intro t ht alpha halpha
    have hmem : alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
      rw [mem_multiIndexLeDeg] at halpha ⊢
      omega
    exact l1L2Norm_ne_top_of_gevrey_fin P hpm t (S.a t alpha) (hfinTop t ht.1 alpha hmem)
      (fun k => aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t alpha) k)
  hf0 := Q.hf0
  hf0meas := Q.hf0meas
  hf0bound := hf0bound
  hf0boundOne := hf0boundOne
  hener := hener
  henerTop := henerTop

/-! ## The class family, at one constant independent of the scale -/

/-- A single numerical constant for the returned scale family on the closure window.
All data are at `P`. The trace-order condition is implied by the public moment budget.
Equilibrium qualitative data and analytic licences remain disclosed antecedents;
the class and initial pinning are only asserted on the closure window.

**The horizon is quantified inside the scale family, not outside it (R10).** The numerical
budget `Limit.exists_regProfileSolution_uniformNumerical_of_classes` supplies is already of the
form `∀ T ≥ 0, ∀ t ∈ [0,T], …` at one and the same solution, so *one* family carries the class on
*every* horizon.  Hoisting the horizon out of the existential is what lets the global assembly
(`Limit/EpsilonLimit/GlobalAssembly.lean`) build every integer horizon from a single scale family
— which in turn makes cross-horizon agreement of the limiting representatives a theorem rather
than an assumption.  It is a strict strengthening: the old statement is this one at a fixed `T`.

Two further conclusions are exported, both already produced by the construction and previously
discarded: the order-`0` conjugate symmetry and the window-uniform Gevrey envelope of the profile
*and its right-hand side*, together with the smoothness of the order-`0` fibres.  The Gevrey
window is what makes the pair-level energy input of `Limit.regEnergyInput_of_gevWindowRhs`
available, hence what lets the out-of-window slots be padded (`Limit/EpsilonLimit/ZeroPad.lean`).

Interval and regime: the punctured scale window `(0, εmax]`; every horizon `T ≥ 0`; the retained
velocity-moment range `|α| ≤ ⌊m⌋`.

Faithfulness: **weaker** — as before, inherits the disclosed departures of
`Limit.exists_regProfileSolution_uniformNumerical_of_classes`. -/
theorem exists_regClassFamily_uniform_of_classes (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (MD : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ topEpsStar d P C_W gamma EC.C_f0 EC.lam0 C_HL f0 →
        SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
        ∀ epsMax : ℝ, 0 < epsMax → epsMax ≤ 1 →
          epsMax ≤ Density.eps1 P
              (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
          ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
            (∀ eps : ℝ, (S eps).f0 = f0)
              ∧ (∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ β : Fin d → ℕ, (S eps).a 0 β = f_in β)
              ∧ (∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ (t : ℝ) (k : LatticeVec d)
                  (eta : EuclideanSpace ℝ (Fin d)),
                    (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
              ∧ (∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ (t : ℝ) (k : LatticeVec d),
                    ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
              ∧ (∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ Twin : ℝ, ∃ lwin Gwin : ℝ,
                  lam P 0 < lwin ∧
                    ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                      GevBound lwin P.s Gwin ((S eps).a s α) ∧
                        GevBound lwin P.s Gwin
                          (regProfileRhs eps W (S eps).f0 s ((S eps).a s) α))
              ∧ (∀ T : ℝ, 0 ≤ T → ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
                  RegClass P eps W q0 T
                    (regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0)
                    C_W gamma N (S eps)) := by
  classical
  have hq : d < 2 * Nat.floor P.m := by omega
  obtain ⟨C_HL, hC0, hnum⟩ :=
    exists_regProfileSolution_uniformNumerical_of_classes P hq has hathr
      hq0.pmidAdmissible hCW hgam W hW hWconj EC IC MD GD hf0conj hinconj hNin hf0meas
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps0 hthr hsmall epsMax hMax0 hMax1 hMaxe
  have hwin : ∀ eps : ℝ, eps ∈ Set.Ioc (0 : ℝ) epsMax →
      ∃ S : RegProfileSolution P eps W, S.f0 = f0 ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
            S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta))
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
        ∧ (∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin (S.a s α) ∧
                GevBound lwin P.s Gwin (regProfileRhs eps W S.f0 s (S.a s) α))
        ∧ (∀ T : ℝ, 0 ≤ T → RegClass P eps W q0 T
              (regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0) C_W gamma N S) := by
    intro eps heps
    obtain ⟨S, hSf0, hinit, hconj, hfinTop, hareg, hvel, hgevwin, hf0b, hf0b1, hbds⟩ :=
      hnum eps0 heps0 hthr hsmall eps heps.1 (le_trans heps.2 hMax1)
        (le_trans heps.2 hMaxe)
    have hareg' : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)) := fun t _ k => hareg t k
    refine ⟨S, hSf0, hinit, hconj, hareg, hgevwin, ?_⟩
    intro T hT0
    have hlam1 : 0 < P.lam1 := lt_trans (lam_pos P 0) (lam_zero_lt_lam1 P)
    have Q : RegClassQual P eps W q0 S := by
      constructor
      · intro alpha halpha
        rw [hSf0]
        have hfgev := weightedCoeffSq_ne_top_of_gevBound_order P
          (r := P.sigma + 1) (mu := lam P 0) (lam_pos P 0).le hlam1
          (GD.hf0gev alpha halpha)
        refine ⟨l1L2Norm_ne_top_of_gevrey_fin P hq0.pmidAdmissible 0 _ hfgev
          (fun k => (MD.hf0contAll alpha k).aestronglyMeasurable), ?_⟩
        -- the zero-radius Gevrey weight occurs unapplied, so it has to be identified with the
        -- Sobolev weight at the level of functions before it can be rewritten
        have hwfun : sobolevGevreyWeight (d := d) (n := d) (q0 + 1) 0 P.s
            = sobolevWeight (q0 + 1) := by
          funext k eta
          rw [sobolevGevreyWeight_lam_zero, sobolevWeight_apply]
        simpa only [hwfun] using
          weightedCoeffSq_ne_top_of_gevBound_order P (r := q0 + 1) (mu := 0)
            (le_refl 0) hlam1 (GD.hf0gev alpha halpha)
      · intro alpha
        rw [hSf0]
        exact (measurable_from_prod_countable_right
          (fun k => (MD.hf0contAll alpha k).measurable)).aestronglyMeasurable
    have R : RegClassResidual P eps W q0 T
        (regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0) S :=
      regClassResidual_of_qual P hq0.pmidAdmissible Q
        (fun t _ k eta => hconj t k eta)
        (fun t ht alpha ha => hfinTop t ht alpha (by
          rw [mem_multiIndexLeDeg] at ha ⊢
          omega)) hf0b hf0b1
        (fun t ht => le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (by
            intro alpha ha
            rw [mem_multiIndexLeDeg] at ha ⊢
            omega)
          (fun alpha _ _ => gevreyNormB_nonneg P t _)) (hbds T hT0 t ht).1)
        (fun t ht => (hbds T hT0 t ht).2.1)
        (fun t ht => (hbds T hT0 t ht).2.2.1)
        (fun t ht => (hbds T hT0 t ht).2.2.2)
    exact regClass_of_globalData P heps.1 hq hq0.q0Admissible hN hCW hgam hW hWconj
      (fun t _ => hvel t) hareg'
      (s3RegX_low_of_regClassResidual P R hareg')
      (s3RegX_mid_of_regClassResidual P hq0 R hareg') R
  choose Swin hSwinf0 hSwininit hSwinconj hSwinareg hSwingev hSwinC using hwin
  choose Sout hSoutf0 using
    fun eps : ℝ => exists_regProfileSolution_f0 P eps W EC.hf0vel EC.hf0hom
  refine ⟨fun eps => if h : eps ∈ Set.Ioc (0 : ℝ) epsMax then Swin eps h else Sout eps,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · simpa only [dif_pos h] using hSwinf0 eps h
    · simpa only [dif_neg h] using hSoutf0 eps
  · intro eps heps β
    simpa only [dif_pos heps] using hSwininit eps heps β
  · intro eps heps t k eta
    simpa only [dif_pos heps] using hSwinconj eps heps t k eta
  · intro eps heps t k
    simpa only [dif_pos heps] using hSwinareg eps heps t k
  · intro eps heps Twin
    simpa only [dif_pos heps] using hSwingev eps heps Twin
  · intro T hT0 eps heps
    simpa only [dif_pos heps] using hSwinC eps heps T hT0

end

end Limit

end LandauDamping
