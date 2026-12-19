import LandauDamping.Limit.EpsilonLimit.GlobalAssembly

/-!
# R10 item 5 — the global coefficient carrier from the admissible classes

`Limit.exists_localScaleEpsilonLimitSetup_of_classes` returns one scale family carrying the
window licences at *every* horizon.  Reading it at the integer horizons `T = n + 1` and padding
each of them to the landed bundle produces a `Limit.GlobalEquationFamily` outright: the
coherence field `hS` holds because the horizons differ in nothing but their horizon field.

Every constant of the conclusion — the reaction constant `C_HL`, the smallness window `εmax`, and
the class constant `Limit.regUniformConst` — is bound **before** the horizon index, as
`AGENTS.md`'s constant convention demands.  No horizon-dependent public constant is produced.

Faithfulness: exact at the coefficient-data boundary; the analytic content is exactly that of
`Limit.exists_regClassFamily_uniform_of_classes`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **R10 item 5 — a global coefficient carrier from the admissible classes.**

The binders are those of `Limit.exists_regClassFamily_uniform_of_classes` with the horizon
removed; one admissible window `εmax` is chosen before the horizon index.  The returned family's
`n`-th horizon reaches time `n + 1`, so every nonnegative time is *interior* to some horizon.

Interval and regime: integer horizons `T = n + 1`; the punctured scale window `(0, εmax]`; the
retained range `|α| ≤ ⌊m⌋`.

Faithfulness: **weaker** — inherits the disclosed departures of
`Limit.exists_regClassFamily_uniform_of_classes` verbatim; nothing horizon-dependent is added. -/
theorem exists_globalEquationFamily_of_classes (P : LDParameters d)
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
          ∃ H : GlobalEquationFamily P,
            (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.W = W)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.q0 = q0)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.C_W = C_W)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.gamma = gamma)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.N = N)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M
                  = regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
              ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.f0 = f0)
              ∧ (∀ n : ℕ, ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ alpha : Fin d → ℕ,
                  ((H.horizon n).toEpsilonLimitSetup.S eps).a 0 alpha = f_in alpha) := by
  classical
  obtain ⟨C_HL, hC0, hloc⟩ :=
    exists_localScaleEpsilonLimitSetup_of_classes P htrace has hathr hq0 hN hCW hgam W hW hWconj
      EC IC MD GD hf0conj hinconj hNin hf0meas
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps0 hthr hsmall epsMax hMax0 hMax1 hMaxe
  obtain ⟨D, hDW, hDq0, hDCW, hDgamma, hDN, hDf0, hDfin, hDeps, hDM, hDT, hDS⟩ :=
    hloc eps0 heps0 hthr hsmall epsMax hMax0 hMax1 hMaxe
  -- the integer horizons
  set Th : ℕ → ℝ := fun n => (n : ℝ) + 1 with hTh
  have hTh0 : ∀ n : ℕ, 0 ≤ Th n := by
    intro n
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [hTh]
    linarith
  set Hh : ℕ → EpsilonLimitEquationSetup P :=
    fun n => (D (Th n)).toEpsilonLimitEquationSetup with hHh
  -- the padded families agree across horizons
  have hpad : ∀ (m n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((D (Th m)).paddedFamily eps).a t alpha = ((D (Th n)).paddedFamily eps).a t alpha := by
    intro m n eps t alpha
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · have hm : eps ∈ Set.Ioc (0 : ℝ) (D (Th m)).epsMax := by rw [hDeps (Th m)]; exact h
      have hn : eps ∈ Set.Ioc (0 : ℝ) (D (Th n)).epsMax := by rw [hDeps (Th n)]; exact h
      rw [(D (Th m)).paddedFamily_a_of_mem hm, (D (Th n)).paddedFamily_a_of_mem hn]
      exact hDS (Th m) (Th n) eps t alpha
    · have hm : eps ∉ Set.Ioc (0 : ℝ) (D (Th m)).epsMax := by rw [hDeps (Th m)]; exact h
      have hn : eps ∉ Set.Ioc (0 : ℝ) (D (Th n)).epsMax := by rw [hDeps (Th n)]; exact h
      rw [(D (Th m)).paddedFamily_a_of_not_mem hm t alpha,
        (D (Th n)).paddedFamily_a_of_not_mem hn t alpha]
  have hfz : ∀ n : ℕ, (Hh n).toEpsilonLimitSetup.f0 = f0 := by
    intro n
    change ((D (Th n)).paddedFamily 0).f0 = f0
    rw [(D (Th n)).paddedFamily_f0 0, hDf0 (Th n)]
  have hTeq : ∀ n : ℕ, (Hh n).toEpsilonLimitSetup.T = (n : ℝ) + 1 := by
    intro n
    change (D (Th n)).T = (n : ℝ) + 1
    rw [hDT (Th n) (hTh0 n)]
  refine ⟨{ horizon := Hh
            cover := ?_
            hW := ?_
            hq0 := ?_
            hC_W := ?_
            hgamma := ?_
            hN := ?_
            hM := ?_
            hS := ?_
            hf0 := ?_
            hconj := ?_ },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hTeq n]
    linarith
  · intro m n
    change (D (Th m)).W = (D (Th n)).W
    rw [hDW (Th m), hDW (Th n)]
  · intro m n
    change (D (Th m)).q0 = (D (Th n)).q0
    rw [hDq0 (Th m), hDq0 (Th n)]
  · intro m n
    change (D (Th m)).C_W = (D (Th n)).C_W
    rw [hDCW (Th m), hDCW (Th n)]
  · intro m n
    change (D (Th m)).gamma = (D (Th n)).gamma
    rw [hDgamma (Th m), hDgamma (Th n)]
  · intro m n
    change (D (Th m)).N = (D (Th n)).N
    rw [hDN (Th m), hDN (Th n)]
  · intro m n
    change (D (Th m)).M = (D (Th n)).M
    rw [hDM (Th m), hDM (Th n)]
  · intro m n eps t alpha
    exact hpad m n eps t alpha
  · intro m n
    rw [hfz m, hfz n]
  · intro n eps heps t k eta
    exact (D (Th n)).toEpsilonLimitEquationSetup_conj eps t k eta
  · intro n; exact hDW (Th n)
  · intro n; exact hDq0 (Th n)
  · intro n; exact hDCW (Th n)
  · intro n; exact hDgamma (Th n)
  · intro n; exact hDN (Th n)
  · intro n; exact hDM (Th n)
  · intro n; exact hTeq n
  · intro n; exact hfz n
  · intro n eps heps alpha
    have hmem : eps ∈ Set.Ioc (0 : ℝ) (D (Th n)).epsMax := by rw [hDeps (Th n)]; exact heps
    change ((D (Th n)).paddedFamily eps).a 0 alpha = f_in alpha
    rw [(D (Th n)).paddedFamily_a_of_mem hmem, (D (Th n)).hinit eps hmem alpha,
      hDfin (Th n)]

/-- **The global coefficient carrier at a *given* scale family (R11 Part C).**

`Limit.exists_globalEquationFamily_of_residual` with the family hoisted out of the existential.
The six clauses asked of `S` are the six `Limit.exists_regProfileFamily_of_classes` returns, so
that theorem's output is one admissible input; the reason for the hoist is that R11 Part C needs
the horizon family built from the family of `Limit.exists_uniform_fieldCoeff_bound_of_classes`,
which *also* carries P14's bundle and hence `thm:MV`'s field display. Building both from one
family is what makes the four clauses of `thm:MV` clauses about **one** solution rather than four
statements about four `Classical.choose` witnesses — the content of
`MATH-R10-comparator-carrier-gap`.

The last conjunct, `((H.horizon n).S eps).a t alpha = (S eps).a t alpha`, is the load-bearing one:
every statement proved at the given family transports to the carrier through it.

Interval and regime: integer horizons `T = n + 1`; every positive scale; the retained range
`|α| ≤ ⌊m⌋`.

Faithfulness: exact (a structural hoist). -/
theorem exists_globalEquationFamily_of_family (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hSf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hSinit : ∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    (hSconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
        (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
    (M : ℝ)
    (hres : ∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
      RegClassResidual P eps W q0 T M (S eps)) :
    ∃ H : GlobalEquationFamily P,
      (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.W = W)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.q0 = q0)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.C_W = C_W)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.gamma = gamma)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.N = N)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.f0 = f0)
        ∧ (∀ (n : ℕ) (eps : ℝ), 0 < eps → ∀ alpha : Fin d → ℕ,
            ((H.horizon n).toEpsilonLimitSetup.S eps).a 0 alpha = f_in alpha)
        ∧ (∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
            ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha) := by
  classical
  have hTh : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) + 1 := by
    intro n
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  choose Dh hDW hDT hDq0 hDCW hDM hDgamma hDN hDf0 hDinit hDS hDconj using
    fun n : ℕ => exists_epsilonLimitEquationSetup_of_family P hq hq0 hN hCW hgam W hW hWconj EC
      S hSf0 hSinit hSareg hSvel hSgev hSconj ((n : ℝ) + 1) (hTh n) M
      (hres ((n : ℝ) + 1) (hTh n))
  have hfz : ∀ n : ℕ, (Dh n).toEpsilonLimitSetup.f0 = f0 := by
    intro n
    change ((Dh n).toEpsilonLimitSetup.S 0).f0 = f0
    exact hDf0 n 0
  refine ⟨{ horizon := Dh
            cover := ?_
            hW := ?_
            hq0 := ?_
            hC_W := ?_
            hgamma := ?_
            hN := ?_
            hM := ?_
            hS := ?_
            hf0 := ?_
            hconj := ?_ },
    hDW, hDq0, hDT, hDM, hDCW, hDgamma, hDN, hfz, hDinit, hDS⟩
  · intro n
    rw [hDT n]
    linarith
  · intro m n; rw [hDW m, hDW n]
  · intro m n; rw [hDq0 m, hDq0 n]
  · intro m n; rw [hDCW m, hDCW n]
  · intro m n; rw [hDgamma m, hDgamma n]
  · intro m n; rw [hDN m, hDN n]
  · intro m n; rw [hDM m, hDM n]
  · intro m n eps t alpha
    rw [hDS m eps t alpha, hDS n eps t alpha]
  · intro m n; rw [hfz m, hfz n]
  · intro n eps heps t k eta
    exact hDconj n eps heps t k eta

/-- **The global coefficient carrier on the residual route, with no `Limit.InitialClass`.**

`Limit.exists_globalEquationFamily_of_classes` reaches the analytic class through
`Limit.exists_regClassFamily_uniform_of_classes`, which buys an `ε`-uniform constant and pays for
it with `Limit.InitialClass` at the datum.  This constructor takes the other route, the one the
landed headline `Limit.exists_publicVlasovSolution` already takes: the class residual is an
antecedent **inside** the existential, at the returned scale family, and no datum class is asked
for.  The horizon now sits inside that antecedent too, so one family serves every horizon and the
coherence field `hS` is `rfl`.

Use this when the hypothesis list matters (the public assembly) and
`exists_globalEquationFamily_of_classes` when the `ε`-uniform constant matters.

**Four conjuncts added 2026-09-11 (R11 Part B).**  Three are about the returned family `S` and
were already in hand in the proof but discarded: order-`0` fibre smoothness, the velocity-moment
naming predicate, and the **horizon-uniform Gevrey window** `hgev` -- an envelope at a radius
`lwin > λ†(0) ≥ λ†(t)`, which is exactly the strict radius surplus
`Limit.S3RegX_gevrey_of_gevBound_abstract` needs to produce the Gevrey-weighted `S3RegX` and `L²`
clauses at the solution weight `(σ+1, λ†(t), s)`.  The fourth,
`(H.horizon n).M = M`, pins the carrier's class constant to the residual's, which is what makes
`Limit.RegClass.hener` an `ε`-**uniform** energy bound at the carrier.  Together they are what
lets `Limit.ScatteringData.hstream` be built at the global carrier; nothing is weakened, since
every one of the four is a new conjunct of the conclusion.

Interval and regime: integer horizons `T = n + 1`; every positive scale; the retained range
`|α| ≤ ⌊m⌋`.

Faithfulness: **weaker** — exactly as `Limit.exists_epsilonLimitEquationSetup_of_classes`, whose
disclosed departures it inherits verbatim; the residual is asked at the returned family, so it
cannot be satisfied by choosing a convenient one. -/
theorem exists_globalEquationFamily_of_residual (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
          ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
                GevBound lwin P.s Gwin
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ ∀ M : ℝ,
        (∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
          RegClassResidual P eps W q0 T M (S eps)) →
        ∃ H : GlobalEquationFamily P,
          (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.W = W)
            ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.q0 = q0)
            ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
            ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
            ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.f0 = f0)
            ∧ (∀ (n : ℕ) (eps : ℝ), 0 < eps → ∀ alpha : Fin d → ℕ,
                ((H.horizon n).toEpsilonLimitSetup.S eps).a 0 alpha = f_in alpha)
            ∧ (∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
                ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha) := by
  classical
  obtain ⟨S, hSf0, hSinit, hSareg, hSvel, hSgev, hSconj, _hmain⟩ :=
    exists_epsilonLimitEquationSetup_of_classes P hq hq0 hN hCW hgam W hW hWconj EC MD GD
      hf0conj hinconj hNin
  refine ⟨S, hSareg, hSvel, hSgev, fun M hres => ?_⟩
  obtain ⟨H, hDW, hDq0, hDT, hDM, -, -, -, hfz, hDinit, hDS⟩ :=
    exists_globalEquationFamily_of_family P hq hq0 hN hCW hgam W hW hWconj EC
      S hSf0 hSinit hSareg hSvel hSgev hSconj M hres
  exact ⟨H, hDW, hDq0, hDT, hDM, hfz, hDinit, hDS⟩

end

end Limit

end LandauDamping
