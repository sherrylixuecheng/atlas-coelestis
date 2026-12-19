import LandauDamping.Limit.GlobalData.Data13
import LandauDamping.Limit.GlobalData.Energy
import LandauDamping.Limit.GlobalData.ForcingPair
import LandauDamping.Limit.GlobalData.GevWindowRhs
import LandauDamping.Limit.GlobalData.Integrability
import LandauDamping.Limit.GlobalData.AnalyticLicences
import LandauDamping.Limit.GlobalData.ModulusSolution
import LandauDamping.Limit.GlobalData.QuadSolution
import LandauDamping.Limit.GlobalData.Transcribe
import LandauDamping.Limit.Forcing.QuadMain

/-!
# P23 Layer J item J3 — `LandauDamping.GlobalData` inhabited from the admissible classes alone

Blueprint item J3 of `_formalization/p23_globaldata_assembly.blueprint.md` §3/§4. All **74** leaf
fields of `LandauDamping.GlobalData` — 52 in `GlobalData13`, 3 in `GlobalDataEner`, 19 in
`GlobalData09` — are supplied at one and the same solution of `eq:reg-profile`, built from an
equilibrium class, an initial class and the two data bundles and from nothing else.

## The three halves

* **`data13`** is `Limit.globalData13_of_solution` (P23 item I8) verbatim; its eleven remaining
  binders are this theorem's own — the smallness regime `heps_le`, the two `ass:P00-potential`
  transcriptions (`Limit.latticeNorm_mul_norm_W_le`, already landed, and
  `Limit.norm_W_le_rpow_neg_two`, item J1(b)) and eight conclusions of
  `Limit.exists_regProfileSolution_globalData13_unconditional`.
* **`dataE`** is `Limit.enerModulus_of_solution` (`lem:P14-pointwise-cont`), the solution's own
  fibre measurability, and item J1(c) `Limit.hfin_of_solution`.
* **`data09`** is P09's scalar block at `R := Limit.traceRreg P ε S.a` and
  `G := Limit.forcingGQ P ε W Bg S.a` with `Bg` pinned at the equation's own background row. Its
  six integrability clauses come from `Limit.integrable_of_solution_scalars_of_forcing` (item
  J2(a)), its `energy` from `Limit.energy_inequality_of_solution` fed by item J2(b)
  `Limit.hG_of_solution`, its `forcingPre` from `Limit.forcingPreQ_of_solution`, its `hTr` from
  `Limit.traceRreg_le_enerFun` and its two `eq:P09-Ibounds` clauses from `Limit.hI_of_traceRreg`.

## The six non-degeneracy conclusions, and why they are part of the theorem

`run_acceleration.md` §7 records twice — once at a 134-field bundle — that an inhabitation claim
without a pinning conclusion is satisfied by the all-zero family, and `Limit.scatteringData_zero`
is the live precedent in this very tree. So the bundle's regularization, potential, datum, equation
and density are all pinned:

1. `G.data13.eps = ε` and 2. `G.data13.W = W` — the bundle is at the *given* regularization and
   potential;
3. `G.data13.fin = f_in` — its initial family is the given datum, on the nose;
4. `∀ α, G.data13.A 0 α = f_in α` — the solution takes that datum at `t = 0`, at **every**
   velocity-moment order;
5. the bundle's own coefficient family solves `eq:reg-profile` on the forward half-line;
6. the bundle's density is that same family's regularized density trace, which is what makes
   `GlobalData09.hI1`/`hI2` a statement about one object rather than about two unrelated ones.

Without 4–6 the zero family inhabits the type.

⚠ Conjunct 3 is a **strengthening** of the blueprint's printed §3 conclusion, which lists five
conjuncts and omits it. It costs nothing — `Limit.globalData13_of_solution` already returns it —
and item J4 needs it: `SmallData` is stated at `GlobalData.fincoeff`, which is
`mixedCoeffUncurry ∘ G.data13.fin`, and conjunct 4 pins only `A 0`, not `fin`.

## What the theorem is conditional on

**Three** analytic licences, carried as explicit hypotheses (GATE P23-B branch (B-i),
`DEC-P23-headline-licences`), **none of which any declaration in either repository discharges**:

* `hf0meas` — the fibrewise measurability of *every* equilibrium velocity moment
  (`MATH-P22-equilibrium-fibre-measurability`; `Limit.EquilibriumClass.hf0meas` gives `β = 0` only);
The forcing's forward-time measurability and the forcing pairing's window integrability are now
derived at the constructed solution from its equation, local Gevrey envelopes, and the concrete
background/quadratic pairing splits. Only equilibrium fibre measurability remains explicit.

⚠ **`hcconj` was the fourth and is gone: it is now a theorem at the constructed solution.** The
licence asked for the reflection symmetry of the solution's order-`0` moment and was attributed to
`MATH-P08-conjsym-open`, which prices it as blocked on a missing Mathlib conjugation law for the
Fourier transform. That attribution was too pessimistic and the register's own lead (correction
(4′) of `MATH-R8-epsilonlimitsetup-uniform-regclass`) says why: the open entry is about the
*equivalence* "real a.e. ⟺ conjugate-symmetric transform", whereas what is needed here is bare
conjugate symmetry of **one constructed object**, which propagates from the datum by ODE
uniqueness — `Limit.regProfileRhsZero_conjRefl` makes the order-`0` vector field equivariant, so
the reflected field solves the same Duhamel problem from the same datum, and
`Limit.duhamel_unique_long` identifies the two. It is clause 12 of
`Limit.exists_regProfileSolution_globalData13_unconditional`, and it is free there. **No Fourier
conjugation law appears anywhere beneath it, and `MATH-P08-conjsym-open` is untouched.**

## Interval and regime

The forward half-line `Set.Ici (0 : ℝ)` for every pointwise field and every `0 ≤ T` for the
horizon-indexed ones, which are `GlobalData`'s own; the truncated multi-index range
`MultiIndex.multiIndexLeDeg d ⌊P.m⌋`; `0 < ε ≤ ε₁`, `(d : ℝ) < q₀`, `0 < C_W`, `γ_W ≥ 1`,
`d < 2⌊m⌋`, `P.a < P.s` and `P.a < (3P.s − 1)/2`.

## Source

`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `sec:P14-conv` (`:213`) — the standing
convention block whose data `LandauDamping.GlobalData` transcribes;
`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:reg-profile` (`:112`), for conclusion
4.

## Main theorems

* `globalData_of_solution_of_classes` — J3's assembly at a **supplied** `Limit.RegProfileSolution`
  and its twelve clauses, with the bundle pinned to that solution on the nose
  (`G.data13.A = S.a`). This is the form the `ε → 0` layer needs, where the scale family is
  supplied rather than constructed.
* `exists_globalData_of_classes` — J3 itself: the above composed with
  `Limit.exists_regProfileSolution_globalData13_unconditional`, i.e. a
  `LandauDamping.GlobalData` at the constructed solution, with the six pinning conclusions **and
  the solution itself**. Statement unchanged.

## The seventh conclusion: the bundle's carrier *is* a `RegProfileSolution`

The last conjunct exhibits the `Limit.RegProfileSolution` the bundle was assembled at, together
with `G.fcoeff = fun t α => mixedCoeffUncurry (S.a t α)`, the order-`0` reflection symmetry, and the
Gevrey finiteness of every retained moment at the **running** radius `lam P t` (`GlobalDataEner.hfin`
is at the frozen radius `lam P 0`, which is the wrong one for
`Limit.sobolevNormQ_le_gevreyNormB`).  Without it a caller can read P14's
budget only at the anonymous family `G.data13.A`, which carries no `hvel` and no `hmeas` and is
therefore not a solution term; with it the budget transfers to the solution the epsilon-limit layer
actually holds.  This is the one-clause change
`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass` correction (5″) names
("`hA : GD13.A = S.a` needs exposing from `exists_globalData_of_classes`' proof"); the proof already
bound every component of it.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **P23 item J3, at a supplied solution — the `LandauDamping.GlobalData` term over a given
`Limit.RegProfileSolution`.**

This is the whole of item J3's assembly with the solution taken as a *hypothesis* rather than
constructed: `S` together with the twelve clauses
`Limit.exists_regProfileSolution_globalData13_unconditional` returns.
`Limit.exists_globalData_of_classes` is this theorem composed with that one.

**Why the split exists.** The `ε → 0` layer consumes a scale *family*
`S : ∀ ε, Limit.RegProfileSolution P ε W` supplied from outside (`Limit.EpsilonLimitSetup.S`), and a
theorem that builds its own solution at each scale says nothing about that family. Splitting the
construction here is what lets one and the same family carry both the epsilon-limit machinery and
`thm:P14-main`'s bundle-level estimates — in particular R10 carrier (b)'s ε-uniform field bound
(`Limit/GlobalData/PtwiseUniform.lean`,
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`).

The two solution-dependent analytic facts are derived here at this `S` from its equation and local
Gevrey envelopes.

The conclusion pins the bundle to `S` on the nose: `G.data13.A = S.a`, `G.fcoeff` is `S`'s own
uncurried family, and `G.data13.rho` is `S`'s own regularized density trace, so the all-zero bundle
does not satisfy it (`run_acceleration.md` §7).

Faithfulness: **weaker** — the bundle is over a solution of the *regularized* profile equation and
still carries the equilibrium's fibrewise moment measurability as an explicit hypothesis.
Every departure of the supplied solution travels in through the hypotheses unchanged. -/
theorem globalData_of_solution_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (heps_le : ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (S : RegProfileSolution P ε W) (hSf0 : S.f0 = f0)
    (hinit0 : ∀ β : Fin d → ℕ, S.a 0 β = f_in β)
    (henvS : ∀ (t : ℝ) (β : Fin d → ℕ),
      EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (glueIndex t : ℝ) (∑ i, β i))
        (S.a t β))
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
    (hregS : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * S.a tau 0 k (xToEuclidean ζ)))
    (hL2S : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖S.a tau α k ξ‖) ^ 2) volume)
    (hfinAS : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (S.a tau α)) ≠ ⊤)
    (hvelS : ∀ t : ℝ, IsVelocityMomentFamily (S.a t))
    (hgradS : ∀ lam' : ℝ, 0 ≤ lam' → lam' < P.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s
          (gevFamilyConst d hε P lam' ((glueIndex tau : ℕ) : ℝ) C_W
            (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
            (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
          (S.a tau α))
    (heqnR : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S.a s 0 k η) (regProfileRhs ε W S.f0 t (S.a t) 0 k η) t)
    (heqnAll : ∀ (t : ℝ) (alpha : Fin d → ℕ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S.a s alpha k eta)
        (regProfileRhs ε W S.f0 t (S.a t) alpha k eta) t)
    (hconjS : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      S.a t 0 (-k) (-η) = conj (S.a t 0 k η)) :
    ∃ G : GlobalData P
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
        C_W C_W
        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
        (CsharpQ P C_W gamma) (CflatQ P C_W gamma)
        (CTreg d (Nat.floor P.m) P) (kapOf P) (Cb1Of P) (Cb2Of P),
      G.data13.eps = ε
        ∧ G.data13.W = W
        ∧ G.data13.G0 = EC.G0
        ∧ G.data13.fin = f_in
        ∧ G.data13.A = S.a
        ∧ G.data13.lamin = lam'
        ∧ G.fcoeff = (fun (t : ℝ) (α : Fin d → ℕ) => mixedCoeffUncurry (S.a t α))
        ∧ ∀ (t : ℝ) (k : LatticeVec d),
            G.data13.rho t k = FieldTrace.densityTrace ε (S.a t 0) t k := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  -- the two `ass:P00-potential` transcriptions (item J1(a) is landed, J1(b) is item J1)
  have hWmul : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W :=
    fun l hl => latticeNorm_mul_norm_W_le hCW hgam W hW hl
  have hWrpow : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-2 : ℝ) :=
    norm_W_le_rpow_neg_two hCW.le hgam hW
  -- the order-`0` polynomial envelope, and its window bound (item G2′)
  have henv0 : ∀ t : ℝ,
      EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) 0)
        (S.a t 0) := by
    intro t
    have h := henvS t 0
    rwa [MomentData.sum_zero_multiIndex d] at h
  have hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T →
      barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex s : ℕ) : ℝ) 0 ≤ M :=
    envWindow_of_solution d hε q0 C_W gamma Nin Sf0 Sin
  have hf0envS : EnvBound (q0 + 1) (Sf0 0) (S.f0 0) := by
    rw [hSf0]
    have h := D.hf0env 0
    rwa [MomentData.sum_zero_multiIndex d] at h
  -- the equilibrium's data, read through the solution's own `f⁰`
  have hf0measS : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => S.f0 β 0 ξ := by
    rw [hSf0]
    exact hf0meas
  have hf0gevS : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound P.lam1 P.sstar Gf0 (S.f0 β) := by
    rw [hSf0]
    exact GD.hf0gev
  -- the two window-uniform Gevrey envelopes (items G2 and its vector-field twin)
  have hgevWin := gevWindow_of_solution P hε hd hCW hgam hW D GD S hgradS
  have hgevBoth := gevWindowRhs_of_solution P hε hd hCW hgam hW D GD S hSf0 henvS hgradS
  -- time regularity of the regularized density (item H2) and its window mass (item H4)
  have hrhomeas : ∀ k : LatticeVec d,
      Measurable fun t : ℝ => FieldTrace.densityTrace ε (S.a t 0) t k :=
    measurable_densityTrace_of_solution P hε hd hCW hgam hW S henv0 hSloc hsm hf0envS heqnR
  have hfinRho := hfinRho_of_solution P hq hε hε1 S hvelS hregS hL2S hfinAS hgevWin
  -- item I8: the `GlobalData13` term, all fifty-two fields
  obtain ⟨GD13, hEps, hWeq, hG0eq, hFin, hA, hLam, hRho⟩ :=
    globalData13_of_solution P hq hε hε1 hd hCW hgam hW hWmul hWrpow EC IC heps_le S hSf0
      henv0 hSloc hsm hf0envS heqnR hinit0 hvelS hregS hL2S hfinAS hgevWin
  have hfc : GD13.fcoeff = fun t α => mixedCoeffUncurry (S.a t α) :=
    congrArg (fun A : ℝ → (Fin d → ℕ) → MixedCoeffField d d =>
      fun (t : ℝ) (α : Fin d → ℕ) => mixedCoeffUncurry (A t α)) hA
  have hrhoeq : GD13.rho = fun t k => FieldTrace.densityTrace ε (S.a t 0) t k :=
    funext fun t => funext fun k => hRho t k
  -- `ass:P08-R` at the regularized density — free (item G4)
  have hrho4 : ∀ t ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} =>
        densityWeighted P (Jeps ε (S.a t 0)) t l.1 ^ 2 :=
    fun t _ => summable_densityWeighted_Jeps P hε (S.a t 0) t
  -- the window envelope read at one time, at the single exponent `P.s` and at a radius strictly
  -- above the weight's `lam P τ`: the **radius** gap that replaces the exponent gap everywhere
  -- downstream (`MATH-MAIN-same-exponent`). `lam P τ ≤ lam P 0 < lam'` is the whole derivation.
  have hgevPtS : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ lam' G : ℝ, lam P τ < lam' ∧ GevBound lam' P.s G (S.a τ α) := by
    intro τ hτ α hα
    obtain ⟨lam', G', hpos, hb⟩ := hgevWin τ
    exact ⟨lam', G', lt_of_le_of_lt (lam_le_lam_zero P hτ) hpos, hb τ ⟨hτ, le_rfl⟩ α hα⟩
  -- the two quadratic licence bundles at the solution
  have hLicE : ∀ τ ∈ Set.Ici (0 : ℝ), QuadEstLicence P ε W τ (S.a τ) :=
    quadEstLicence_of_solution P hε hCW hgam hW S hq0 henvS hgevPtS hrho4
  have hRLic : ∀ τ ∈ Set.Ici (0 : ℝ), RegQuadLicence P ε W τ (S.a τ) :=
    regQuadLicence_of_solution_of_conj P hε hCW hgam hW hWconj S hq0 henvS hrho4
      (fun τ _ => hconjS τ)
  have hBgSplit : ∀ t : Set.Ici (0 : ℝ), ∀ alpha,
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1)
          (regBg ε W t (S.a t 0) (gradVCoeff S.f0 alpha))) := by
    intro t alpha ha
    obtain ⟨lam', _G', hgap, hgevA⟩ := hgevPtS t t.property alpha ha
    rw [hSf0]
    exact pairingSplit_gevreyMul_regBg_of_solution P hε hq0 hCW hgam hW GD
      EC.hf0hom hf0meas S henv0 t.property hgap ha hgevA
  have hQSplit : ∀ t : Set.Ici (0 : ℝ), ∀ alpha,
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) →
      PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t alpha))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (S.a t) alpha)) := by
    intro t alpha ha
    exact pairingSplit_gevreyMul_regQuadMoment P W t (S.a t) (hRLic t t.property) ha
  -- P07's background block, at the equation's own background row
  have hbg := hbg_of_solution (ε := ε) P W S.hf0hom hf0measS hf0gevS S.a
    (fun t α => S.hmeas t α) hfinAS
  have hpreS := forcingPreQ_of_solution P hCW hgam (bgThetaZero_nonneg P S.f0) W hW hε
    (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a hrho4 hbg hLicE hRLic
  have hThetaEq : bgThetaZero P S.f0 = bgThetaZero P f0 := by rw [hSf0]
  rw [hThetaEq] at hpreS
  -- P23 item H1: the order-`0` field is jointly continuous in time and velocity frequency.
  have hcont0 : ∀ k : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.a p.1 0 k p.2 :=
    fun k => continuous_solution_in_time P hε hq0 hCW hgam hW S henv0 hSloc hsm hf0envS heqnR k
  have DS : MomentData d q0 Sf0 Sin S.f0 f_in := by
    rw [hSf0]
    exact D
  have hGmeas := measurable_forcingGQ_forward_of_solution P hε hd S henv0 hSloc hsm
    heqnAll DS hcont0 hBgSplit hQSplit
  have hsub : Measurable fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
      ((z.1 : ℝ), z.2) := by fun_prop
  -- `Function.comp` is unfolded at every restriction to the forward horizon: left folded, the
  -- defeq check unfolds `regBg`/`regProfileRhs` and diverges.
  have hAmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d => S.a z.1 alpha z.2.1 z.2.2 := by
    intro alpha ha
    simpa only [Function.comp_def] using
      (regMoment_joint_measurable_global_of_solution S hsm heqnAll alpha ha).comp hsub
  have hBgmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
        regBg ε W z.1 (S.a z.1 0) (gradVCoeff S.f0 alpha) z.2.1 z.2.2 := by
    intro alpha _ha
    simpa only [Function.comp_def] using
      (measurable_regBgMoment_of_envBound hε hd W henv0 hSloc hcont0 DS
        S.hf0hom alpha).comp hsub
  have hRmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
        regProfileRhs ε W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
    intro alpha ha
    simpa only [Function.comp_def] using
      (regRhs_joint_measurable_global_of_solution S hsm heqnAll ha).comp hsub
  have hQmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Measurable
      fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
        regQuadMoment ε W z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
    intro alpha ha
    have hm := (hBgmeas alpha ha).neg.sub (hRmeas alpha ha)
    have hfun : (fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
          regQuadMoment ε W z.1 (S.a z.1) alpha z.2.1 z.2.2)
        = fun z : Set.Ici (0 : ℝ) × CoeffIndex d d =>
          -regBg ε W z.1 (S.a z.1 0) (gradVCoeff S.f0 alpha) z.2.1 z.2.2 -
            regProfileRhs ε W S.f0 z.1 (S.a z.1) alpha z.2.1 z.2.2 := by
      funext z
      simp only [regProfileRhs_apply]
      ring
    rw [hfun]
    exact hm
  have hpairMeas := measurable_energyPairing_comp_of_joint P ε W S.f0 Subtype.val S.a
    continuous_subtype_val.measurable hAmeas hBgmeas hQmeas hBgSplit hQSplit
  -- the six integrability clauses at the pinned forcing (item J2(a))
  have hCstarNN : (0 : ℝ) ≤ Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0) :=
    Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg P f0)
  have hGnn : ∀ t : ℝ,
      0 ≤ forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a t :=
    forcingGQ_nonneg P ε W _ S.a
  have hTr := traceRreg_le_enerFun P hq hε hε1 S.a (fun t _ => hvelS t) hregS hL2S hfinAS
  have hint6 := integrable_of_solution_scalars_of_forcing P S hgevWin hrhomeas hTr
    (forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a)
    hCstarNN (CsharpQ_nonneg P hCW.le) (CflatQ_nonneg P hCW.le) hGnn hGmeas hpreS
  have hintPair := integrable_energyPairing_of_forcingGQ P S hgevWin hrhomeas hTr
    hCstarNN (CsharpQ_nonneg P hCW.le) (CflatQ_nonneg P hCW.le) hGmeas hpreS
    hpairMeas hBgSplit hQSplit
  -- `(E)` at the pinned forcing (item J2(b))
  have hGpair :=
    hG_of_solution P hε hq0 hCW hgam hW GD EC.hf0hom hf0meas S hSf0 henv0 hgevPtS hRLic
  have hEnergy := energy_inequality_of_solution P S hgevBoth
    (forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a)
    hGpair hint6.2.2.1 hintPair hint6.2.2.2.2.2
  have hI := hI_of_traceRreg P S.a hrhomeas hfinRho
  refine ⟨⟨GD13, ?_, ?_⟩, hEps, hWeq, hG0eq, hFin, hA, hLam, hfc, hRho⟩
  · -- `GlobalDataEner`: the modulus, the fibre measurability and item J1(c)
    rw [hfc]
    exact { hmod := enerModulus_of_solution P S hgevWin
            hmeas := fun t _ α _ => S.hmeas t α
            hfin := hfin_of_solution P S hgevWin }
  · -- `GlobalData09`: P09's nineteen scalar fields
    rw [hfc, hrhoeq]
    exact { R := traceRreg P ε S.a
            G := forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a
            hCstar := hCstarNN
            hCsharp := CsharpQ_nonneg P hCW.le
            hCflat := CflatQ_nonneg P hCW.le
            hCT := CTreg_nonneg d (Nat.floor P.m) P hq
            hkap := four_le_kappa P
            Rnn := fun t _ => traceRreg_nonneg P ε S.a t
            intI1 := hint6.1
            intI2 := hint6.2.1
            intD := hint6.2.2.1
            intER := hint6.2.2.2.1
            intQR := hint6.2.2.2.2.1
            intG := hint6.2.2.2.2.2
            energy := hEnergy
            forcingPre := hpreS
            hTr := hTr
            hI1 := hI.1
            hI2 := hI.2 }

/-- **P23 item J3 — `LandauDamping.GlobalData` is inhabited from the admissible classes alone.**

`Limit.globalData_of_solution_of_classes` composed with
`Limit.exists_regProfileSolution_globalData13_unconditional`, which supplies the solution and its
twelve clauses. See the module docstring for the three halves, the six non-degeneracy conclusions
and the three licences.

Faithfulness: **weaker** — the bundle is inhabited at a solution of the *regularized* profile
equation whose construction inherits `Limit.barrier_regProfileHi`'s five disclosed departures (the
pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded constant, the
two-sided window where the source states `[0,T]`, `MATH-P08-Wreal`'s three conjugate symmetries
plus the datum's `L²` size, `(d : ℝ) < q₀`, and the order-`0` `max 1` clamp) together with
`Limit.GevData`'s mode-uniform datum half and `Limit.EquilibriumClass.hstar`'s weak-coupling
threshold (`MATH-P10a-penrose-general`). The equilibrium's fibrewise moment measurability remains
explicit; forcing measurability, signed-pairing integrability, and order-`0` reflection symmetry are
proved at the constructed solution. -/
theorem exists_globalData_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (_has : P.a < P.s) (_hathr : P.a < (3 * P.s - 1) / 2)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (heps_le : ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ G : GlobalData P
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
        C_W C_W
        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
        (CsharpQ P C_W gamma) (CflatQ P C_W gamma)
        (CTreg d (Nat.floor P.m) P) (kapOf P) (Cb1Of P) (Cb2Of P),
      G.data13.eps = ε
        ∧ G.data13.W = W
        ∧ G.data13.G0 = EC.G0
        ∧ G.data13.fin = f_in
        ∧ G.data13.lamin = lam'
        ∧ (∀ α : Fin d → ℕ, G.data13.A 0 α = f_in α)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun s => G.data13.A s α k η)
                (regProfileRhs ε W f0 t (G.data13.A t) α k η) t)
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            G.data13.rho t k = FieldTrace.densityTrace ε (G.data13.A t 0) t k)
        ∧ ∃ S : RegProfileSolution P ε W,
            S.f0 = f0
              ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
              ∧ G.fcoeff = (fun (t : ℝ) (α : Fin d → ℕ) => mixedCoeffUncurry (S.a t α))
              ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                  S.a t 0 (-k) (-η) = conj (S.a t 0 k η))
              ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                  weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                    (mixedCoeffUncurry (S.a t α)) ≠ ⊤)
              ∧ (∀ (t : ℝ) (k : LatticeVec d),
                  ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
              ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
              ∧ (∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
                  ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                    GevBound lwin P.s Gwin (S.a s α) ∧
                      GevBound lwin P.s Gwin
                        (regProfileRhs ε W S.f0 s (S.a s) α)) := by
  classical
  -- P22 item A3: the solution and its twelve clauses
  obtain ⟨S, hSf0, hinit0, henvS, hsm, hregS, hL2S, hfinAS, _hgevPt, hvelS, hgradS, heqnR,
      hconjS, heqnAll⟩ :=
    exists_regProfileSolution_globalData13_unconditional P hε hd hCW hgam W hW hWconj D GD
      EC.hf0hom hf0conj hinconj hNin
  obtain ⟨G, hEps, hWeq, hG0eq, hFin, hA, hLam, hfc, hRho⟩ :=
    globalData_of_solution_of_classes P hq hε hε1 hd hCW hgam W hW hWconj EC IC D GD heps_le
      hf0meas S hSf0 hinit0 henvS hsm hregS hL2S hfinAS hvelS hgradS heqnR heqnAll hconjS
  refine ⟨G, hEps, hWeq, hG0eq, hFin, hLam, ?_, ?_, ?_, S, hSf0, hinit0, hfc, hconjS,
    hfinAS, hsm, hvelS,
    gevWindowRhs_of_solution P hε hd hCW hgam hW D GD S hSf0 henvS hgradS⟩
  · -- non-degeneracy 3: the datum at `t = 0`, at every velocity-moment order
    intro α
    rw [hA]
    exact hinit0 α
  · -- non-degeneracy 4: the bundle's own family solves `eq:reg-profile`
    intro t ht α hα k η
    have h : HasDerivAt (fun s => S.a s α k η) (regProfileRhs ε W S.f0 t (S.a t) α k η) t := by
      simpa only [regProfileRhs_apply] using S.heqn t ht α hα k η
    rw [hSf0] at h
    simpa only [hA] using h
  · -- non-degeneracy 5: the bundle's density is that family's regularized trace
    intro t k
    rw [hA]
    exact hRho t k

end

end Limit

end LandauDamping
