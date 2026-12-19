import LandauDamping.Limit.EpsilonLimit.PointwiseQuad
import LandauDamping.Limit.EpsilonLimit.Equation

/-!
# P15 Layer E — `eq:unreg-profile` at the canonical representative, at `α = 0`

This is Stage D′ of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`: the packet's
deliverable.  It combines the linear passage of `PointwiseLinear.lean` with the quadratic passage
of `PointwiseQuad.lean` into the convergence of the **whole** right-hand side of `eq:reg-profile`,
uniformly on the horizon, and then differentiates the limit.

## The route, and why it is not the plan's

The plan's Stage D′ (items 11–13) passes `EpsilonLimitEquationSetup.regDuhamel` to the limit by
scalar dominated convergence and then applies FTC-1.  FTC-1 needs the **limiting integrand to be
continuous in time**, and that continuity is not available: the limiting right-hand side evaluates
the representative at points that move with the time (`â₀(s, ℓ, s·ℓ)` in the field trace,
`â₀(s, k−ℓ, η−s·ℓ)` in the shear), so it needs joint continuity of `(s, η) ↦ â₀^ε(s, k, η)`,
whereas `RegClass` supplies smoothness in `η` at frozen `s` (`hareg`) and differentiability in `s`
at frozen `η` (`heqn`) — separate continuity, which is not joint continuity, and no equicontinuity
in `η` is available because the moment hierarchy stops at `⌊m⌋` (`RegClass.hq : d < 2⌊m⌋` is tight
at `α = 0`).

The route taken instead is `hasDerivAt_of_tendstoUniformlyOn`: **a uniform limit of derivatives
differentiates the limit**, with no continuity hypothesis at all.  It needs the convergence of the
right-hand side to be uniform in the time, which is exactly what `PointwiseQuad.lean` and
`tendstoUniformlyOn_regBg` below establish, and it makes items 11–13 of the plan unnecessary rather
than weaker: the conclusion is the same `HasDerivAt`, obtained without ever integrating.

## The equilibrium sup bound, and where it comes from

`hf0sup` — a sup bound on the equilibrium's zeroth moment at the zero mode, `‖f̂⁰_0(0, ξ)‖ ≤ K` —
is carried as a hypothesis by the `EpsilonLimitSetup`-level theorems below, because it is genuinely
*not* a consequence of `RegClass`: that licence bundle controls the equilibrium only in `L²`
(`hf0`, `hf0bound`, `hf0boundOne`) and carries an `S3RegX` regularity bundle for the *solution*
fibre (`hS3`) but none for the equilibrium fibre, which is exactly what
`FieldTrace.fiber_sup_le_moment_sum_on` would need to convert `hf0boundOne` into a sup bound.

It is, however, a consequence of the project's **equilibrium admissibility class**,
`Limit.EquilibriumClass` (`ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star`), which the headline
theorem already quantifies over: `EquilibriumClass.hf0dec` is the analytic decay
`‖f̂⁰(η)‖ ≤ C_{f⁰}e^{−λ₀‖η‖}` on the velocity fibre, `EquilibriumClass.hf0hat` identifies that fibre
with `f0 0 0`, and `EquilibriumClass.norm_f0_zeroMode_le` composes the two.  Since
`EpsilonLimitEquationSetup` carries that class (field `equil`), the
`EpsilonLimitEquationSetup`-level statements at the end of this module — the ones the assembled
record consumes — carry **no** sup-bound hypothesis at all.  The bound is not new mathematics; it
is `ass:P10a-analytic` read at the zero mode.

The `hf0sup` hypothesis is retained on the `EpsilonLimitSetup`-level theorems deliberately: they are
statements about the compactness data alone, which does not mention an equilibrium class.

## The interval, disclosed

`hasDerivAt_limitCoeffRep` is stated on the **open** interval `(0, T)`.  `limitCoeffRep` is the
canonical representative on `[0,T]` and is totalized by zero outside; a two-sided `HasDerivAt` at
`t = 0` or at `t = T` is therefore false for the totalization and is not a statement about the
limit at all.  `UnregProfileSolution.heqn` quantifies over `0 ≤ t` because its `a` is a genuine
solution on all of `ℝ`; the `ε`-limit is constructed on a compact horizon only.

The endpoint `t = T` is *not* a real restriction — the global assembly of `Main.lean` puts every
positive time strictly inside a later horizon, so the equation holds at every `t > 0` — but `t = 0`
is.  The comparison is exact: `RegProfileSolution.heqn` reaches `t = 0` because the P20 Picard
construction (`Limit/Existence/MomentEqn.lean`,
`momentOf_picardLimitZero_hasDerivAt`) solves on a **two-sided** window `(t₀ − r, t₀ + r)`
containing `0` in its interior, so `0` is not a boundary point of its domain at all.  The `ε`-limit
has no such window: `RegClass.hbound`, `reg_cauchy_uniform` and hence the whole sup-norm Cauchy
estimate are stated on `Icc 0 T`, so nothing controls the regularized moments at negative times and
no two-sided derivative at `0` can be proved without widening that landed class.

**Scope: `α = 0` only**, the locked scope of the replan.

Interval and regime: the horizon `[0, T]` for the convergences, its interior for the equation;
every mode `k`, every velocity frequency `η`, along the full positive-scale filter `𝓝[Ioi 0] 0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The background term, uniformly on the horizon -/

/-- The background multiplier is bounded by the equilibrium fibre's sup bound times the norm of the
(shifted) velocity frequency.

The landed `norm_gradVCoeff_zero_le` (`Limit/Profile/VolterraIntegrability/Bounds.lean`) is the
same estimate from an `EnvBound` envelope; this is its plain-sup-bound form, which is what the
horizon-uniform background estimate below consumes. -/
theorem norm_gradVCoeff_zero_le_of_fibre_sup {f0 : (Fin d → ℕ) → MixedCoeffField d d} {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖f0 0 0 xi‖ ≤ Kf0) (j : Fin d)
    (zeta : EuclideanSpace ℝ (Fin d)) :
    ‖gradVCoeff f0 0 j 0 zeta‖ ≤ ‖zeta‖ * Kf0 := by
  rw [gradVCoeff_zero_apply, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_coord_le_norm zeta j) (hf0sup zeta) (norm_nonneg _) (norm_nonneg _)

/-- **The background (linear) term of `eq:reg-profile` passes to the limit uniformly on the
horizon.**

This is `PointwiseLinear.lean`'s `regBg_zero_tendsto` upgraded from a frozen time to the whole
horizon.  The homogeneous collapse `shearDot_gradVCoeff_of_homogeneous` makes the shear sum a
`Fin d`-sum with no summability input, so the only convergence needed is the field's
(`tendstoUniformlyOn_fieldCoeff`), against the scale-independent multiplier `(∇_v f̂⁰)₀`.

The multiplier is evaluated at the moving point `η − s·k`, which is why the equilibrium sup bound
`hf0sup` is needed here and only here. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regBg {P : LDParameters d} (D : EpsilonLimitSetup P)
    {Kf0 : ℝ} (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => regBg eps D.W s ((D.S eps).a s 0) (gradVCoeff D.f0 0) k eta)
      (fun s => shearDot s (bareFieldCoeff D.W (D.limitCoeffRep s) s) (gradVCoeff D.f0 0) k eta)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
  classical
  have hC := D.C 1 one_pos
  have hhom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta',
      D.f0 alpha m eta' = 0 := fun alpha m hm eta' => D.f0_eq_zero_of_ne alpha hm eta'
  have hK0 : (0 : ℝ) ≤ Kf0 := le_trans (norm_nonneg _) (hf0sup 0)
  have hbfd0 : (0 : ℝ) ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M :=
    bareFieldDecayConst_nonneg d P hC.hq hC.hCW D.M_nonneg
  have hshift0 : (0 : ℝ) ≤ ‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
    have h1 : (0 : ℝ) ≤ ‖eta‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ :=
      mul_nonneg D.hT0 (norm_nonneg _)
    linarith
  set Bd : ℝ := ‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ with hBd
  set B : ℝ := bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M + Bd * Kf0 with hBdef
  have hBdK0 : (0 : ℝ) ≤ Bd * Kf0 := mul_nonneg hshift0 hK0
  have hB0 : (0 : ℝ) ≤ B := by rw [hBdef]; linarith
  have hbfield : ∀ (j : Fin d), ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖bareFieldCoeff D.W (D.limitCoeffRep s) s k j‖ ≤ B := by
    intro j s hs
    have h := D.norm_bareFieldCoeff_limit_le hs k j
    have hrp : latticeBracket k ^ (-D.q0) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_latticeBracket k)
        (by simpa using hC.hq0.pos.le)
    have hstep : bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0)
        ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M := by
      have := mul_le_mul_of_nonneg_left hrp hbfd0
      simpa using this
    rw [hBdef]
    linarith
  have hbgrad : ∀ (j : Fin d), ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖gradVCoeff D.f0 0 j 0 (eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))‖
        ≤ B := by
    intro j s hs
    have h1 := norm_gradVCoeff_zero_le_of_fibre_sup hf0sup j
      (eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))
    have h2 := norm_shift_le_of_mem_Icc hs k eta
    have h3 : ‖eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ * Kf0 ≤ Bd * Kf0 := by
      rw [hBd]
      exact mul_le_mul_of_nonneg_right h2 hK0
    rw [hBdef]
    linarith
  have hterm : ∀ j : Fin d, TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => fieldCoeff eps D.W ((D.S eps).a s 0) s k j *
        gradVCoeff D.f0 0 j 0 (eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))))
      (fun s => bareFieldCoeff D.W (D.limitCoeffRep s) s k j *
        gradVCoeff D.f0 0 j 0 (eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))))
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    fun j => tendstoUniformlyOn_mul_of_bounded hB0 (D.tendstoUniformlyOn_fieldCoeff k j)
      tendstoUniformlyOn_of_const (hbfield j) (hbgrad j)
  have hsum := tendstoUniformlyOn_finset_sum (Finset.univ : Finset (Fin d))
    (fun j _ => hterm j)
  have hleft : ∀ (eps : ℝ) (s : ℝ),
      regBg eps D.W s ((D.S eps).a s 0) (gradVCoeff D.f0 0) k eta
        = ∑ j ∈ Finset.univ, fieldCoeff eps D.W ((D.S eps).a s 0) s k j *
            gradVCoeff D.f0 0 j 0
              (eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
    intro eps s
    rw [regBg]
    exact shearDot_gradVCoeff_of_homogeneous hhom s _ 0 k eta
  have hright : ∀ s : ℝ,
      shearDot s (bareFieldCoeff D.W (D.limitCoeffRep s) s) (gradVCoeff D.f0 0) k eta
        = ∑ j ∈ Finset.univ, bareFieldCoeff D.W (D.limitCoeffRep s) s k j *
            gradVCoeff D.f0 0 j 0
              (eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) :=
    fun s => shearDot_gradVCoeff_of_homogeneous hhom s _ 0 k eta
  simpa only [← hleft, ← hright] using hsum

/-! ## Item 10 — the full right-hand side -/

/-- **Stage D′, item 10.**  The whole right-hand side of `eq:reg-profile` at the zeroth velocity
moment converges, uniformly on the horizon and at every fixed frequency, to the right-hand side of
`eq:unreg-profile` evaluated at the canonical continuous representative.

The two summands are `tendstoUniformlyOn_regBg` (background) and
`EpsilonLimitSetup.tendstoUniformlyOn_regQuad` (shear); `regQuadMoment_zero` is the unconditional
identification of the `α = 0` moment binder with `regQuad`, so no naming licence enters. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regProfileRhs {P : LDParameters d}
    (D : EpsilonLimitSetup P) {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => regProfileRhs eps D.W D.f0 s ((D.S eps).a s) 0 k eta)
      (fun s => unregProfileRhs D.W D.f0 s (fun _ => D.limitCoeffRep s) 0 k eta)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
  have hbg := (D.tendstoUniformlyOn_regBg hf0sup k eta).neg
  have hquad := D.tendstoUniformlyOn_regQuad k eta
  have hsub : TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => -(regBg eps D.W s ((D.S eps).a s 0) (gradVCoeff D.f0 0) k eta)
        - regQuad eps D.W s ((D.S eps).a s 0) k eta)
      (fun s => -(shearDot s (bareFieldCoeff D.W (D.limitCoeffRep s) s) (gradVCoeff D.f0 0) k eta)
        - unregQuad D.W s (fun _ => D.limitCoeffRep s) 0 k eta)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := hbg.sub hquad
  have hleft : ∀ (eps : ℝ) (s : ℝ),
      regProfileRhs eps D.W D.f0 s ((D.S eps).a s) 0 k eta
        = -(regBg eps D.W s ((D.S eps).a s 0) (gradVCoeff D.f0 0) k eta)
            - regQuad eps D.W s ((D.S eps).a s 0) k eta := by
    intro eps s
    rw [regProfileRhs_apply, regQuadMoment_zero]
  have hright : ∀ s : ℝ,
      unregProfileRhs D.W D.f0 s (fun _ => D.limitCoeffRep s) 0 k eta
        = -(shearDot s (bareFieldCoeff D.W (D.limitCoeffRep s) s) (gradVCoeff D.f0 0) k eta)
            - unregQuad D.W s (fun _ => D.limitCoeffRep s) 0 k eta :=
    fun s => rfl
  simpa only [← hleft, ← hright] using hsub

/-- **Stage D′, item 10, at a frozen time.**  The pointwise-in-time form of the previous theorem —
the statement the plan's dominated-convergence step would have consumed. -/
theorem EpsilonLimitSetup.regProfileRhs_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => regProfileRhs eps D.W D.f0 s ((D.S eps).a s) 0 k eta)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (unregProfileRhs D.W D.f0 s (fun _ => D.limitCoeffRep s) 0 k eta)) :=
  (D.tendstoUniformlyOn_regProfileRhs hf0sup k eta).tendsto_at hs

/-! ## Item 14 — `eq:unreg-profile` at the canonical representative -/

/-- **Stage D′, item 14 — the packet's deliverable.**

    ∂_t â₀^∞(t, k, η) = −(𝓕[â₀^∞(t)]·(∇_v f̂⁰)₀)(k, η) − unregQuad W t â^∞ 0 (k, η) ,

pointwise in `(k, η)`, at every interior horizon time.  The right-hand side is literally
`unregProfileRhs`, so this is `UnregProfileSolution.heqn` specialized to `α = 0` with the solution
`a` read as `fun s => fun _ => limitCoeffRep s`.

The proof is `hasDerivAt_of_tendstoUniformlyOn` applied on the open interval `(0,T)`: each
regularized moment differentiates to `regProfileRhs` by `RegProfileSolution.heqn`, those right-hand
sides converge uniformly by item 10, and the moments themselves converge pointwise by Stage A′.
No continuity of the limiting right-hand side is used — see the module docstring.

faithfulness: **weaker** — the equation is obtained on the open horizon interval `t ∈ (0,T)` rather
than at every `0 ≤ t`, because `limitCoeffRep` is constructed on the compact horizon only and is
totalized by zero outside it; and it carries the equilibrium sup bound `hf0sup` as a hypothesis,
which the landed `RegClass` bundle does not supply.  Otherwise exact, at the retained index
`α = 0`. -/
theorem EpsilonLimitSetup.hasDerivAt_limitCoeffRep {P : LDParameters d} (D : EpsilonLimitSetup P)
    {Kf0 : ℝ} (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => D.limitCoeffRep s k eta)
      (unregProfileRhs D.W D.f0 t (fun _ => D.limitCoeffRep t) 0 k eta) t := by
  have hsub : Set.Ioo (0 : ℝ) D.T ⊆ Set.Icc (0 : ℝ) D.T := Set.Ioo_subset_Icc_self
  have hunif := (D.tendstoUniformlyOn_regProfileRhs hf0sup k eta).mono hsub
  have hderiv : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) D.T →
      HasDerivAt (fun s' => (D.S eps).a s' 0 k eta)
        (regProfileRhs eps D.W D.f0 s ((D.S eps).a s) 0 k eta) s := by
    filter_upwards with eps s hs
    have heqn := (D.S eps).heqn s hs.1.le 0 (zero_mem_multiIndexLeDeg d (Nat.floor P.m)) k eta
    rw [D.S_f0_eq eps] at heqn
    exact heqn
  have hpt : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) D.T →
      Tendsto (fun eps => (D.S eps).a s 0 k eta) (𝓝[Set.Ioi 0] 0)
        (𝓝 (D.limitCoeffRep s k eta)) :=
    fun s hs => D.regZeroMoment_tendsto_limitCoeffRep (hsub hs) k eta
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif hderiv hpt ht

/-- **Checkpoint D′ — the shape match against `UnregProfileSolution.heqn`, mechanically checked.**

`UnregProfileSolution.heqn`'s body, transcribed verbatim at `α = 0`, at the kernel `D.W`, the
equilibrium `D.f0` and *any* velocity-moment family `a` equal to `fun s _ => limitCoeffRep s`, is
discharged by a direct application of `hasDerivAt_limitCoeffRep` — no rewriting, no `convert`, no
sign adjustment.  That is the whole content of this declaration: it exists so that a later
assembly stage cannot mistake a near-miss for a match.

The two disclosed differences from `heqn` are in the *binders*, not in the equation: `t` ranges
over the open horizon interval rather than over `0 ≤ t`, and `α` is fixed at `0` rather than
ranging over the retained hierarchy. -/
theorem EpsilonLimitSetup.hasDerivAt_limitCoeffRep_heqn_shape {P : LDParameters d}
    (D : EpsilonLimitSetup P) {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (ha : a = fun s _ => D.limitCoeffRep s)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => a s 0 k eta)
      (-(shearDot t (bareFieldCoeff D.W (a t 0) t) (gradVCoeff D.f0 0)) k eta
        - unregQuad D.W t (a t) 0 k eta) t := by
  subst ha
  exact D.hasDerivAt_limitCoeffRep hf0sup ht k eta

/-! ## The sup bound discharged, and the equation with no analytic hypothesis -/

/-- **The equilibrium sup bound, discharged from the setup's own equilibrium admissibility.**

`EpsilonLimitEquationSetup.equil` is `Limit.EquilibriumClass`, the class the headline theorem
already quantifies over; `EquilibriumClass.norm_f0_zeroMode_le` is `ass:P10a-analytic` read at the
zero mode.  This is the whole content of the discharge: no new estimate, and no new hypothesis. -/
theorem EpsilonLimitEquationSetup.norm_f0_zeroMode_le {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖D.toEpsilonLimitSetup.f0 0 0 xi‖ ≤ D.equil.C_f0 :=
  D.equil.norm_f0_zeroMode_le xi

/-- **The packet's deliverable, with the equilibrium hypothesis discharged.**

`EpsilonLimitSetup.hasDerivAt_limitCoeffRep`'s `hf0sup` slot filled by
`EpsilonLimitEquationSetup.norm_f0_zeroMode_le`.  The only remaining restriction is the interval:
the equation is asserted at the interior times of the horizon.

faithfulness: **weaker** — `eq:unreg-profile` at the retained index `α = 0` only (the locked scope
of the replan; `IsClosedFiniteMomentEquationOn` remains the equation notion at every other retained
index), and on the open horizon interval `t ∈ (0, T)` rather than at every `0 ≤ t`.  No hypothesis
beyond the already-accepted `EquilibriumClass` is added. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => D.toEpsilonLimitSetup.limitCoeffRep s k eta)
      (-(shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
            (D.toEpsilonLimitSetup.limitCoeffRep t) t)
          (gradVCoeff D.toEpsilonLimitSetup.f0 0)) k eta
        - unregQuad D.toEpsilonLimitSetup.W t
            (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) 0 k eta) t :=
  D.toEpsilonLimitSetup.hasDerivAt_limitCoeffRep D.norm_f0_zeroMode_le ht k eta

end

end Limit

end LandauDamping
