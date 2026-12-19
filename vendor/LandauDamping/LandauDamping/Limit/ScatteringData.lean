import LandauDamping.Limit.Classes
import LandauDamping.Limit.BareField
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding
import LandauDamping.Base.GevreySymbol.MomentSup
import LandauDamping.Gevrey.Background.Field

/-!
# `ScatteringData` — the hypothesis bundle Layers F and G are stated against

`prop:P15-scattering` and `thm:P15-damping` are written in the source "under the hypotheses of
Theorem `thm:P15-limit`", but their proofs use only two things: the **inherited P14 bounds**
`eq:P15-limit-bounds`, and the flag-F5 **Duhamel identity in time**. Neither uses the
*construction* of the limit `f`.

Gate **G-2, branch (b)** therefore decouples them: everything in Layers F and G is stated for an
arbitrary coefficient family satisfying those hypotheses, bundled here. The result is strictly
more general than the source — the limit `thm:P15-limit` builds is one instance — and it does not
wait on Layer D/E, which is scoped out of this packet (findings **M3** and `MATH-P10-regprofile`).

## What the bundle carries, and why each field is there

* `f`, the coefficient family, and `hvelAll`, the velocity-moment naming equation
  `∂_η^β a_α = i^{|β|} a_{α+β}` for stored signed moments on the **retained two-index range** `|α| + |β| ≤ ⌊m⌋`.
  Its `α = 0` slice is re-exported as `velocityMomentNaming`; the *two-index* form (rather than
  `IsVelocityMomentFamily`, which is the `α = 0` slice only) is needed because
  `lem:P15-current-bound` applies the Sobolev sup-embedding to the *current* `v_j f`, i.e. at a
  nonzero base index, and the embedding reads η-derivatives. See the truncation note below.
* `enerBound`, `rhoBound` — `eq:P15-limit-bounds`, verbatim at the landed `Ener_eps`/`Rho_eps`.
* `hW`, `hCW`, `hgamma` — `ass:P00-potential`, in the shape every landed field estimate wants.
* `hreg`, `hstream`, `hpolysumm`, `hfin`, `hfinB` — the standing regularity, the fixed-time `ℓ²_k`
  finiteness of `Aρ̂(t)`, the polynomial mode summability that termwise differentiation of the
  field series needs, and the two `≠ ⊤` finiteness conditions that the `ℝ≥0∞`-to-`ℝ` passage of
  `sobolevNormQ` and of `gevreyNormB` need. Every one of them is consumed by a named landed
  lemma; none is decorative.
* `enerPointwise` — the energy bound at a fixed time. See the divergence note.
* `dtTrace`, `hdtTrace`, `hcurrent` — the time derivative of the density trace, its defining
  `HasDerivAt`, and **`lem:P15-continuity` (`eq:P15-continuity`) itself**. See the divergence note.
* `duhamelIncrement` — flag **F5**. See the divergence note.

## `hvelAll` was truncated on 2026-09-06

The field used to demand the naming equation at **every** pair `α, β`. A whole-tree census
(`_formalization/r10_carrier_unification_scoping.md` §2, re-run and confirmed complete at the R10
scattering-carrier packet) finds exactly two consumers, and both live inside `|α| + |β| ≤ ⌊m⌋`:

* `Limit.trace_shift_le` (`Limit/Damping.lean`), at `α = e_j` and `β ∈ multiIndexLeDeg d qsup`
  under that lemma's own `hqm : qsup + 1 ≤ ⌊m⌋` — so `|α| + |β| ≤ 1 + qsup ≤ ⌊m⌋`;
* `ScatteringData.velocityMomentNaming` below, at `α = 0`.

Nothing in `Limit/WeightedScattering/` reads the field at all, directly or through a derived
lemma. The untruncated form is *unavailable at the `ε` limit at any budget* — the limiting fibre's
`η`-derivatives are the limiting moments and the retained range is finite by design
(`HkmClass/Fold.lean`'s opening paragraph) — so the field was the one recorded in
`MATH-R6-scatteringdata-unconstructed` as blocking any construction of this bundle at the project's
own solution. The truncated form is exactly what
`Limit.EpsilonLimitSetup.iteratedCoordDerivX_limitMomentRep`
(`Limit/EpsilonLimit/HkmClass/NamingShift.lean`) proves there. This is a **strict generalization**
of the structure: every existing consumer is unaffected and `scatteringData_zero` still inhabits it.

## Divergences, both disclosed

**Flag F5 (`duhamelIncrement`).** The Duhamel identity in time is carried as a hypothesis, not
proved: no instance in this tree discharges it. It is carried here already contracted against
`X_scat` on the left and against the **mode-sum envelope** `streamFieldEnvelope` on the right:

    ‖f(t') − f(t)‖_{X_scat} ≤ C_Duh ∫_t^{t'} (1+τ)·C(d,σ,C_W)·e^{−g⟨τ⟩^s}‖A(τ)ρ̂(τ)‖_{ℓ²_k} dτ ,
    0 ≤ g ≤ λ_∞ ,

which is the identity combined with the bound of its integrand by the field times the fixed
velocity moments of `∇_v f⁰` and of `𝒟ₜ f`. Nothing downstream uses the identity in any other way.

⚠ **Re-priced 2026-09-06, then re-contracted the same day** (register entry
`MATH-P15-duhamel-F5`, trigger (b); `_formalization/r10_duhamel_increment.blueprint.md`'s
"Outcome" section and `_formalization/r10_duhamel_increment_recontract.blueprint.md`). The field
used to read `… ≤ C_Duh ∫ ‖𝓕[f](τ)‖_{W^{1,∞}}`, i.e. the *source's* right-hand side, and the
source's stated obstruction to proving it is continuity of `τ ↦ 𝓕[f](τ)` into `L²_{z,v}`. Neither
was this repository's binding difficulty. The `ε` limit already carries pointwise `HasDerivAt` for
the coefficient family at every retained multi-index and every `(k, η)`
(`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`), strictly stronger than the
continuity the source lacks, so the *temporal* half never stood in the way. The **spatial** half
did: bounding the integrand in `X_scat` by `‖𝓕[f](τ)‖_{W^{1,∞}}` is
`‖Φ·G‖_{L²} ≤ ‖Φ‖_{L^∞}‖G‖_{L²}`, elementary in physical space but a *Plancherel* statement on
this file's `ℓ²_k L²_η` carrier. Every landed `shearDot` estimate measures the field by its `ℓ¹`
and weighted-`ℓ²` mode sums (`Limit.shearDot_sobolevNormQ_le` and siblings), and no mode sum is
dominated by `phaseSupSobolevNorm 1` — nor by any order, the coefficient-from-sup inequality
needing an order above `d` merely to converge and being strictly worse than the landed mode-sum
bound even then.

The re-contraction removes that mismatch rather than building the missing bridge: the right-hand
side is now the quantity the two landed pointwise field bounds already produce,
`Limit.field_le_streamNorm` (`g = 0`) and `Limit.field_le_streamNorm_decay` (`0 ≤ g ≤ λ_∞`), so
the new field is **pointwise dominated by the old one** at every `τ ≥ 0` and every admissible `g`,
and no consumer is weakened: `Limit.scatIncrement_le` and `Limit.scatIncrement_le_decay` keep
their conclusions verbatim, each obtained through the same Cauchy–Schwarz step
(`Limit.envelope_L1_tail_le`) that `Limit.field_L1_tail_le` used to perform on the sup-norm form.
The `g` parameter is not decoration: `Limit.scatIncrement_le_decay` — the second consumer, which
the re-contraction blueprint's census missed — needs the stretched-exponential factor, and at the
mode-sum envelope that factor is bought by the Gevrey radius drop
(`Limit.streamNormA_punctured_radius_drop_le`), not by anything about the sup norm.

**What remains open after the re-contraction**, and why the field is still a hypothesis: of the
six residuals the re-pricing listed, R1 (the Fourier-inversion bridge), R2 (Hölder at the
cylinder) and R5 (the Gevrey memberships at `α ≠ 0`) are gone — they existed only to reach the
sup-norm right-hand side. R3 (interval integrability in time of `Limit.unregProfileRhs`), R4
(Minkowski's integral inequality over a *real* parameter — general-purpose, and an `AnalysisBase`
item) and R6 (`ScatteringData` carries no equilibrium and no equation, so the field is never
derivable *inside* the structure and only ever discharged at an instance, of which this tree has
none but `scatteringData_zero`) all survive unchanged.

**`lem:P15-continuity` (`hcurrent`).** The continuity equation is an *exact identity*, not an
estimate, and the source derives it by integrating the Vlasov equation in `v` and Fourier
transforming in `x`.

**Corrected 2026-09-06.** The stored moments satisfy the +i velocity-frequency naming
identity and represent signed physical moments. Thus the coefficient continuity identity is
`+i sum k_j a_{e_j}`; the physical current coefficient is `-a_{e_j}`. The direct epsilon-limit
trace derivative is already proved in `HkmClass/ContinuityEquation.lean`. The algebraic conversion
is exposed in `ScatteringCurrent.lean`; identifying it with physical synthesis remains separate.
The bundle still carries the identity because it contains an arbitrary coefficient family rather
than the constructed epsilon-limit equation object.

**The two junk-free forms (`enerPointwise`, `hfinB`).** `eq:P15-limit-bounds` is stated in the
source at the *suprema* `Ener_ε(T)`, `Rho_ε(T)`; the landed `Ener_eps` and `Rho_eps` realize
those as `sSup` and as `√(∫⁻ …).toReal`, both of which return the junk value `0` when the set is
unbounded or the integral is `⊤`. A real-valued bound on either therefore carries **no**
information at a fixed time and no finiteness. Three fields repair that, at the three places a
fixed-time estimate needs it: `rhoTail` (the density, in `ℝ≥0∞`, on a tail), `enerPointwise` (the
energy, at a fixed `t`), and `hfinB` (the Gevrey functional's finiteness, which neither `hfin` —
stated at `sobolevWeight 0` — nor `hreg`'s unweighted `MemLp` gives, since `B(t,k,·)` is unbounded
in `η`). All three are consequences of `eq:P15-limit-bounds` at any instance whose family is
bounded and whose fibres lie in the Gevrey class, which is exactly what P14's closure delivers;
they are separate fields because the *landed* statements do not imply them.

## Interval and regime

Every bound is on the forward half-line: `enerBound`/`rhoBound` for all horizons `T ≥ 0`, the
regularity and summability at all `t ≥ 0`, the Duhamel increment for `0 ≤ t ≤ t'` and every decay
rate `0 ≤ g ≤ λ_∞`. Nothing constrains `f` at negative times.

## Inhabitation

`scatteringData_zero` instantiates the bundle at the all-zero family, in every dimension and at
every parameter set — checked immediately rather than deferred to the first consumer that needs a
real instance (`run_acceleration.md` §8.4). It is of course degenerate; its role is to certify
that the field list is not contradictory.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis
open scoped ENNReal

variable {d : ℕ}

/-! ## Two scalar quantities on the density side -/

/-- **`‖Aρ(t)‖_{ℓ²_k}` at the bare trace** — `Background.streamNormA` at `σ = P.sigma`,
`λ = λ(t)`, `s = P.s`, which is exactly `∑'_k (A(t;k,kt)‖ρ̂(t,k)‖)²` under the square root. -/
noncomputable def streamDensityNorm (P : LDParameters d) (b : MixedCoeffField d d) (t : ℝ) : ℝ :=
  Background.streamNormA P.sigma (lam P t) P.s t (bareTrace b t)

theorem streamDensityNorm_nonneg (P : LDParameters d) (b : MixedCoeffField d d) (t : ℝ) :
    0 ≤ streamDensityNorm P b t :=
  Background.streamNormA_nonneg _ _ _ _ _

/-- **`‖ρ(t)‖_{H^q_x}`, at the bare trace and on the punctured lattice.**

    ‖ρ(t)‖_{H^q}² = ∑_{k ≠ 0} ⟨k⟩^{2q}‖ρ̂(t,k)‖² .

The punctured index set is the one `Rho_eps` uses since the 2026-08-15 repair R2; the zero mode
carries the total mass, which the damping statement is not about. Real order `q`, so that
`qAdmissible`'s threshold `q ≤ σ − d/2 − 1` can be imposed without a floor. -/
noncomputable def bareDensityHNorm (q : ℝ) (b : MixedCoeffField d d) (t : ℝ) : ℝ :=
  Real.sqrt (∑' k : {k : LatticeVec d // k ≠ 0},
    (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2)

theorem bareDensityHNorm_nonneg (q : ℝ) (b : MixedCoeffField d d) (t : ℝ) :
    0 ≤ bareDensityHNorm q b t :=
  Real.sqrt_nonneg _

/-- **`‖E(t)‖_{H^{q+1}_x}`, at the bare field coefficient and on the punctured lattice.** -/
noncomputable def bareFieldHNorm (q : ℝ) (W : LatticeVec d → ℂ) (b : MixedCoeffField d d)
    (t : ℝ) : ℝ :=
  Real.sqrt (∑' k : {k : LatticeVec d // k ≠ 0},
    (latticeBracket k.1 ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k.1‖) ^ 2)

theorem bareFieldHNorm_nonneg (q : ℝ) (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ) :
    0 ≤ bareFieldHNorm q W b t :=
  Real.sqrt_nonneg _

/-! ## The mode-sum field envelope the Duhamel increment contracts against

Moved here from `Limit/Scattering.lean` on 2026-09-06, unchanged, because
`ScatteringData.duhamelIncrement` now states its bound against this constant; see the module
docstring's flag-F5 note. Every consumer in `Limit/Scattering.lean` and
`Limit/WeightedScattering/` reads it through the same name and is unaffected. -/

/-- `d/2 < σ − 1`, from `hsigma : b + d + 10 < σ` and `hb : 6 < b`. -/
theorem half_dim_lt_sigma_sub_one (P : LDParameters d) : (d : ℝ) / 2 < P.sigma - 1 := by
  have hb := P.hb
  have hs := P.hsigma
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

/-- The constant of `Limit.field_le_streamNorm`: the `(2π)^{-d/2}` of the Fourier synthesis times
the `C_W·(∑_k⟨k⟩^{2−2σ})^{1/2}` of `lem:P08-fieldsum`. Depends on `(d, σ, C_W)` and on nothing
else — in particular not on `t`, on `ε`, or on the datum. -/
noncomputable def scatFieldConst (d : ℕ) (P : LDParameters d) (C_W : ℝ) : ℝ :=
  fourierModeNormalization d * (C_W * latticeBracketConst d (P.sigma - 1))

theorem scatFieldConst_pos (P : LDParameters d) {C_W : ℝ} (hCW : 0 < C_W) :
    0 < scatFieldConst d P C_W := by
  have h1 : 0 < fourierModeNormalization d := by
    rw [fourierModeNormalization]
    have : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := by
      refine Real.sqrt_pos.mpr (by positivity)
    positivity
  have h2 : 0 < latticeBracketConst d (P.sigma - 1) :=
    latticeBracketConst_pos (half_dim_lt_sigma_sub_one P)
  rw [scatFieldConst]
  positivity

theorem scatFieldConst_nonneg (P : LDParameters d) {C_W : ℝ} (hCW : 0 < C_W) :
    0 ≤ scatFieldConst d P C_W :=
  (scatFieldConst_pos P hCW).le

/-- **The mode-sum field envelope at decay rate `g`**, on the forward half-line:

    Θ_g(τ) = (1+τ)·C(d,σ,C_W)·e^{−g⟨τ⟩^s}·‖A(τ)ρ̂(τ)‖_{ℓ²_k} .

Every factor is a **mode sum** or a fixed constant — `streamDensityNorm` is the `ℓ²_k` sum
`(∑'_k (A(τ;k,kτ)‖ρ̂(τ,k)‖)²)^{1/2}` — so no physical-space sup norm appears. It is exactly the
right-hand side of the landed pointwise field bounds `Limit.field_le_streamNorm` (at `g = 0`) and
`Limit.field_le_streamNorm_decay` (at `0 ≤ g ≤ λ_∞`), which is why contracting
`ScatteringData.duhamelIncrement` against it costs no consumer anything. -/
noncomputable def streamFieldEnvelope (P : LDParameters d) (C_W : ℝ) (b : MixedCoeffField d d)
    (g τ : ℝ) : ℝ :=
  (1 + τ) * (scatFieldConst d P C_W * (Real.exp (-(g * jbr τ ^ P.s)) * streamDensityNorm P b τ))

theorem streamFieldEnvelope_nonneg (P : LDParameters d) {C_W : ℝ} (hCW : 0 < C_W)
    (b : MixedCoeffField d d) (g : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ streamFieldEnvelope P C_W b g τ := by
  have h1 : (0 : ℝ) ≤ 1 + τ := by linarith
  have h2 : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P hCW
  have h3 : (0 : ℝ) < Real.exp (-(g * jbr τ ^ P.s)) := Real.exp_pos _
  have h4 : (0 : ℝ) ≤ streamDensityNorm P b τ := streamDensityNorm_nonneg P b τ
  rw [streamFieldEnvelope]
  positivity

/-! ## The bundle -/

/-- **The Layer F/G hypothesis bundle** (gate G-2, branch (b)).

A coefficient family together with exactly the hypotheses `prop:P15-scattering` and
`thm:P15-damping` consume: the inherited P14 bounds, the standing regularity, the potential
assumption, the continuity equation, and the flag-F5 Duhamel increment. See the module docstring
for what each field is for and for the two disclosed divergences. -/
structure ScatteringData (P : LDParameters d) (W : LatticeVec d → ℂ)
    (C_W gamma : ℝ) (Nscat mrange qtr : ℕ) (KRho KEner eps0 CDuh : ℝ) where
  /-- The signed coefficient family: `f t α` represents `(-v)^α f(t)`.
  Physical synthesis is a separate obligation. -/
  f : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- `ass:P00-potential`: the kernel symbol decays like `|k|^{-(1+γ_W)}` off the origin. -/
  hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma))
  hCW : 0 < C_W
  hgamma : 1 ≤ gamma
  /-- The scattering index cutoff leaves one moment of room, `def:P15-Xscat`. -/
  hNscat : Nscat + 1 ≤ Nat.floor P.m
  /-- The **pointwise** trace budget: the Sobolev sup embedding that produces a value at one
  point of the kinetic line costs `q_tr > d/2` velocity moments.

  ⚠ **Added 2026-09-11** (R11 GATE S-i; register `DEC-R11-scatteringdata-scope`). It is what
  makes `hvelAll`, `hreg` and `hdtTrace` below satisfiable at an `eps` limit: those three are
  *pointwise* statements, and the limiting fibre's `eta`-derivatives **are** the limiting
  moments, so a pointwise claim at velocity-moment order `|alpha|` spends `|alpha| + q_tr`
  moments of the retained range. See the module docstring. -/
  hqdim : d < 2 * qtr
  /-- The retained pointwise range, budgeted against the parameter set's own moment order.  The
  `+ 2` is `FieldTrace.S3RegX`'s Clairaut budget. -/
  hmrange : mrange + 2 + qtr ≤ Nat.floor P.m
  heps0 : 0 ≤ eps0
  hKRho : 0 ≤ KRho
  hKEner : 0 ≤ KEner
  hCDuh : 0 ≤ CDuh
  /-- The velocity-moment naming equation `∂_η^β a_α = i^{|β|} a_{α+β}`, on the
  **retained** two-index range `|α| + |β| ≤ ⌊m⌋`.

  ⚠ **Truncated 2026-09-06** (register entry `MATH-R6-scatteringdata-unconstructed`). This field
  used to be asserted at *every* pair `α, β`; the whole tree contains exactly two consumers, and
  both sit inside this range — `Limit.trace_shift_le` at `α = e_j`, `|β| ≤ qsup` with
  `qsup + 1 ≤ ⌊m⌋`, and `velocityMomentNaming` below at `α = 0`. The untruncated form is not
  available at the `ε` limit at any budget (the limiting fibre's `η`-derivatives *are* the limiting
  moments, and the retained range is finite by design), so asking for it made the bundle
  uninhabitable there for a reason no consumer needed. See the module docstring. -/
  hvelAll : ∀ t : ℝ, 0 ≤ t → ∀ α β : Fin d → ℕ, (∑ i, α i) + (∑ i, β i) ≤ mrange →
    ∀ k : LatticeVec d,
      iteratedCoordDerivX β (fun ζ : X d => f t α k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, β i) * f t (α + β) k (xToEuclidean ζ)
  /-- Standing regularity of every retained moment fibre, on the pointwise range.

  ⚠ **Truncated 2026-09-11** (R11 GATE S-i). Both the differentiation order and the
  velocity-moment range are `mrange`, and the field is asked at nonnegative times only. The
  untruncated form is unavailable at the `eps` limit for the reason `hqdim` records; see the
  module docstring. Both consumers -- `Limit.trace_shift_le` and `Limit.current_bound_aux` --
  read it at `|alpha| <= 1 + qsup` and descend to `FieldTrace.S3RegX qsup`, so they are
  unaffected once their own budget hypothesis is stated against `mrange`. -/
  hreg : ∀ t : ℝ, 0 ≤ t → ∀ α : Fin d → ℕ, (∑ i, α i) ≤ mrange → ∀ k : LatticeVec d,
    S3RegX mrange (fun ζ : X d => f t α k (xToEuclidean ζ))
  /-- `eq:P15-limit-bounds`, energy half. -/
  enerBound : ∀ T : ℝ, 0 ≤ T →
    Ener_eps P (fun t α => mixedCoeffUncurry (f t α)) T ≤ 2 * KEner * eps0
  /-- **`eq:P15-limit-bounds`, energy half, pointwise in `t`.**

  `Ener_eps` is an `sSup`, which takes the junk value `0` on an unbounded set, so `enerBound`
  carries **no** pointwise information without a `BddAbove` hypothesis — the same trap `rhoTail`
  fixes for the density half. Every fixed-time estimate consumes this form. -/
  enerPointwise : ∀ t : ℝ, 0 ≤ t →
    EnergyBootstrap.enerFun P (fun s α => mixedCoeffUncurry (f s α)) t ≤ 2 * KEner * eps0
  /-- `eq:P15-limit-bounds`, density half. -/
  rhoBound : ∀ T : ℝ, 0 ≤ T →
    Rho_eps P (fun t k => bareTrace (f t 0) t k) T ≤ 2 * KRho * eps0
  /-- `‖Aρ̂(t)‖_{ℓ²_k} < ∞` at every time — load-bearing, since `streamNormA` is a `tsum`. -/
  hstream : ∀ t : ℝ, Summable fun k : LatticeVec d =>
    (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
      * ‖bareTrace (f t 0) t k‖) ^ 2
  /-- Measurability in time of the fixed-time density norm, needed by every tail integral. -/
  hstreamMeas : Measurable fun τ : ℝ => streamDensityNorm P (f τ 0) τ
  /-- **`eq:P15-limit-bounds`, density half, at the infinite horizon and in `ℝ≥0∞`.**

  `rhoBound` is stated at the landed `Rho_eps`, whose `toReal` returns the junk value `0` when the
  underlying `lintegral` is `⊤`; a real-valued bound on it therefore carries no finiteness. Every
  tail estimate of `prop:P15-scattering` needs the finiteness, so it is carried here in the
  junk-free `ℝ≥0∞` form, on the tail `(t,∞)` rather than the horizon `(0,T]`. It is *slightly*
  stronger than `rhoBound` in one further respect: `streamDensityNorm` sums over the full lattice
  where `Rho_eps` sums over the punctured one, so it also controls the zero mode. -/
  rhoTail : ∀ t : ℝ, 0 ≤ t →
    (∫⁻ τ in Set.Ioi t,
        ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (f τ 0) τ ^ 2))
      ≤ ENNReal.ofReal ((2 * KRho * eps0) ^ 2)
  /-- Polynomial mode summability, at every order: what termwise differentiation of the field
  Fourier series needs (`contDiff_inverseFourierSeries`). Automatic for a regularized datum,
  whose mode cutoff `Π_ε` has finite support. -/
  hpolysumm : ∀ (t : ℝ) (j : Fin d) (m : ℕ),
    Summable fun k : LatticeVec d => ‖bareFieldCoeff W (f t 0) t k j‖ * latticeNorm k ^ m
  /-- The `≠ ⊤` finiteness the real-valued `X_scat` norm needs. -/
  hfin : ∀ (t : ℝ) (α : Fin d → ℕ),
    weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry (f t α)) ≠ ⊤
  /-- The `≠ ⊤` finiteness the real-valued **Gevrey** norm `gevreyNormB` needs.

  Strictly more than `hfin`, and not derivable from it or from `hreg`: `hfin` is at
  `sobolevWeight 0`, `hreg`'s `MemLp` gives the *unweighted* fibre `L²`, and `B(t,k,·)` is
  unbounded in `η`. Without it `gevreyNormB` takes the junk value `0` and the `ℝ≥0∞`-to-`ℝ`
  passage of the `k`-sum in `lem:P15-current-bound` is false. -/
  hfinB : ∀ (t : ℝ) (α : Fin d → ℕ),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (f t α)) ≠ ⊤
  hmeas : ∀ (t : ℝ) (α : Fin d → ℕ),
    AEStronglyMeasurable (mixedCoeffUncurry (f t α)) (coeffMeasure d d)
  /-- `∂_t ρ̂(t,k)`, named. -/
  dtTrace : ℝ → LatticeVec d → ℂ
  /-- ⚠ **Restricted to positive time 2026-09-11** (R11 GATE S-i; register
  `MATH-R11-dttrace-endpoint`). At an `eps`-limit carrier the coefficient family vanishes at
  negative times by construction, so the left derivative at `t = 0` is `0` while the right one is
  the trace derivative -- the two-sided statement at the endpoint is FALSE for a nonzero datum,
  not merely unproved. Both consumers (`continuity_equation`,
  `Limit.lipschitz_partialDensityHNorm`) either carry `0 < t` or integrate over an interval. -/
  hdtTrace : ∀ t : ℝ, 0 < t → ∀ k : LatticeVec d,
    HasDerivAt (fun s => bareTrace (f s 0) s k) (dtTrace t k) t
  /-- **`lem:P15-continuity`, `eq:P15-continuity`** — carried, not derived; see the module
  docstring's second divergence note. -/
  hcurrent : ∀ t : ℝ, 0 ≤ t → ∀ k : LatticeVec d,
    dtTrace t k = Complex.I * ∑ j : Fin d, (k j : ℂ) * bareTrace (f t (Pi.single j 1)) t k
  /-- **Flag F5** — the Duhamel identity in time, contracted against `X_scat` on the left and
  against the **mode-sum field envelope** `streamFieldEnvelope` on the right, at every decay rate
  `0 ≤ g ≤ λ_∞`.

  ⚠ **Re-contracted 2026-09-06** (register entry `MATH-P15-duhamel-F5`, trigger (b)). The field
  used to read `… ≤ C_Duh ∫ ‖𝓕[f](τ)‖_{W^{1,∞}}`, a **physical-space sup** norm on the right
  against a coefficient-space `ℓ²_k L²_η` norm on the left; see the module docstring for why that
  pairing is a Plancherel statement on this carrier and not the elementary Hölder bound the source
  writes. The right-hand side is now the quantity the landed pointwise field bounds actually
  produce, `Limit.field_le_streamNorm` at `g = 0` and `Limit.field_le_streamNorm_decay` at
  `0 ≤ g ≤ λ_∞`, so the new form is **pointwise dominated by the old one** at every `τ ≥ 0` and
  every admissible `g`. Both consumers keep their conclusions verbatim:
  `Limit.scatIncrement_le` reads it at `g = 0` and `Limit.scatIncrement_le_decay` at general `g`,
  each through the same Cauchy–Schwarz step (`Limit.envelope_L1_tail_le`) that
  `Limit.field_L1_tail_le` used to perform on the sup-norm form. -/
  duhamelIncrement : ∀ g : ℝ, 0 ≤ g → g ≤ P.lamInf → ∀ t t' : ℝ, 0 ≤ t → t ≤ t' →
    xscatNorm Nscat (fun α => mixedCoeffUncurry (f t' α) - mixedCoeffUncurry (f t α))
      ≤ CDuh * ∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (f τ 0) g τ

namespace ScatteringData

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W gamma : ℝ} {Nscat mrange qtr : ℕ}
variable {KRho KEner eps0 CDuh : ℝ}

/-- **The `α = 0` slice of `hvelAll`**, on the retained range `|β| ≤ ⌊m⌋`.

This is `Limit.IsVelocityMomentFamilyOn (multiIndexLeDeg d ⌊P.m⌋) (SD.f t)` unfolded: that
predicate is defined downstream of this file (`Limit/Profile/Solution.lean` imports
`Limit/Profile/QuadMoment.lean`, which imports this module), so the identity is stated here in its
unfolded form rather than through the predicate.

⚠ **Renamed and truncated 2026-09-06** from `isVelocityMomentFamily`, whose conclusion was the
untruncated `Limit.IsVelocityMomentFamily`; see `hvelAll`'s own note. It has no consumer in this
tree — its role is to point the correspondence record at a real declaration. -/
theorem velocityMomentNaming
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 ≤ t) {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ mrange) (k : LatticeVec d) :
    iteratedCoordDerivX β (fun ζ : X d => SD.f t 0 k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, β i) * SD.f t β k (xToEuclidean ζ) := by
  have h := SD.hvelAll t ht 0 β (by simpa using hβ) k
  simpa using h

/-- **Item 28 — `rem:P15-duhamel-standing`, flag F5.**

The Duhamel identity in time, re-exported from the bundle field. **Not proved here**: it is the
one hypothesis of the bundle that no instance in this tree yet discharges. It is carried already
contracted against `X_scat` on the left and against the mode-sum envelope
`streamFieldEnvelope` on the right (module docstring), which is the only form any consumer uses.
Regime: `0 ≤ t ≤ t'`, `0 ≤ g ≤ λ_∞`. -/
theorem duhamel_identity (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf) (ht : 0 ≤ t) (htt : t ≤ t') :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ CDuh * ∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) g τ :=
  SD.duhamelIncrement g hg0 hg t t' ht htt

/-- **Flag F5 at zero decay rate** — the form `Limit.scatIncrement_le` consumes. -/
theorem duhamel_identity_zero (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ CDuh * ∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) 0 τ :=
  SD.duhamel_identity le_rfl (lt_trans P.hlam2 P.hlam2inf).le ht htt

/-- **Item 34 — `lem:P15-continuity`, `eq:P15-continuity`.**

    ∂_t ρ̂(t,k) = +i ∑_j k_j f_{e_j}(t, kt) (stored signed moments) .

An exact signed-coefficient identity, carried as a bundle field. The equation-solving limit
already has this trace derivative on positive time; this arbitrary-family bundle does not
construct that limit. Physical-current synthesis and the forward endpoint remain separate. -/
theorem continuity_equation
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 < t) (k : LatticeVec d) :
    deriv (fun s => bareTrace (SD.f s 0) s k) t
      = Complex.I * ∑ j : Fin d, (k j : ℂ) * bareTrace (SD.f t (Pi.single j 1)) t k := by
  rw [(SD.hdtTrace t ht k).deriv]
  exact SD.hcurrent t ht.le k

end ScatteringData

/-! ## Inhabitation

`run_acceleration.md` §8.4: an abstract bundle is only as good as its inhabitants, and the check
belongs here rather than in whichever future packet first needs a real instance. -/

/-- Every coordinate derivative of the zero function vanishes. -/
theorem iteratedCoordDerivX_zero_fun (β : Fin d → ℕ) :
    iteratedCoordDerivX β (fun _ : X d => (0 : ℂ)) = fun _ : X d => (0 : ℂ) := by
  classical
  have hstep : ∀ (j : Fin d) (n : ℕ) (g : X d → ℂ), g = (fun _ => (0 : ℂ)) →
      (coordDerivX j)^[n] g = fun _ => (0 : ℂ) := by
    intro j n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih =>
        intro g hg
        rw [Function.iterate_succ_apply]
        refine ih _ ?_
        subst hg
        funext x
        simp [coordDerivX]
  rw [iteratedCoordDerivX_def]
  induction (List.finRange d) with
  | nil => rfl
  | cons j L ih => rw [List.foldr_cons, ih]; exact hstep j (β j) _ rfl

/-- **The bundle is inhabited**, by the all-zero family, in every dimension and at every
parameter set with the obvious sign conditions. Degenerate by design: its role is to certify that
the field list is not contradictory, not to say anything about damping. -/
theorem scatteringData_zero (P : LDParameters d) (W : LatticeVec d → ℂ)
    {C_W gamma : ℝ} (Nscat mrange qtr : ℕ) {KRho KEner eps0 CDuh : ℝ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hCW : 0 < C_W) (hgamma : 1 ≤ gamma) (hNscat : Nscat + 1 ≤ Nat.floor P.m)
    (hqdim : d < 2 * qtr) (hmrange : mrange + 2 + qtr ≤ Nat.floor P.m)
    (heps0 : 0 ≤ eps0) (hKRho : 0 ≤ KRho) (hKEner : 0 ≤ KEner) (hCDuh : 0 ≤ CDuh) :
    Nonempty (ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) := by
  classical
  refine ⟨{
    f := fun _ _ _ _ => 0
    hW := hW, hCW := hCW, hgamma := hgamma, hNscat := hNscat
    hqdim := hqdim, hmrange := hmrange
    heps0 := heps0, hKRho := hKRho, hKEner := hKEner, hCDuh := hCDuh
    hvelAll := ?_, hreg := ?_, enerBound := ?_, enerPointwise := ?_, rhoBound := ?_
    hstream := ?_, hstreamMeas := ?_, rhoTail := ?_, hpolysumm := ?_, hfin := ?_
    hfinB := ?_, hmeas := ?_
    dtTrace := fun _ _ => 0, hdtTrace := ?_, hcurrent := ?_, duhamelIncrement := ?_ }⟩
  · intro t _ α β _ k
    rw [iteratedCoordDerivX_zero_fun]
    funext ζ; simp
  · intro t _ α _ k
    refine ⟨contDiff_const, ?_, ?_⟩
    · intro β _; rw [iteratedCoordDerivX_zero_fun]; simp
    · intro β _; rw [iteratedCoordDerivX_zero_fun]; simp
  · intro T hT
    have h0 : Ener_eps P (fun _ _ => mixedCoeffUncurry (fun _ _ => (0 : ℂ))) T = 0 := by
      have : (fun (_ : ℝ) (_ : Fin d → ℕ) =>
          mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)))
          = fun _ _ => (0 : CoeffIndex d d → ℂ) := rfl
      rw [this, Ener_eps]
      have himg : ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t ((0 : CoeffIndex d d → ℂ))) '' Set.Icc 0 T)
          ⊆ {(0 : ℝ)} := by
        rintro x ⟨t, -, rfl⟩
        simp [gevreyNormB]
      rcases Set.eq_empty_or_nonempty
        ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t ((0 : CoeffIndex d d → ℂ))) '' Set.Icc 0 T) with he | hne
      · rw [he]; simp
      · have : ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            gevreyNormB P t ((0 : CoeffIndex d d → ℂ))) '' Set.Icc 0 T) = {(0 : ℝ)} :=
          Set.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨hne, fun x hx => Set.mem_singleton_iff.mp (himg hx)⟩
        rw [this]; simp
    rw [h0]
    positivity
  · intro t _
    have h0 : EnergyBootstrap.enerFun P
        (fun _ (_ : Fin d → ℕ) =>
          mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)))
        t = 0 := by
      have hz : mixedCoeffUncurry
          (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
          = (0 : CoeffIndex d d → ℂ) := rfl
      simp only [EnergyBootstrap.enerFun, gevreyNormB, hz, weightedCoeffSq_zero]
      simp
    rw [h0]
    positivity
  · intro T hT
    have h0 : Rho_eps P (fun t k => bareTrace (fun _ _ => (0 : ℂ)) t k) T = 0 := by
      simp [Rho_eps, bareTrace]
    rw [h0]
    positivity
  · intro t
    simp [bareTrace]
  · have hz : (fun τ : ℝ =>
        streamDensityNorm P (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) τ)
        = fun _ : ℝ => (0 : ℝ) := by
      funext τ
      simp [streamDensityNorm, Background.streamNormA, bareTrace]
    rw [hz]
    exact measurable_const
  · intro t _
    have hz : ∀ τ : ℝ,
        streamDensityNorm P (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) τ
          = 0 := by
      intro τ
      simp [streamDensityNorm, Background.streamNormA, bareTrace]
    simp only [hz]
    simp
  · intro t j m
    simp [bareFieldCoeff, bareTrace]
  · intro t α
    have : mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
        = (0 : CoeffIndex d d → ℂ) := rfl
    rw [this, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top
  · intro t α
    have : mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
        = (0 : CoeffIndex d d → ℂ) := rfl
    rw [this, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top
  · intro t α
    exact aestronglyMeasurable_const
  · intro t _ k
    simpa [bareTrace] using (hasDerivAt_const t (0 : ℂ))
  · intro t _ k
    simp [bareTrace]
  · intro g _ _ t t' _ _
    have hz : (fun α : Fin d → ℕ =>
        mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
          - mixedCoeffUncurry (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)))
        = fun _ => (0 : CoeffIndex d d → ℂ) := by
      funext α; simp
    rw [hz, xscatNorm]
    have hzero : (∑ _α ∈ multiIndexLeDeg d Nscat,
        sobolevNormQ (0 : ℝ) ((0 : CoeffIndex d d → ℂ))) = 0 := by
      simp
    rw [hzero]
    have henv : ∀ τ : ℝ,
        streamFieldEnvelope P C_W
          (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) g τ = 0 := by
      intro τ
      rw [streamFieldEnvelope]
      simp [streamDensityNorm, Background.streamNormA, bareTrace]
    simp only [henv]
    simp

end Limit

end LandauDamping
