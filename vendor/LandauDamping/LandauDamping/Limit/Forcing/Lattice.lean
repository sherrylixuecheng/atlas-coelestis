import LandauDamping.Limit.Forcing.TraceR
import LandauDamping.Limit.FieldUniform
import LandauDamping.Base.GevreySymbol.Split
import LandauDamping.Gevrey.Nonlinear.Constants

/-!
# P21 Part B, branch (β) — the two lattice sums of the field, and the `⟨t⟩^{-κ}` refund

The commutator majorants of `Limit/Forcing/CommutatorBound.lean` are termwise in the lattice
variable `ℓ`: each carries a **pure lattice factor**

    L_r(ℓ) = ⟨ℓ, t·ℓ⟩^r · e^{λ(t)⟨ℓ, t·ℓ⟩^s} · ∑_j ‖Ê(t,ℓ)_j‖ ,

`Ê = Limit.bareFieldCoeff W ρ̂` being the field coefficient of the density `ρ̂ = bareTrace`. This
module converts those factors into the Gevrey-weighted density norm `Limit.traceRof`, in the two
shapes the assembly needs: the `ℓ¹` mass `∑'_ℓ L_1(ℓ)` and the `ℓ²` mass `(∑'_ℓ L_{σ+1}(ℓ)²)^{1/2}`.

## The density weight is `𝖠`, order `σ` — GATE P22-A

`eq:P09-Rfun` defines the density scalar as `𝖱(t) = ‖𝖠ρ_ε(t)‖_{ℓ²_k}` at the symbol `𝖠`, i.e. at
Sobolev order `σ`, and `LandauDamping.Rho_eps` is built on exactly that weight
(`LandauDamping.streamSymbolA`). P21 landed the order-`σ+1` (`𝖡`-weighted) form here instead,
which made `GlobalData09.hI1`/`hI2` unprovable at any constant. `Limit.densityWeighted` is now at
order `σ`, on the **punctured** lattice `ℤ^d_*` that `Rho_eps` uses
(`DEC-P22-density-order`, `DEC-P21-zero-mode`, `LBL-P07-F4`).

## Where the time decay comes from — `lem:P08-Zlower`, and nothing else

`GlobalData09.forcingPre` asks for the dissipation term at `λ(t)·⟨t⟩^{2−κ}` with `κ ≥ 4`, i.e.
with genuine **decay** in `t`, while every factor in sight grows. The decay is the source's
*refund* (`rem:P08-two-t`): the density norm carries the polynomial weight `⟨ℓ,tℓ⟩^{σ}`, of which
lattice summability needs only `⟨ℓ⟩^{q}` with `q = ⌊d/2⌋+1`, and the **surplus**
`κ = σ − q` of unused weight converts to time decay because the field frequency
`⟨ℓ, t·ℓ⟩` is itself at least `⟨t⟩` off the zero mode
(`CylinderFourier.mixedBracket_onLine_rpow_le_jbr_rpow`, `lem:P08-Zlower`). Concretely, for `ℓ ≠ 0`
and with one power of `⟨ℓ,tℓ⟩` already spent on the Region-II lattice factor's own order `1`,

    ⟨ℓ,tℓ⟩^{-(σ-1)} = ⟨ℓ,tℓ⟩^{-q}·⟨ℓ,tℓ⟩^{-(σ-1-q)} ≤ ⟨ℓ⟩^{-q}·⟨t⟩^{-(σ-1-q)} ,

the first factor paying for the Cauchy–Schwarz constant `S_q` and the second being the refund.
The zero mode contributes nothing at all: `Limit.bareFieldCoeff_zero` says `Ê(t,0) = 0`, which is
what makes the *full*-lattice sum equal to the punctured one (`Limit.tsum_eq_tsum_ne_zero`) and is
the only reason `lem:P08-Zlower` — **false at `ℓ = 0`** — may be used termwise.

⚠ `latticeFactorL1_le`'s exponent `q − σ + 1` is therefore **not** cosmetic: with `r = 1` the
surplus survives and the estimate decays; the same computation at `r = σ + 1`
(`latticeFactorL2_le`) has **no** surplus left and produces the growth `⟨t⟩`. That asymmetry is why
the assembly must keep the two frequency regions apart — a region-free majorant is forced to the
larger `r`, and with it the `⟨t⟩^{-κ}` refund is lost and `forcingPre`'s dissipation term becomes
unprovable at any constant.

## Interval and regime

`0 ≤ t` throughout (`lem:P08-Zlower`'s bracket comparison is a statement about `⟨t⟩` and is used
only there; the density norm itself is `t`-free in its hypotheses). Every `d`, every `P`, every
potential `Ŵ` with `ass:P08-W`'s decay `‖Ŵ(ℓ)‖ ≤ C_W|ℓ|^{-(1+γ_W)}` off the origin, and every
coefficient field. `latticeFactorL2_le` is the **only** statement in the packet that consumes
`γ_W ≥ 1`; `latticeFactorL1_le` holds at `γ_W ≥ 0`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-q` (`q`, `S_q`),
`lem:P08-Zlower` (`eq:P08-Zlower`), `lem:P08-fielddens`, `lem:P08-field`
(`eq:P08-field2`, `eq:P08-field3`).
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The field-to-density constant -/

/-- **The constant of `lem:P08-fielddens`, summed over components.** `d·C_W·2^{γ_W/2}`: one factor
`d` for the component sum `∑_j`, `C_W` from `ass:P08-W`, and `2^{γ_W/2}` for the punctured-lattice
comparison `|ℓ|^{-γ} ≤ 2^{γ/2}⟨ℓ⟩^{-γ}` (`Limit.latticeNorm_rpow_neg_le`).

Depends on `(d, C_W, γ_W)` alone — not on `t`, not on `P`, not on the datum. -/
def latticeFieldConst (d : ℕ) (C_W gamma : ℝ) : ℝ := (d : ℝ) * C_W * 2 ^ (gamma / 2)

theorem latticeFieldConst_nonneg (d : ℕ) {C_W gamma : ℝ} (hCW : 0 ≤ C_W) :
    0 ≤ latticeFieldConst d C_W gamma := by
  have h2 : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [latticeFieldConst]
  positivity

/-! ## The lattice factor, and the density weight it is compared against -/

/-- **The pure lattice factor of a commutator majorant at polynomial order `r`.**

    L_r(ℓ) = W_{r,λ(t),s}(ℓ, t·ℓ) · ∑_j ‖Ê(t,ℓ)_j‖ ,

with `W_{r,λ,s}` the mixed Sobolev–Gevrey weight, so that `L_1` is the Region-II factor
`⟨Z⟩e^{λ⟨Z⟩^s}‖Ê‖` and `L_{σ+1}` the Region-I one `⟨Z⟩^{σ+1}e^{λ⟨Z⟩^s}‖Ê‖ = B(t;Z)·‖Ê‖`, which is
`lem:P08-fielddens`'s own left-hand side.

Regime: every real `t` and `r`; a definition. -/
def latticeFactor (P : LDParameters d) (W : LatticeVec d → ℂ) (b : MixedCoeffField d d)
    (t r : ℝ) (l : LatticeVec d) : ℝ :=
  sobolevGevreyWeight r (lam P t) P.s l (t • latticeToEuclidean l)
    * ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖

theorem latticeFactor_nonneg (P : LDParameters d) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (t r : ℝ) (l : LatticeVec d) :
    0 ≤ latticeFactor P W b t r l :=
  mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- **The summand of `Limit.traceR`**, named so that the two estimates below can quote it.

    D(ℓ) = W_{σ,λ(t),s}(ℓ, t·ℓ)·‖ρ̂(t,ℓ)‖ = 𝖠(t,ℓ)·‖ρ̂(t,ℓ)‖ ,   `Limit.traceR = ‖D‖_{ℓ²}` .

**The Sobolev order is `σ`, the source's own (GATE P22-A branch (A-i)).** `eq:P09-Rfun` defines
`𝖱(t) = ‖𝖠ρ_ε(t)‖_{ℓ²_k}` at the symbol `𝖠`, which is order `σ`, and `LandauDamping.Rho_eps` is
built on `LandauDamping.streamSymbolA = sobolevGevreyWeight P.sigma (lam P t) P.s`, so this weight
is `streamSymbolA` on the nose. P21 landed the order-`σ+1` (`𝖡`-weighted) form instead; that made
`GlobalData09.hI1`/`hI2` — which compare `𝖱` against `Rho_eps` — unprovable at any constant, the
gap being a frequency power. `DEC-P22-density-order` records the decision and its price. -/
def densityWeighted (P : LDParameters d) (b : MixedCoeffField d d) (t : ℝ)
    (l : LatticeVec d) : ℝ :=
  sobolevGevreyWeight P.sigma (lam P t) P.s l (t • latticeToEuclidean l)
    * ‖bareTrace b t l‖

theorem densityWeighted_nonneg (P : LDParameters d) (b : MixedCoeffField d d) (t : ℝ)
    (l : LatticeVec d) : 0 ≤ densityWeighted P b t l :=
  mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)

/-- `Limit.traceRof` **is** the punctured `ℓ²` norm of `densityWeighted`, definitionally. -/
theorem streamNormA_bareTrace_eq (P : LDParameters d) (b : MixedCoeffField d d) (t : ℝ) :
    punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t)
      = Real.sqrt (∑' l : {l : LatticeVec d // l ≠ 0}, densityWeighted P b t l.1 ^ 2) := rfl

/-! ## Passing between the full and the punctured lattice

Every lattice sum in this module has a summand carrying the field factor `∑_j‖Ê(t,ℓ)_j‖`, which
**vanishes identically at `ℓ = 0`** (`Limit.bareFieldCoeff_zero`: the symbol's own `ℓ_j` prefactor).
The full-lattice and punctured sums are therefore *equal*, not merely comparable, which is what
makes the punctured convention of `Rho_eps` free here (`DEC-P21-zero-mode`, `LBL-P07-F4`). -/

/-- **Summability off the zero mode gives summability everywhere**, the complement `{0}` being
finite. -/
theorem summable_of_summable_ne_zero {f : LatticeVec d → ℝ}
    (h : Summable fun l : {l : LatticeVec d // l ≠ 0} => f l.1) : Summable f :=
  (Set.Finite.summable_compl_iff (s := ({0} : Set (LatticeVec d)))
    (Set.finite_singleton _)).mp h

/-- **A lattice sum whose `ℓ = 0` term vanishes is its own punctured sum.** -/
theorem tsum_eq_tsum_ne_zero {f : LatticeVec d → ℝ} (h0 : f 0 = 0) :
    ∑' l : LatticeVec d, f l = ∑' l : {l : LatticeVec d // l ≠ 0}, f l.1 := by
  refine (tsum_subtype_eq_of_support_subset (s := {l : LatticeVec d | l ≠ 0}) ?_).symm
  intro l hl
  exact fun hzero => hl (by rw [hzero, h0])

/-- The `ℓ = 0` term of every lattice factor vanishes: `Ê(t,0) = 0`. -/
theorem latticeFactor_zero (P : LDParameters d) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (t r : ℝ) : latticeFactor P W b t r (0 : LatticeVec d) = 0 := by
  have h0 : ∑ j : Fin d, ‖bareFieldCoeff W b t (0 : LatticeVec d) j‖ = 0 := by simp
  rw [latticeFactor, h0, mul_zero]

/-! ## `lem:P08-fielddens` — the field row against the density -/

/-- **`lem:P08-fielddens`, summed over components.** Off the zero mode,

    ∑_j ‖Ê(t,ℓ)_j‖ ≤ d·C_W·2^{γ/2}·⟨ℓ⟩^{-γ}·‖ρ̂(t,ℓ)‖ .

The symbol's own factor `ℓ_j` is what cancels one power of the potential's decay: `|ℓ_j| ≤ |ℓ|`
and `‖Ŵ(ℓ)‖ ≤ C_W|ℓ|^{-(1+γ)}` multiply to `C_W|ℓ|^{-γ}`, and the punctured-lattice comparison
`Limit.latticeNorm_rpow_neg_le` converts `|ℓ|^{-γ}` into `⟨ℓ⟩^{-γ}`.

**`ℓ ≠ 0` is genuinely needed** — `ass:P08-W` only constrains `Ŵ` off the origin — and it costs
nothing downstream because `Limit.bareFieldCoeff_zero` makes the zero-mode term vanish outright.

Regime: every real `t`, every `d`, every `0 ≤ γ_W`, every datum. Faithfulness: exact. -/
theorem sum_norm_bareFieldCoeff_le {C_W gamma : ℝ} (hgam : 0 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ) {l : LatticeVec d} (hl : l ≠ 0) :
    ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖
      ≤ latticeFieldConst d C_W gamma * latticeBracket l ^ (-gamma) * ‖bareTrace b t l‖ := by
  classical
  have hnorm1 : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
  have hnormpos : (0 : ℝ) < latticeNorm l := lt_of_lt_of_le zero_lt_one hnorm1
  have hCW0 : (0 : ℝ) ≤ C_W := by
    have h := hW l hl
    have h1 : (0 : ℝ) ≤ ‖W l‖ := norm_nonneg _
    have h2 : (0 : ℝ) < latticeNorm l ^ (-(1 + gamma)) := Real.rpow_pos_of_pos hnormpos _
    nlinarith
  -- the coordinate is bounded by the lattice norm
  have hcoord : ∀ j : Fin d, |(l j : ℝ)| ≤ latticeNorm l := by
    intro j
    have hsingle : ((l j : ℝ)) ^ 2 ≤ ∑ i : Fin d, ((l i : ℝ)) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d => ((l i : ℝ)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    rw [latticeNorm_eq_sqrt_sum]
    calc |(l j : ℝ)| = Real.sqrt (((l j : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ i : Fin d, ((l i : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsingle
  -- the exponent arithmetic `|ℓ|·|ℓ|^{-(1+γ)} = |ℓ|^{-γ}`
  have hexp : latticeNorm l * latticeNorm l ^ (-(1 + gamma)) = latticeNorm l ^ (-gamma) := by
    calc latticeNorm l * latticeNorm l ^ (-(1 + gamma))
        = latticeNorm l ^ (1 : ℝ) * latticeNorm l ^ (-(1 + gamma)) := by
          rw [Real.rpow_one]
      _ = latticeNorm l ^ ((1 : ℝ) + -(1 + gamma)) := (Real.rpow_add hnormpos _ _).symm
      _ = latticeNorm l ^ (-gamma) := by norm_num
  -- the punctured-lattice comparison
  have hpunct : latticeNorm l ^ (-gamma) ≤ 2 ^ (gamma / 2) * latticeBracket l ^ (-gamma) :=
    latticeNorm_rpow_neg_le hl hgam
  have hterm : ∀ j : Fin d, ‖bareFieldCoeff W b t l j‖
      ≤ (C_W * 2 ^ (gamma / 2) * latticeBracket l ^ (-gamma)) * ‖bareTrace b t l‖ := by
    intro j
    rw [norm_bareFieldCoeff]
    have h1 : |(l j : ℝ)| * ‖W l‖ ≤ latticeNorm l * (C_W * latticeNorm l ^ (-(1 + gamma))) :=
      mul_le_mul (hcoord j) (hW l hl) (norm_nonneg _) hnormpos.le
    have h2 : latticeNorm l * (C_W * latticeNorm l ^ (-(1 + gamma)))
        = C_W * latticeNorm l ^ (-gamma) := by
      rw [← hexp]; ring
    have h3 : C_W * latticeNorm l ^ (-gamma)
        ≤ C_W * (2 ^ (gamma / 2) * latticeBracket l ^ (-gamma)) :=
      mul_le_mul_of_nonneg_left hpunct hCW0
    have h4 : |(l j : ℝ)| * ‖W l‖ ≤ C_W * 2 ^ (gamma / 2) * latticeBracket l ^ (-gamma) := by
      rw [h2] at h1
      calc |(l j : ℝ)| * ‖W l‖ ≤ C_W * latticeNorm l ^ (-gamma) := h1
        _ ≤ C_W * (2 ^ (gamma / 2) * latticeBracket l ^ (-gamma)) := h3
        _ = C_W * 2 ^ (gamma / 2) * latticeBracket l ^ (-gamma) := by ring
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  calc ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖
      ≤ ∑ _j : Fin d, (C_W * 2 ^ (gamma / 2) * latticeBracket l ^ (-gamma))
          * ‖bareTrace b t l‖ := Finset.sum_le_sum fun j _ => hterm j
    _ = latticeFieldConst d C_W gamma * latticeBracket l ^ (-gamma) * ‖bareTrace b t l‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, latticeFieldConst]
        ring

/-! ## The two bracket comparisons on the frequency line -/

/-- **`⟨ℓ, t·ℓ⟩ ≤ ⟨t⟩·⟨ℓ⟩`** — the upper half of `lem:P08-Zlower`'s pair, and the growth the
Region-I factor pays. Exact algebra: `⟨Z⟩² = 1 + (1+t²)|ℓ|² ≤ (1+t²)(1+|ℓ|²) = ⟨t⟩²⟨ℓ⟩²`.

No sign condition on `t`, no nonvanishing condition on `ℓ`. -/
theorem mixedBracket_onLine_le_jbr_mul_latticeBracket (t : ℝ) (l : LatticeVec d) :
    mixedBracket l (t • latticeToEuclidean l) ≤ jbr t * latticeBracket l := by
  have hZ0 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    (mixedBracket_pos l _).le
  have hR0 : (0 : ℝ) ≤ jbr t * latticeBracket l :=
    mul_nonneg (jbr_pos t).le (latticeBracket_nonneg l)
  have hlbsq : latticeBracket l ^ 2 = 1 + latticeNorm l ^ 2 := by
    rw [latticeBracket_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hsq : mixedBracket l (t • latticeToEuclidean l) ^ 2 ≤ (jbr t * latticeBracket l) ^ 2 := by
    rw [mul_pow, mixedBracket_onLine_sq, jbr_real, Real.sq_sqrt (by positivity), hlbsq]
    nlinarith [sq_nonneg (latticeNorm l), sq_nonneg t]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hZ0, Real.sqrt_sq hR0] at this

/-- **The surplus split of `lem:P08-Zlower`.** For `ℓ ≠ 0`, `0 ≤ q ≤ σ` and `0 ≤ t`,

    ⟨ℓ, t·ℓ⟩^{-σ} ≤ ⟨ℓ⟩^{-q} · ⟨t⟩^{q-σ} .

The two halves are the two comparisons the field frequency satisfies: `⟨ℓ⟩ ≤ ⟨ℓ,tℓ⟩` pays for the
lattice summability constant `S_q`, and `⟨t⟩ ≤ ⟨ℓ,tℓ⟩` (**false at `ℓ = 0`**) converts every unused
power into time decay. This is the entire source of the `⟨t⟩^{−κ}` of `eq:P08-main`. -/
theorem mixedBracket_onLine_rpow_neg_le_split {q σ : ℝ} (hq0 : 0 ≤ q) (hqσ : q ≤ σ) (t : ℝ)
    {l : LatticeVec d} (hl : l ≠ 0) :
    mixedBracket l (t • latticeToEuclidean l) ^ (-σ)
      ≤ latticeBracket l ^ (-q) * jbr t ^ (q - σ) := by
  have hZ1 : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    one_le_mixedBracket_onLine t l
  have hZpos : (0 : ℝ) < mixedBracket l (t • latticeToEuclidean l) :=
    lt_of_lt_of_le zero_lt_one hZ1
  have hlb : latticeBracket l ≤ mixedBracket l (t • latticeToEuclidean l) :=
    latticeBracket_le_mixedBracket_onLine t l
  have hlb1 : (1 : ℝ) ≤ latticeBracket l := one_le_latticeBracket l
  have hlbpos : (0 : ℝ) < latticeBracket l := lt_of_lt_of_le zero_lt_one hlb1
  -- the two nonpositive-power comparisons
  have h1 : mixedBracket l (t • latticeToEuclidean l) ^ (-q) ≤ latticeBracket l ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hlbpos hlb (neg_nonpos.mpr hq0)
  have h2 : mixedBracket l (t • latticeToEuclidean l) ^ (q - σ) ≤ jbr t ^ (q - σ) :=
    mixedBracket_onLine_rpow_le_jbr_rpow t hl (by linarith)
  calc mixedBracket l (t • latticeToEuclidean l) ^ (-σ)
      = mixedBracket l (t • latticeToEuclidean l) ^ (-q)
          * mixedBracket l (t • latticeToEuclidean l) ^ (q - σ) := by
        rw [← Real.rpow_add hZpos]; ring_nf
    _ ≤ latticeBracket l ^ (-q) * jbr t ^ (q - σ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hZpos.le _) (Real.rpow_nonneg hlbpos.le _)

/-! ## The summability order `q` sits far below `σ + 1` -/

/-- **`q ≤ σ`, from the parameter hierarchy alone.** `ass:P08-params` asks only for `σ ≥ q`; here
`σ > b + d + 10` and `b > 6` give `σ > d + 16`, while `q = ⌊d/2⌋ + 1 ≤ d + 1`. So the surplus
`κ = σ + 1 − q` of `rem:P08-two-t` is at least `16` — comfortably above the `κ ≥ 4` that
`GlobalData09.hkap` (`rem:P09-kappa`) demands. -/
theorem qOrder_le_sigma (P : LDParameters d) : ((Nonlinear.qOrder d : ℕ) : ℝ) ≤ P.sigma := by
  have hdiv : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_le_self d 2
  have h := P.hsigma
  have hb := P.hb
  rw [Nonlinear.qOrder]
  push_cast
  linarith

/-- **`q + 1 ≤ σ`, from the parameter hierarchy alone.** One power more than `qOrder_le_sigma`, and
what `latticeFactorL1_le` spends at the order-`σ` density weight: the Region-II lattice factor is at
polynomial order `1`, so the surplus available for the split of `lem:P08-Zlower` is `σ − 1`, of
which `q` goes to the Cauchy–Schwarz constant. `σ > b + d + 10` and `b > 6` give `σ > d + 16`,
while `q + 1 = ⌊d/2⌋ + 2 ≤ d + 2`. -/
theorem qOrder_add_one_le_sigma (P : LDParameters d) :
    ((Nonlinear.qOrder d : ℕ) : ℝ) ≤ P.sigma - 1 := by
  have hdiv : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_le_self d 2
  have h := P.hsigma
  have hb := P.hb
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [Nonlinear.qOrder]
  push_cast
  linarith

/-- **`4 ≤ σ − q`** — the surplus is above `rem:P09-kappa`'s threshold, so the exponent `2 − κ`
produced by `latticeFactorL1_le` is admissible for `GlobalData09`.

**`κ = σ − q`, not `σ + 1 − q` (GATE P22-A branch (A-i)).** This is `rem:P08-two-t`'s own surplus:
the density weight `𝖠` carries `σ` polynomial powers, of which `q = ⌊d/2⌋ + 1` are spent on lattice
summability, and the rest becomes time decay. P21 had `σ + 1 − q` because it measured the density
at the `𝖡` order; the repair to `eq:P09-Rfun`'s own order costs exactly one power of `⟨t⟩` here.
The threshold is met with room to spare: `σ > b + d + 10 > d + 16` and `q ≤ d + 1` give
`κ ≥ 15`. -/
theorem four_le_kappa (P : LDParameters d) :
    (4 : ℝ) ≤ P.sigma - ((Nonlinear.qOrder d : ℕ) : ℝ) := by
  have hdiv : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_le_self d 2
  have h := P.hsigma
  have hb := P.hb
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [Nonlinear.qOrder]
  push_cast
  linarith

/-! ## The weight's own order shift -/

/-- `W_{r,λ,s} = ⟨k,η⟩^{r−r'}·W_{r',λ,s}` — the Gevrey factor is common, only the polynomial
order moves. Every real `r`, `r'`; no side condition (`⟨k,η⟩ > 0`). -/
theorem sobolevGevreyWeight_order_shift (r r' lam s : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r lam s k η
      = mixedBracket k η ^ (r - r') * sobolevGevreyWeight r' lam s k η := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight, ← mul_assoc,
    ← Real.rpow_add (mixedBracket_pos k η)]
  ring_nf

/-! ## The `ℓ¹` lattice sum, with the `⟨t⟩^{-κ}` refund -/

/-- **`eq:P08-field2` on the coefficient carrier — the `ℓ¹` mass of the Region-II lattice factor,
with the time decay the absorption needs.**

    ∑'_ℓ ⟨ℓ,tℓ⟩·e^{λ(t)⟨ℓ,tℓ⟩^s}·∑_j‖Ê(t,ℓ)_j‖
      ≤ d·C_W·2^{γ/2}·S_q·⟨t⟩^{q−σ+1}·‖𝖠ρ̂(t)‖_{ℓ²_{k≠0}} ,   q = ⌊d/2⌋+1 .

**The exponent `q − σ + 1` is negative and is the whole point.** Two comparisons are spent, both
on `⟨ℓ,tℓ⟩^{−(σ−1)}` and both from `lem:P08-Zlower`: `⟨ℓ⟩ ≤ ⟨ℓ,tℓ⟩` releases `⟨ℓ⟩^{−q}`, which is
what the Cauchy–Schwarz constant `S_q = latticeBracketConst d q` consumes, and `⟨t⟩ ≤ ⟨ℓ,tℓ⟩`
turns the remaining `σ − 1 − q` powers into decay. Composed with the streaming symbol's
`1 + |t| ≤ √2⟨t⟩` this is `⟨t⟩^{2+q−σ} = ⟨t⟩^{2−κ}` at `κ = σ − q`, which is `eq:P08-main`'s
dissipation exponent. The side condition is `q ≤ σ − 1` (`Limit.qOrder_add_one_le_sigma`), one
power more than P21 needed because the density weight is now `eq:P09-Rfun`'s own order `σ` rather
than `σ + 1` (GATE P22-A).

The zero mode is excluded on the right and needs no excluding on the left:
`Limit.bareFieldCoeff_zero` makes its summand vanish, which is what licenses the termwise use of
`lem:P08-Zlower` (false at `ℓ = 0`), what `rem:P08-ellnonzero` is about, and what makes the
punctured density norm on the right free (`Limit.tsum_eq_tsum_ne_zero`).

`hρ` is the summability of the density's weighted `ℓ²` family **off the zero mode** — without it
`punctStreamNormA` is Mathlib's junk `0` and the inequality would be false rather than vacuous.

Regime: every real `t` (no sign condition — `lem:P08-Zlower` compares `⟨t⟩`, not `t`), every `d`,
every `0 ≤ γ_W`, every datum. Faithfulness: exact. -/
theorem latticeFactorL1_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 0 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2) :
    Summable (fun l : LatticeVec d => latticeFactor P W b t 1 l) ∧
      ∑' l : LatticeVec d, latticeFactor P W b t 1 l
        ≤ latticeFieldConst d C_W gamma * Nonlinear.Sq d
            * jbr t ^ (((Nonlinear.qOrder d : ℕ) : ℝ) - P.sigma + 1)
            * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) := by
  classical
  set q : ℝ := ((Nonlinear.qOrder d : ℕ) : ℝ) with hqdef
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hqσ : q ≤ P.sigma - 1 := qOrder_add_one_le_sigma P
  have hqcrit : (d : ℝ) / 2 < q := Nonlinear.qOrder_gt_half d
  have hKf : (0 : ℝ) ≤ latticeFieldConst d C_W gamma := latticeFieldConst_nonneg d hCW
  have hjbr0 : (0 : ℝ) ≤ jbr t ^ (q - P.sigma + 1) := Real.rpow_nonneg (jbr_pos t).le _
  -- the Cauchy–Schwarz split `∑_{ℓ≠0} ⟨ℓ⟩^{-q}·D(ℓ) ≤ S_q·‖D‖_{ℓ²_{k≠0}}`
  have hf2full : Summable fun l : LatticeVec d => (latticeBracket l ^ (-q)) ^ 2 := by
    have hEq : ∀ l : LatticeVec d,
        (latticeBracket l ^ (-q)) ^ 2 = latticeBracket l ^ (-(2 * q)) := by
      intro l
      have hb : (0 : ℝ) ≤ latticeBracket l := latticeBracket_nonneg l
      rw [← Real.rpow_natCast (latticeBracket l ^ (-q)) 2, ← Real.rpow_mul hb]
      norm_num
      ring_nf
    simpa only [hEq] using summable_latticeBracket_rpow_neg (d := d) hqcrit
  have hf2 : Summable fun l : {l : LatticeVec d // l ≠ 0} => (latticeBracket l.1 ^ (-q)) ^ 2 :=
    hf2full.subtype _
  obtain ⟨hsum1, hle1⟩ := DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq
    (fun l : {l : LatticeVec d // l ≠ 0} => latticeBracket l.1 ^ (-q))
    (fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1) hf2 hρ
  have habs : ∀ l : {l : LatticeVec d // l ≠ 0},
      |latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1|
        = latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1 := fun l =>
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg l.1) _)
      (densityWeighted_nonneg P b t l.1))
  have hSqfull : Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ (-q)) ^ 2)
      = Nonlinear.Sq d := by
    rw [Nonlinear.Sq, latticeBracketConst]
    refine congrArg Real.sqrt (tsum_congr fun l => ?_)
    have hb : (0 : ℝ) ≤ latticeBracket l := latticeBracket_nonneg l
    rw [← Real.rpow_natCast (latticeBracket l ^ (-q)) 2, ← Real.rpow_mul hb]
    norm_num
    ring_nf
    rw [hqdef]
  -- the punctured lattice constant is at most `S_q`
  have hSq : Real.sqrt (∑' l : {l : LatticeVec d // l ≠ 0}, (latticeBracket l.1 ^ (-q)) ^ 2)
      ≤ Nonlinear.Sq d := by
    rw [← hSqfull]
    exact Real.sqrt_le_sqrt (Summable.tsum_subtype_le _ {l : LatticeVec d | l ≠ 0}
      (fun l => sq_nonneg _) hf2full)
  have hCS : ∑' l : {l : LatticeVec d // l ≠ 0},
        latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1
      ≤ Nonlinear.Sq d * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) := by
    rw [streamNormA_bareTrace_eq]
    calc ∑' l : {l : LatticeVec d // l ≠ 0},
          latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1
        = ∑' l : {l : LatticeVec d // l ≠ 0},
            |latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1| :=
          tsum_congr fun l => (habs l).symm
      _ ≤ Real.sqrt (∑' l : {l : LatticeVec d // l ≠ 0}, (latticeBracket l.1 ^ (-q)) ^ 2)
            * Real.sqrt (∑' l : {l : LatticeVec d // l ≠ 0}, densityWeighted P b t l.1 ^ 2) :=
          hle1
      _ ≤ _ := mul_le_mul_of_nonneg_right hSq (Real.sqrt_nonneg _)
  have hsumMaj : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1 := by
    refine hsum1.congr fun l => ?_
    exact habs l
  -- the termwise bound, off the zero mode
  have hterm : ∀ l : {l : LatticeVec d // l ≠ 0}, latticeFactor P W b t 1 l.1
      ≤ (latticeFieldConst d C_W gamma * jbr t ^ (q - P.sigma + 1))
          * (latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1) := by
    rintro ⟨l, hl⟩
    have hE := sum_norm_bareFieldCoeff_le hgam W hW b t hl
    have hZpos : (0 : ℝ) < mixedBracket l (t • latticeToEuclidean l) := mixedBracket_pos _ _
    have hlb1 : (1 : ℝ) ≤ latticeBracket l := one_le_latticeBracket l
    have hsplit : mixedBracket l (t • latticeToEuclidean l) ^ (-(P.sigma - 1))
        ≤ latticeBracket l ^ (-q) * jbr t ^ (q - P.sigma + 1) := by
      have h := mixedBracket_onLine_rpow_neg_le_split (q := q) (σ := P.sigma - 1) hq0 hqσ t hl
      rwa [show q - (P.sigma - 1) = q - P.sigma + 1 by ring] at h
    have hshift : sobolevGevreyWeight (1 : ℝ) (lam P t) P.s l (t • latticeToEuclidean l)
        = mixedBracket l (t • latticeToEuclidean l) ^ (-(P.sigma - 1))
          * sobolevGevreyWeight P.sigma (lam P t) P.s l (t • latticeToEuclidean l) := by
      have h := sobolevGevreyWeight_order_shift (1 : ℝ) P.sigma (lam P t) P.s l
        (t • latticeToEuclidean l)
      rw [h]
      congr 2
      ring
    have hWnn : (0 : ℝ)
        ≤ sobolevGevreyWeight P.sigma (lam P t) P.s l (t • latticeToEuclidean l) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hgam1 : latticeBracket l ^ (-gamma) ≤ 1 := by
      calc latticeBracket l ^ (-gamma) ≤ latticeBracket l ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlb1 (by linarith)
        _ = 1 := Real.rpow_zero _
    calc latticeFactor P W b t 1 l
        = sobolevGevreyWeight (1 : ℝ) (lam P t) P.s l (t • latticeToEuclidean l)
            * ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖ := rfl
      _ ≤ sobolevGevreyWeight (1 : ℝ) (lam P t) P.s l (t • latticeToEuclidean l)
            * (latticeFieldConst d C_W gamma * latticeBracket l ^ (-gamma)
                * ‖bareTrace b t l‖) :=
          mul_le_mul_of_nonneg_left hE (sobolevGevreyWeight_nonneg _ _ _ _ _)
      _ = (latticeFieldConst d C_W gamma * latticeBracket l ^ (-gamma))
            * (mixedBracket l (t • latticeToEuclidean l) ^ (-(P.sigma - 1))
                * densityWeighted P b t l) := by
          rw [hshift, densityWeighted]; ring
      _ ≤ (latticeFieldConst d C_W gamma * 1)
            * ((latticeBracket l ^ (-q) * jbr t ^ (q - P.sigma + 1))
                * densityWeighted P b t l) := by
          refine mul_le_mul ?_ ?_ ?_ ?_
          · exact mul_le_mul_of_nonneg_left hgam1 hKf
          · exact mul_le_mul_of_nonneg_right hsplit (densityWeighted_nonneg P b t l)
          · exact mul_nonneg (Real.rpow_nonneg hZpos.le _) (densityWeighted_nonneg P b t l)
          · exact mul_nonneg hKf zero_le_one
      _ = (latticeFieldConst d C_W gamma * jbr t ^ (q - P.sigma + 1))
            * (latticeBracket l ^ (-q) * densityWeighted P b t l) := by ring
  have hsumP : Summable fun l : {l : LatticeVec d // l ≠ 0} => latticeFactor P W b t 1 l.1 :=
    Summable.of_nonneg_of_le (fun l => latticeFactor_nonneg P W b t 1 l.1) hterm
      (hsumMaj.mul_left _)
  have hsumL : Summable fun l : LatticeVec d => latticeFactor P W b t 1 l :=
    summable_of_summable_ne_zero hsumP
  refine ⟨hsumL, ?_⟩
  calc ∑' l : LatticeVec d, latticeFactor P W b t 1 l
      = ∑' l : {l : LatticeVec d // l ≠ 0}, latticeFactor P W b t 1 l.1 :=
        tsum_eq_tsum_ne_zero (latticeFactor_zero P W b t 1)
    _ ≤ ∑' l : {l : LatticeVec d // l ≠ 0},
          (latticeFieldConst d C_W gamma * jbr t ^ (q - P.sigma + 1))
            * (latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1) :=
        Summable.tsum_le_tsum hterm hsumP (hsumMaj.mul_left _)
    _ = (latticeFieldConst d C_W gamma * jbr t ^ (q - P.sigma + 1))
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              latticeBracket l.1 ^ (-q) * densityWeighted P b t l.1 :=
        tsum_mul_left
    _ ≤ (latticeFieldConst d C_W gamma * jbr t ^ (q - P.sigma + 1))
          * (Nonlinear.Sq d * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t)) :=
        mul_le_mul_of_nonneg_left hCS (mul_nonneg hKf hjbr0)
    _ = latticeFieldConst d C_W gamma * Nonlinear.Sq d * jbr t ^ (q - P.sigma + 1)
          * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) := by ring

/-! ## The `ℓ²` lattice sum — the Region-I factor, at the cost of one power of `⟨t⟩` -/

/-- **`eq:P08-field3` on the coefficient carrier — the `ℓ²` mass of the Region-I lattice factor.**

    (∑'_ℓ (⟨ℓ,tℓ⟩^{σ+1}·e^{λ(t)⟨ℓ,tℓ⟩^s}·∑_j‖Ê(t,ℓ)_j‖)²)^{1/2}
      ≤ d·C_W·2^{γ/2}·⟨t⟩·‖𝖠ρ̂(t)‖_{ℓ²_{k≠0}} ,

which is `lem:P08-fielddens`'s second display `𝖡(t,Z)|Ê_ε(t,ℓ)| ≤ √2 C_W⟨t⟩|𝖠ρ_ε(t,ℓ)|`, summed
in `ℓ²`. Here the polynomial order `σ + 1` **exceeds** the density weight's `σ` by one, so there is
no surplus left to convert and the estimate grows like `⟨t⟩` instead of decaying: this is the
`⟨t⟩·⟨Z⟩ ≤ ⟨t⟩²⟨ℓ⟩` accounting of `rem:P08-two-t`, with the second `⟨t⟩` supplied downstream by the
streaming symbol. The result is `⟨t⟩²`, which is `eq:P08-main`'s **energy** exponent — and it is
why the Region-I contribution lands in the `C_♯⟨t⟩²𝖱𝖰` term and never in the dissipation one.

**`γ_W ≥ 1` is used here and only here**: the leftover lattice factor is `⟨ℓ⟩^{1−γ_W}`, bounded by
`1` exactly when `γ_W ≥ 1`. `ass:P08-W` assumes precisely that. ⚠ **This is why Region I had to be
re-derived along the source's own route** when the density weight dropped to order `σ`: at the
P21 pairing (lattice order `σ + 2` against density order `σ + 1`) the leftover was the same
`⟨ℓ⟩^{1−γ_W}`, but at density order `σ` a lattice factor of order `σ + 2` would leave
`⟨ℓ⟩^{2−γ_W}`, which is unbounded at `γ_W = 1` and excludes the Coulomb case. `lem:P08-T2` places
the outer streaming symbol on the **datum** instead, which is what
`Limit.norm_commCoeff_symbolB_term_le_three` now does.

Regime: every real `t`, every `d`, every datum. Faithfulness: exact. -/
theorem latticeFactorL2_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2) :
    Summable (fun l : LatticeVec d => latticeFactor P W b t (P.sigma + 1) l ^ 2) ∧
      Real.sqrt (∑' l : LatticeVec d, latticeFactor P W b t (P.sigma + 1) l ^ 2)
        ≤ latticeFieldConst d C_W gamma * jbr t
            * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) := by
  classical
  have hKf : (0 : ℝ) ≤ latticeFieldConst d C_W gamma := latticeFieldConst_nonneg d hCW
  have hKt : (0 : ℝ) ≤ latticeFieldConst d C_W gamma * jbr t :=
    mul_nonneg hKf (jbr_pos t).le
  have hterm : ∀ l : {l : LatticeVec d // l ≠ 0}, latticeFactor P W b t (P.sigma + 1) l.1
      ≤ (latticeFieldConst d C_W gamma * jbr t) * densityWeighted P b t l.1 := by
    rintro ⟨l, hl⟩
    · have hE := sum_norm_bareFieldCoeff_le (by linarith) W hW b t hl
      have hlb1 : (1 : ℝ) ≤ latticeBracket l := one_le_latticeBracket l
      have hshift : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
          = mixedBracket l (t • latticeToEuclidean l)
            * sobolevGevreyWeight P.sigma (lam P t) P.s l (t • latticeToEuclidean l) := by
        have h := sobolevGevreyWeight_order_shift (P.sigma + 1) P.sigma (lam P t) P.s l
          (t • latticeToEuclidean l)
        rw [h, show P.sigma + 1 - P.sigma = (1 : ℝ) by ring, Real.rpow_one]
      have hZle : mixedBracket l (t • latticeToEuclidean l) * latticeBracket l ^ (-gamma)
          ≤ jbr t := by
        have h1 : mixedBracket l (t • latticeToEuclidean l) ≤ jbr t * latticeBracket l :=
          mixedBracket_onLine_le_jbr_mul_latticeBracket t l
        have h2 : latticeBracket l * latticeBracket l ^ (-gamma) ≤ 1 := by
          have hlbpos : (0 : ℝ) < latticeBracket l := lt_of_lt_of_le zero_lt_one hlb1
          calc latticeBracket l * latticeBracket l ^ (-gamma)
              = latticeBracket l ^ ((1 : ℝ) + -gamma) := by
                rw [Real.rpow_add hlbpos, Real.rpow_one]
            _ ≤ latticeBracket l ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlb1 (by linarith)
            _ = 1 := Real.rpow_zero _
        have hgnn : (0 : ℝ) ≤ latticeBracket l ^ (-gamma) :=
          Real.rpow_nonneg (latticeBracket_nonneg l) _
        calc mixedBracket l (t • latticeToEuclidean l) * latticeBracket l ^ (-gamma)
            ≤ (jbr t * latticeBracket l) * latticeBracket l ^ (-gamma) :=
              mul_le_mul_of_nonneg_right h1 hgnn
          _ = jbr t * (latticeBracket l * latticeBracket l ^ (-gamma)) := by ring
          _ ≤ jbr t * 1 := mul_le_mul_of_nonneg_left h2 (jbr_pos t).le
          _ = jbr t := mul_one _
      have hWnn : (0 : ℝ)
          ≤ sobolevGevreyWeight P.sigma (lam P t) P.s l (t • latticeToEuclidean l) :=
        sobolevGevreyWeight_nonneg _ _ _ _ _
      calc latticeFactor P W b t (P.sigma + 1) l
          = sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
              * ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖ := rfl
        _ ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
              * (latticeFieldConst d C_W gamma * latticeBracket l ^ (-gamma)
                  * ‖bareTrace b t l‖) :=
            mul_le_mul_of_nonneg_left hE (sobolevGevreyWeight_nonneg _ _ _ _ _)
        _ = latticeFieldConst d C_W gamma
              * (mixedBracket l (t • latticeToEuclidean l) * latticeBracket l ^ (-gamma))
              * densityWeighted P b t l := by
            rw [hshift, densityWeighted]; ring
        _ ≤ latticeFieldConst d C_W gamma * jbr t * densityWeighted P b t l := by
            refine mul_le_mul_of_nonneg_right ?_ (densityWeighted_nonneg P b t l)
            exact mul_le_mul_of_nonneg_left hZle hKf
  have hsqterm : ∀ l : {l : LatticeVec d // l ≠ 0}, latticeFactor P W b t (P.sigma + 1) l.1 ^ 2
      ≤ (latticeFieldConst d C_W gamma * jbr t) ^ 2 * densityWeighted P b t l.1 ^ 2 := by
    intro l
    have h0 := latticeFactor_nonneg P W b t (P.sigma + 1) l.1
    have h := hterm l
    nlinarith [densityWeighted_nonneg P b t l.1, hKt]
  have hsumMaj : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      (latticeFieldConst d C_W gamma * jbr t) ^ 2 * densityWeighted P b t l.1 ^ 2 :=
    hρ.mul_left _
  have hsumP : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      latticeFactor P W b t (P.sigma + 1) l.1 ^ 2 :=
    Summable.of_nonneg_of_le (fun l => sq_nonneg _) hsqterm hsumMaj
  have hsumL : Summable fun l : LatticeVec d => latticeFactor P W b t (P.sigma + 1) l ^ 2 :=
    summable_of_summable_ne_zero hsumP
  have hzero : latticeFactor P W b t (P.sigma + 1) (0 : LatticeVec d) ^ 2 = 0 := by
    rw [latticeFactor_zero]; ring
  have hle : (∑' l : LatticeVec d, latticeFactor P W b t (P.sigma + 1) l ^ 2)
      ≤ (latticeFieldConst d C_W gamma * jbr t) ^ 2
        * ∑' l : {l : LatticeVec d // l ≠ 0}, densityWeighted P b t l.1 ^ 2 := by
    rw [tsum_eq_tsum_ne_zero hzero, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hsqterm hsumP hsumMaj
  refine ⟨hsumL, ?_⟩
  calc Real.sqrt (∑' l : LatticeVec d, latticeFactor P W b t (P.sigma + 1) l ^ 2)
      ≤ Real.sqrt ((latticeFieldConst d C_W gamma * jbr t) ^ 2
          * ∑' l : {l : LatticeVec d // l ≠ 0}, densityWeighted P b t l.1 ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = latticeFieldConst d C_W gamma * jbr t
          * Real.sqrt (∑' l : {l : LatticeVec d // l ≠ 0}, densityWeighted P b t l.1 ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKt]
    _ = latticeFieldConst d C_W gamma * jbr t
          * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) := by
        rw [streamNormA_bareTrace_eq]

end

end Limit

end LandauDamping
