import LandauDamping.Volterra.Resolvent.Bound
import LandauDamping.Volterra.Resolvent.Solve

/-!
# The density reduction `cor:P10-reduction` (P10 Layer C.2)

`prop:P10-volterra`, `cor:P10-reduction`, and the Tonelli bridge `rem:P10-tonelli` /
`eq:P10-Nb-P01` to the repository's landed bootstrap quantity `LandauDamping.Rho_eps`.

* `Nb_eq_Rho_eps` — `Rho_ε(T) = N_b[ρ̂_ε](T)`, Tonelli and nothing else;
* `ResIdent` — `ass:P10-resolvent`(ii), the resolvent identity `R = K + R∗K`, per nonzero mode;
* `volterra_solve` — `prop:P10-volterra`: the Volterra equation is solved by the resolvent;
* `reduction` — `cor:P10-reduction` at the punctured functional `N_b`;
* `reduction_Rho_eps` — the same bound at `Rho_eps` itself, with no added hypothesis;
* `LandauDamping.zeroModeRho` and its two estimates — the accounting for the mode `Rho_ε` drops.

## The index-set seam, closed on the Lean side 2026-08-15 (`LBL-P07-F4`)

**What this section used to say.** "The source's functional `N_b` sums over `kstar = ℤ^d \ {0}`;
the landed `LandauDamping.Rho_eps` sums over **all** of `ℤ^d`. For P07/P08 that divergence was
*a fortiori* in the repository's favour. **Here it is not**: `cor:P10-reduction` bounds its
functional from above, and enlarging the index set enlarges the left-hand side, so
`N_b ≤ N_b^{all}` is the wrong inequality and no `partial` fidelity row can repair it. …
Consequently `reduction` is stated at `Nb`, and `reduction_Rho_eps` reaches `Rho_eps` only under
the **added hypothesis** `ρ̂_ε(·,0) = 0`. That hypothesis is **not the source's and is not
discharged anywhere in this repository**."

**That diagnosis was right, and P14 acted on it.** `LandauDamping.Rho_eps` is now indexed by
`{k : LatticeVec d // k ≠ 0}`, the source's own `kstar`, so `Rho_eps` and `Nb` are the same
object: `Nb_eq_Rho_eps` is stated at `Nb`, `reduction_Rho_eps` carries no `hzero`, and the two
recorded divergences this module used to publish are deleted rather than reworded. The change is
a correction toward the source — `def:P01-quantities`' `ℓ²_k` is the packet's `kstar`, and the
all-modes reading was this repository's own choice, contradicted here by `def:P10-Nb`,
`ass:P10-resolvent`, `ResDecay`, `Kern(t,0) = 0` and `FieldTrace.fieldCoeff`'s vanishing at the
zero mode. Register entry `_formalization/deferrals.yaml#LBL-P07-F4` is **narrowed, not closed**:
P01's tex still writes `ℓ²_k` without naming a lattice, so the convention has not yet been read
off the source, and if P01 turns out to mean the full lattice it is the Lean that must change.

**Nothing is silently lost.** `NbAll` and `Nb_le_NbAll` stay, and the bottom of this file records
what the old all-modes quantity was: `LandauDamping.zeroModeRho` is the zero mode's own
contribution, `Rho_epsAll_le_Rho_eps_add_zeroMode` splits the all-modes functional into
`Rho_ε + zeroModeRho`, and `zeroModeRho_le` bounds that remainder by `e^{λ(0)}` times the
plain `⟨t⟩^b`-weighted `L²((0,T])` norm of `ρ̂_ε(·,0)`.

`Nb_eq_Rho_eps` also **partially resolves** `MATH-P09-carrier-seam`, which defers exactly the
`ℝ≥0∞ ↔ ℝ` bridge for `Rho_eps`; its `gevreyNormB`-vs-`mixedL2` half is untouched.

## What `prop:P10-volterra` does *not* use (`rem:P10-notused`, `rem:P10-circularity`)

No uniqueness theorem, no Grönwall, no Laplace transform, no smallness. It does use the named
hypothesis `hrho : ρ̂(·,k) ∈ L¹(0,T)`, and that hypothesis **must not be dropped**: it is the
*input* that runs the convolution algebra, `reduction` *concludes* a bound on it, and it does not
follow from `N_b[H] < ∞`. In the intended instantiation it comes from P00's local theory, with a
constant that is terrible in `ε` and adequate here, because P10's conclusion is `ε`-uniform even
though this input is not (`_formalization/deferrals.yaml#MATH-P10-eps-uniformity`).
-/

open MeasureTheory CylinderFourier PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra.Resolvent

open LandauDamping

variable {d : ℕ}

/-! ## `rem:P10-tonelli` / `eq:P10-Nb-P01` — the bridge to `LandauDamping.Rho_eps` -/

/-- **`eq:P10-Nb-P01`.** The repository's density bootstrap quantity is the `toReal` of the
source's own punctured functional: `Rho_ε(T) = N_b[u](T)`.

The content is **Tonelli and nothing else** (`rem:P10-tonelli`): the `∑'_k` and the `∫⁻_t` of a
nonnegative integrand commute (`lintegral_tsum`, which applies over the countable subtype
`{k // k ≠ 0}` exactly as over the full lattice), `ENNReal.ofReal` distributes over the product
because `⟨t⟩^{2b} ≥ 0`, and `√(x.toReal) = (x^{1/2}).toReal`.

Regime: every `P`, `T`, `u` with each mode slice measurable in time. `_hfin` is **unused** —
the identity is true on the divergent branch too, where both sides are the junk value `0` — and
is retained to document `eq:P10-Rho`'s implicit finiteness.

**Landed-statement edit, 2026-08-15 (P14 repair R2).** The conclusion used to be
`Rho_eps P u T = (NbAll P T u).toReal`, with `_hfin : NbAll P T u ≠ ∞`, because `Rho_eps` summed
over all of `ℤ^d`. `Rho_eps` is now indexed by the punctured lattice, so the identity holds at
the source's `Nb` and the index-set caveat is gone. The all-modes reading survives as
`NbAll`; see `LandauDamping.Rho_epsAll_le_Rho_eps_add_zeroMode` below. -/
theorem Nb_eq_Rho_eps (P : LDParameters d) {T : ℝ} (u : ℝ → LatticeVec d → ℂ)
    (hmeas : ∀ k : LatticeVec d, Measurable fun t => u t k) (_hfin : Nb P T u ≠ ∞) :
    Rho_eps P u T = (Nb P T u).toReal := by
  have hmeask : ∀ k : {k : LatticeVec d // k ≠ 0}, Measurable fun t : ℝ =>
      ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2) := by
    intro k
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((continuous_jbr_rpow (2 * P.b)).measurable).mul
      (((continuous_streamSymbolA P k.1).measurable).pow_const 2)).mul
      ((hmeas k.1).norm.pow_const 2)
  have hpt : ∀ t : ℝ, ENNReal.ofReal (jbr t ^ (2 * P.b))
      * ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2)
      = ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2) := by
    intro t
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos t).le _), mul_assoc]
  have hswap : (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (jbr t ^ (2 * P.b))
        * ∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2))
      = ∑' k : {k : LatticeVec d // k ≠ 0}, NbSqMode P T u k.1 := by
    simp_rw [hpt]
    exact lintegral_tsum fun k => (hmeask k).aemeasurable
  unfold Rho_eps
  rw [hswap, Nb, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

/-! ## `ass:P10-resolvent`(ii) -/

/-- **`ass:P10-resolvent`(ii) / `eq:P10-resolvent-identity`.** The resolvent identity
`R(t,k) = K(t,k) + ∫_0^t R(t−τ,k)K(τ,k) dτ` for a.e. `t > 0`, at every **nonzero** mode.

Stated only for `k ≠ 0` because `R` is only ever `|k|^{-1}`-bounded, so the zero mode never
enters (`rem:P10-mirror`); the mirrored form `R = K + K∗R` is equivalent by
`causalConv_comm` and is deliberately not a separate hypothesis. -/
def ResIdent (Kern Res : ℝ → LatticeVec d → ℂ) : Prop :=
  ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
    Res t k = Kern t k + ∫ τ in Set.Ioc (0 : ℝ) t, Res (t - τ) k * Kern τ k

/-! ## `prop:P10-volterra` -/

/-- `ass:P10-resolvent`(i) puts every mode slice of the resolvent in `L¹((0,T))`: it is bounded
there (`norm_resolvent_le`) and `(0,T)` has finite measure. This is the only property of `R` that
`prop:P10-volterra` consumes, and it needs no sign hypothesis on `γ`. -/
theorem integrableOn_resolvent_slice {Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ}
    (hRd : ResDecay Res C_R gamma) (hRmeas : ∀ k : LatticeVec d, Measurable fun t => Res t k)
    {k : LatticeVec d} (hk : k ≠ 0) (T : ℝ) :
    IntegrableOn (fun t => Res t k) (Set.Ioo 0 T) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  refine Integrable.mono'
    (integrable_const (C_R * (latticeNorm k)⁻¹ * Real.exp (|gamma| * latticeNorm k * T)))
    ((hRmeas k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_resolvent_le hRd hk ht.1.le ht.2.le

/-- **`prop:P10-volterra` / `eq:P10-C-solve`.** If, at every nonzero mode, `K`, `ρ̂`, `H`
are `L¹((0,T))`, the resolvent satisfies `ass:P10-resolvent`, and `ρ̂ = H + K∗ρ̂` a.e. on `(0,T]`,
then `ρ̂ = H + R∗H` a.e. on `(0,T]`.

The conclusion's `resConv Res H t k` unfolds definitionally to the source's
`∫_0^t R(t−τ,k)H(τ,k) dτ` (`resConv_def`).

Route: fix `k`, transport the three `L¹` hypotheses and the two a.e. equations from `(0,T]` to the
null-set-equivalent `(0,T)` (a single `Measure.restrict_congr_set Ioo_ae_eq_Ioc`, which is where
`CausalAlgebra.lean`'s `Ioo` convention is met), and apply `resolvent_solve`. The resolvent's own
`L¹((0,T))` membership comes from `integrableOn_resolvent_slice`.

Regime: any `T > 0`; **no** decay, smallness or uniqueness hypothesis beyond `ass:P10-resolvent`
itself. `hrho` is a named hypothesis of the source and is not removable (`rem:P10-circularity`;
see the module docstring). -/
theorem volterra_solve (T : ℝ) (hT : 0 < T) {Kern Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ}
    (hRd : ResDecay Res C_R gamma) (hRmeas : ∀ k : LatticeVec d, Measurable fun t => Res t k)
    (hRi : ResIdent Kern Res) {rho H : ℝ → LatticeVec d → ℂ}
    (hK : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => Kern t k) (Set.Ioc 0 T))
    (hrho : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T))
    (hHint : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T))
    (hvolt : ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + ∫ τ in Set.Ioc (0 : ℝ) t, Kern (t - τ) k * rho τ k) :
    ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + resConv Res H t k := by
  intro k hk
  have hres : volume.restrict (Set.Ioo (0 : ℝ) T) = volume.restrict (Set.Ioc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hK' : IntegrableOn (fun t => Kern t k) (Set.Ioo 0 T) := by
    rw [IntegrableOn, hres]; exact hK k hk
  have hrho' : IntegrableOn (fun t => rho t k) (Set.Ioo 0 T) := by
    rw [IntegrableOn, hres]; exact hrho k hk
  have hH' : IntegrableOn (fun t => H t k) (Set.Ioo 0 T) := by
    rw [IntegrableOn, hres]; exact hHint k hk
  have hR' : IntegrableOn (fun t => Res t k) (Set.Ioo 0 T) :=
    integrableOn_resolvent_slice hRd hRmeas hk T
  have hident' : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      Res t k = Kern t k + causalConv (fun s => Res s k) (fun s => Kern s k) t :=
    ae_restrict_of_ae_restrict_of_subset
      (fun t ht => Set.mem_Ioi.mpr ht.1) (hRi k hk)
  have hvolt' : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      rho t k = H t k + causalConv (fun s => Kern s k) (fun s => rho s k) t := by
    rw [hres]; exact hvolt k hk
  have hmain := resolvent_solve hT hK' hR' hH' hrho' hident' hvolt'
  rwa [hres] at hmain

/-! ## `cor:P10-reduction` -/

/-- **`cor:P10-reduction` / `eq:P10-reduction`.** If `ρ̂ = H + R∗H` a.e. at every nonzero mode,
then

`N_b[ρ̂](T) ≤ (1 + C_res)·N_b[H](T)`,

with `C_res = 8C₀/γ` of `eq:P10-Cres` — a constant depending only on `(C_R, γ, s, σ, b, λ(0))` and
in particular **free of `T`, `ε`, `k` and `H`**.

Route: per mode, the pointwise triangle inequality after multiplying by the nonnegative weight
`⟨t⟩^b𝒜`, then one `L²(0,T)` triangle inequality against the *majorant* `m_k ∗ (⟨·⟩^b𝒜|H|)` — not
against `R∗H`, whose measurability is never established and never needed — then
`Nb_le_of_mode_le`. Because `C_res` is `k`-free, the `ℓ²(kstar)` step is the mode-by-mode
squaring of `Nb_le_of_mode_le` and **no countable Minkowski inequality is used**.

Regime: `γ > 0`, `ass:P10-resolvent`(i), `H` measurable per mode, `N_b[H](T) < ∞`. No
integrability hypothesis on the convolution — `integrableOn_resolvent_mul` supplies it.

**Fidelity:** this is the source's `cor:P10-reduction` at the source's own functional `N_b`
(over `kstar`, `[0,∞]`-valued). *This paragraph used to continue: "it is **not** a bound on the
repository's `LandauDamping.Rho_eps`, which sums over all of `ℤ^d`."* Since 2026-08-15 `Rho_eps`
is indexed by `kstar` too, so `reduction_Rho_eps` below is the same bound read on the real side,
with no added hypothesis. -/
theorem reduction (P : LDParameters d) {T : ℝ} {Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ}
    (hg : 0 < gamma) (hRd : ResDecay Res C_R gamma) {rho H : ℝ → LatticeVec d → ℂ}
    (hHmeas : ∀ k : LatticeVec d, Measurable fun t => H t k)
    (hstep : ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + resConv Res H t k)
    (hH : Nb P T H ≠ ∞) :
    Nb P T rho ≤ (1 + ENNReal.ofReal (Cres P C_R gamma)) * Nb P T H := by
  refine Nb_le_of_mode_le P fun k hk => ?_
  have hCR : (0 : ℝ) ≤ C_R := hRd.const_nonneg hk
  have hfin : NbSqMode P T H k ≠ ∞ := NbSqMode_ne_top P hH hk
  have hmemG : MemLp (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0)) :=
    memLp_wAbsTrunc P (hHmeas k) hfin
  have hmemM : MemLp (resMaj P C_R gamma k (wAbsTrunc P T H k)) 2
      (volume.restrict (Set.Ioi 0)) := memLp_resMaj P hg hk hmemG
  have hMnn : ∀ t : ℝ, 0 ≤ resMaj P C_R gamma k (wAbsTrunc P T H k) t := fun t =>
    resMaj_nonneg P hCR k (fun x => wAbsTrunc_nonneg P T H k x) t
  -- the pointwise domination, a.e. on `(0,∞)`
  have hdom : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖wAbsTrunc P T rho k t‖
        ≤ (wAbsTrunc P T H k + resMaj P C_R gamma k (wAbsTrunc P T H k)) t := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (hstep k hk)] with t ht
    by_cases htm : t ∈ Set.Ioc (0 : ℝ) T
    · have hW : (0 : ℝ) ≤ jbr t ^ P.b * streamSymbolA P t k :=
        (jbr_rpow_mul_streamSymbolA_pos P t k).le
      have hconv := wAbsTrunc_resConv_le P hg hRd hk (hHmeas k) hfin t
      rw [wAbsTrunc_apply htm] at hconv
      rw [Real.norm_of_nonneg (wAbsTrunc_nonneg P T rho k t), wAbsTrunc_apply htm, wAbs_def,
        ht htm]
      have htri : ‖H t k + resConv Res H t k‖ ≤ ‖H t k‖ + ‖resConv Res H t k‖ :=
        norm_add_le _ _
      have hsplit : jbr t ^ P.b * streamSymbolA P t k * (‖H t k‖ + ‖resConv Res H t k‖)
          = wAbs P H k t + wAbs P (resConv Res H) k t := by
        rw [wAbs_def, wAbs_def]; ring
      have hHt : wAbs P H k t = wAbsTrunc P T H k t := (wAbsTrunc_apply htm H k).symm
      have hstep1 : jbr t ^ P.b * streamSymbolA P t k * ‖H t k + resConv Res H t k‖
          ≤ jbr t ^ P.b * streamSymbolA P t k * (‖H t k‖ + ‖resConv Res H t k‖) :=
        mul_le_mul_of_nonneg_left htri hW
      have : (wAbsTrunc P T H k + resMaj P C_R gamma k (wAbsTrunc P T H k)) t
          = wAbsTrunc P T H k t + resMaj P C_R gamma k (wAbsTrunc P T H k) t := rfl
      rw [this]
      linarith [hstep1, hsplit.le, hsplit.ge, hHt.le, hHt.ge, hconv]
    · have h0 : wAbsTrunc P T rho k t = 0 := Set.indicator_of_notMem htm _
      have : (wAbsTrunc P T H k + resMaj P C_R gamma k (wAbsTrunc P T H k)) t
          = wAbsTrunc P T H k t + resMaj P C_R gamma k (wAbsTrunc P T H k) t := rfl
      rw [h0, this, norm_zero]
      linarith [wAbsTrunc_nonneg P T H k t, hMnn t]
  rw [← eLpNorm_wAbsTrunc P T H k hmemG.aestronglyMeasurable]
  calc NbSqMode P T rho k ^ (1 / 2 : ℝ)
      ≤ eLpNorm (wAbsTrunc P T H k + resMaj P C_R gamma k (wAbsTrunc P T H k)) 2
          (volume.restrict (Set.Ioi 0)) :=
        NbSqMode_rpow_le_of_ae_norm_le P T rho k (hmemG.add hmemM).aestronglyMeasurable hdom
    _ ≤ eLpNorm (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0))
          + eLpNorm (resMaj P C_R gamma k (wAbsTrunc P T H k)) 2
              (volume.restrict (Set.Ioi 0)) :=
        eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0))
          + ENNReal.ofReal (Cres P C_R gamma)
              * eLpNorm (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0)) :=
        add_le_add le_rfl (eLpNorm_resMaj_le P hCR hg hk hmemG)
    _ = (1 + ENNReal.ofReal (Cres P C_R gamma))
          * eLpNorm (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0)) := by
        rw [add_mul, one_mul]

/-- A datum whose zero mode vanishes has `N_b^{all} = N_b`: the `k = 0` summand is `0`. -/
theorem NbAll_eq_Nb_of_zero_mode (P : LDParameters d) {T : ℝ} {u : ℝ → LatticeVec d → ℂ}
    (hzero : ∀ t : ℝ, u t 0 = 0) : NbAll P T u = Nb P T u := by
  have hz : NbSqMode P T u 0 = 0 := by
    have hpt : ∀ t : ℝ,
        ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t 0 ^ 2 * ‖u t 0‖ ^ 2) = 0 := by
      intro t
      rw [hzero t]
      simp
    unfold NbSqMode
    simp_rw [hpt]
    simp
  have hsupp : Function.support (fun k : LatticeVec d => NbSqMode P T u k)
      ⊆ {k : LatticeVec d | k ≠ 0} := by
    intro k hk hcon
    exact hk (by simp only [hcon]; exact hz)
  rw [NbAll_def, Nb]
  congr 1
  exact (tsum_subtype_eq_of_support_subset hsupp).symm

/-- **`cor:P10-reduction`, the `Rho_eps` form** (blueprint item 13-B):

`Rho_ε(T) ≤ (1 + C_res)·N_b[H](T)`

for the repository's landed bootstrap quantity `LandauDamping.Rho_eps`.

**Fidelity: exact, as of 2026-08-15.** This statement used to carry an added hypothesis
`hzero : ∀ t, rho t 0 = 0` and a finiteness hypothesis at the all-modes functional; the old
signature was

    (hrhomeas) (hHmeas) (hstep) (hzero : ∀ t : ℝ, rho t 0 = 0)
      (hfin : NbAll P T rho ≠ ∞) (hH : Nb P T H ≠ ∞)

and the accompanying paragraph recorded that `hzero` "is not in the source, and this repository
does not discharge it". Both are obsolete: `Rho_eps` is now indexed by the source's punctured
lattice (P14 repair R2), so `Nb_eq_Rho_eps` lands directly on `Nb` and the zero mode never has
to be argued about. The `NbAll_eq_Nb_of_zero_mode` step in the proof vanished with it.

`hfin` is genuinely consumed here (unlike in `Nb_eq_Rho_eps`): it is what turns the real
`Rho_eps` back into its `ℝ≥0∞` original through `ENNReal.ofReal_toReal`. -/
theorem reduction_Rho_eps (P : LDParameters d) {T : ℝ} {Res : ℝ → LatticeVec d → ℂ}
    {C_R gamma : ℝ} (hg : 0 < gamma) (hRd : ResDecay Res C_R gamma)
    {rho H : ℝ → LatticeVec d → ℂ}
    (hrhomeas : ∀ k : LatticeVec d, Measurable fun t => rho t k)
    (hHmeas : ∀ k : LatticeVec d, Measurable fun t => H t k)
    (hstep : ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + resConv Res H t k)
    (hfin : Nb P T rho ≠ ∞) (hH : Nb P T H ≠ ∞) :
    ENNReal.ofReal (Rho_eps P rho T)
      ≤ (1 + ENNReal.ofReal (Cres P C_R gamma)) * Nb P T H := by
  rw [Nb_eq_Rho_eps P rho hrhomeas hfin, ENNReal.ofReal_toReal hfin]
  exact reduction P hg hRd hHmeas hstep hH

end Volterra.Resolvent

/-! ## What the pre-2026-08-15 all-modes convention was, kept on the record

`LandauDamping.Rho_eps` used to sum over all of `ℤ^d`; it now sums over `kstar`. The four
declarations below are the account of the difference, so that the re-index deletes a divergence
without deleting information: the discarded quantity is exactly `Volterra.Resolvent.NbAll`, the
discarded summand is the zero mode, and both are bounded here. They are also what keeps `NbAll`,
`Nb_le_NbAll` and `NbAll_eq_Nb_of_zero_mode` from becoming dead code. -/

namespace LandauDamping

open Volterra.Resolvent

variable {d : ℕ}

/-- **The zero mode's contribution to the old all-modes density quantity**:
`√(N_b-per-mode at k = 0)`, in the same `√ ∘ toReal` reading `Rho_ε` uses.

Regime: every `P`, `rhohat`, `T`; total, since `NbSqMode` is an `∫⁻` of a nonnegative
integrand. On the divergent branch it takes the junk value `0`, exactly as `Rho_eps` does. -/
noncomputable def zeroModeRho (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) : ℝ :=
  Real.sqrt (Volterra.Resolvent.NbSqMode P T rhohat 0).toReal

/-- `zeroModeRho ≥ 0`. Unconditional — a `Real.sqrt`. -/
theorem zeroModeRho_nonneg (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) :
    0 ≤ zeroModeRho P rhohat T :=
  Real.sqrt_nonneg _

/-- **The all-modes functional is at most the punctured one plus the zero mode**:

`N_b^{all}[ρ̂](T) ≤ Rho_ε(T) + zeroModeRho(T)`.

This is what the pre-2026-08-15 `Rho_eps` measured, expressed in terms of what it measures now.
The mode sum splits as `∑_{k} = (k = 0 term) + ∑_{k ≠ 0}` (`ENNReal.tsum_eq_add_tsum_ite` plus
`tsum_subtype`), and `√(a+b) ≤ √a + √b`.

Regime: `hfin` is the finiteness of the all-modes functional; `hmeas` is per-mode measurability
in time. **`hmeas` is not in the blueprint's sketch and is not optional**: the identification of
`Rho_eps` with `Nb` runs through `Nb_eq_Rho_eps`, i.e. through Tonelli. -/
theorem Rho_epsAll_le_Rho_eps_add_zeroMode (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) {T : ℝ}
    (hmeas : ∀ k : LatticeVec d, Measurable fun t => rhohat t k)
    (hfin : Volterra.Resolvent.NbAll P T rhohat ≠ ∞) :
    (Volterra.Resolvent.NbAll P T rhohat).toReal
      ≤ Rho_eps P rhohat T + zeroModeRho P rhohat T := by
  classical
  set f : LatticeVec d → ℝ≥0∞ := fun k => NbSqMode P T rhohat k with hf
  -- the mode sum splits into the zero mode and the punctured sum
  have hsub : ∑' k : {k : LatticeVec d // k ≠ 0}, f k.1
      = ∑' k : LatticeVec d, Set.indicator {k : LatticeVec d | k ≠ 0} f k :=
    tsum_subtype {k : LatticeVec d | k ≠ 0} f
  have hsplit : ∑' k : LatticeVec d, f k
      = f 0 + ∑' k : {k : LatticeVec d // k ≠ 0}, f k.1 := by
    rw [ENNReal.tsum_eq_add_tsum_ite (0 : LatticeVec d), hsub]
    refine congrArg _ (tsum_congr fun k => ?_)
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Set.indicator_of_mem]
  -- finiteness transfers to both pieces
  have hStop : ∑' k : LatticeVec d, f k ≠ ∞ := by
    intro hcon
    exact hfin (by rw [NbAll_def, hcon, ENNReal.top_rpow_of_pos (by norm_num)])
  have hzero_ne : f 0 ≠ ∞ := by
    intro hcon
    exact hStop (by rw [hsplit, hcon, top_add])
  have hpunct_ne : (∑' k : {k : LatticeVec d // k ≠ 0}, f k.1) ≠ ∞ := by
    intro hcon
    exact hStop (by rw [hsplit, hcon, add_top])
  have hNb_ne : Nb P T rhohat ≠ ∞ := by
    rw [Nb]
    exact fun hcon => hpunct_ne (by
      simpa using (ENNReal.rpow_eq_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hcon)
  -- the two real quantities
  have hRho : Rho_eps P rhohat T = (Nb P T rhohat).toReal := Nb_eq_Rho_eps P rhohat hmeas hNb_ne
  have hNbval : (Nb P T rhohat).toReal
      = Real.sqrt (∑' k : {k : LatticeVec d // k ≠ 0}, f k.1).toReal := by
    rw [Nb, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  set a : ℝ := (f 0).toReal with ha
  set b : ℝ := (∑' k : {k : LatticeVec d // k ≠ 0}, f k.1).toReal with hb
  have hann : 0 ≤ a := ENNReal.toReal_nonneg
  have hbnn : 0 ≤ b := ENNReal.toReal_nonneg
  have hAllval : (Volterra.Resolvent.NbAll P T rhohat).toReal = Real.sqrt (a + b) := by
    rw [NbAll_def, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, hsplit,
      ENNReal.toReal_add hzero_ne hpunct_ne]
  have hsqrt : Real.sqrt (a + b) ≤ Real.sqrt b + Real.sqrt a := by
    have h1 : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt hann
    have h3 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hbnn
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (a + b),
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  rw [hAllval, hRho, hNbval, zeroModeRho]
  exact hsqrt

/-- **The zero mode's contribution, bounded by a `t`-free constant**:

`zeroModeRho(T) ≤ e^{λ(0)}·(∫_0^T ⟨t⟩^{2b}‖ρ̂(t,0)‖² dt)^{1/2}`.

The streaming symbol at the zero mode is `A(t;0,0) = e^{λ(t)}` (`streamSymbolA_zero`: the
on-line bracket `⟨0,0⟩` is `1`, so the polynomial factor disappears), and `λ` is antitone on
`Ici 0` with `λ(t) ≤ λ(0)` at every real `t` (`lam_le_lam_zero`). So the whole symbol factor is
absorbed into one constant depending on `P` alone.

Regime: every `P`, `rhohat`, `T`, with no measurability and no finiteness hypothesis — both
divergent branches are handled, using `1 ≤ e^{λ(t)}` (`lamInf_pos`) to see that the right-hand
integral is infinite only when `NbSqMode` is. -/
theorem zeroModeRho_le (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) :
    zeroModeRho P rhohat T
      ≤ Real.exp (lam P 0)
        * Real.sqrt ((∫⁻ t in Set.Ioc 0 T,
            ENNReal.ofReal (jbr t ^ (2 * P.b) * ‖rhohat t 0‖ ^ 2)).toReal) := by
  set J : ℝ≥0∞ := ∫⁻ t in Set.Ioc 0 T,
    ENNReal.ofReal (jbr t ^ (2 * P.b) * ‖rhohat t 0‖ ^ 2) with hJ
  have hjnn : ∀ t : ℝ, (0 : ℝ) ≤ jbr t ^ (2 * P.b) := fun t => Real.rpow_nonneg (jbr_pos t).le _
  have hAval : ∀ t : ℝ, streamSymbolA P t 0 = Real.exp (lam P t) := streamSymbolA_zero P
  -- the symbol at the zero mode is between `1` and `e^{λ(0)}`
  have hAlo : ∀ t : ℝ, (1 : ℝ) ≤ streamSymbolA P t 0 := by
    intro t
    rw [hAval t, Real.one_le_exp_iff]
    exact (lt_trans (lamInf_pos P) (lamInf_lt_lam P t)).le
  have hAhi : ∀ t : ℝ, 0 ≤ t → streamSymbolA P t 0 ≤ Real.exp (lam P 0) := by
    intro t ht
    rw [hAval t]
    exact Real.exp_le_exp.mpr (lam_le_lam_zero P ht)
  -- upper: the zero-mode functional is at most `e^{2λ(0)}·J`
  have hup : NbSqMode P T rhohat 0 ≤ ENNReal.ofReal (Real.exp (lam P 0) ^ 2) * J := by
    rw [hJ, NbSqMode, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hA0 : (0 : ℝ) ≤ streamSymbolA P t 0 := (streamSymbolA_pos P t 0).le
    have hsq : streamSymbolA P t 0 ^ 2 ≤ Real.exp (lam P 0) ^ 2 := by
      nlinarith [hAhi t ht.1.le, hA0]
    nlinarith [hjnn t, sq_nonneg ‖rhohat t 0‖, hsq,
      mul_nonneg (hjnn t) (sq_nonneg ‖rhohat t 0‖)]
  -- lower: `J` is at most the zero-mode functional, since the symbol is `≥ 1`
  have hlo : J ≤ NbSqMode P T rhohat 0 := by
    rw [hJ, NbSqMode]
    refine lintegral_mono fun t => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hA0 : (0 : ℝ) ≤ streamSymbolA P t 0 := (streamSymbolA_pos P t 0).le
    have hsq : (1 : ℝ) ≤ streamSymbolA P t 0 ^ 2 := by nlinarith [hAlo t]
    nlinarith [hjnn t, sq_nonneg ‖rhohat t 0‖, hsq,
      mul_nonneg (hjnn t) (sq_nonneg ‖rhohat t 0‖)]
  by_cases hJtop : J = ∞
  · have hNtop : NbSqMode P T rhohat 0 = ∞ := top_le_iff.mp (hJtop ▸ hlo)
    have hRHS : (0 : ℝ) ≤ Real.exp (lam P 0) * Real.sqrt J.toReal :=
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [zeroModeRho, hNtop, ENNReal.toReal_top, Real.sqrt_zero]
    exact hRHS
  · have hprod : ENNReal.ofReal (Real.exp (lam P 0) ^ 2) * J ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJtop
    have htoReal : (NbSqMode P T rhohat 0).toReal ≤ Real.exp (lam P 0) ^ 2 * J.toReal := by
      have h := ENNReal.toReal_mono hprod hup
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    calc zeroModeRho P rhohat T = Real.sqrt (NbSqMode P T rhohat 0).toReal := rfl
      _ ≤ Real.sqrt (Real.exp (lam P 0) ^ 2 * J.toReal) := Real.sqrt_le_sqrt htoReal
      _ = Real.exp (lam P 0) * Real.sqrt J.toReal := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

end LandauDamping
