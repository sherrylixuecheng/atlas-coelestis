import LandauDamping.Volterra.Resolvent.Weights

/-!
# The density functional `N_b` and its per-mode `L²` reading (P10 Layer C.0)

`def:P10-Nb`. The functional the whole of Layer C is stated in,

    N_b[u](T) = ( ∑_{k ≠ 0} ∫_0^T ⟨t⟩^{2b}·𝒜(t;k,kt)²·|u(t,k)|² dt )^{1/2},

together with the two things every later file needs of it: the **per-mode** squared quantity
`NbSqMode` it is assembled from, and the identification of `NbSqMode^{1/2}` with an honest
`MeasureTheory.eLpNorm` on `(0,∞)` — which is the form `Volterra.volterra_absorption_Lp` speaks.

* `wAbs P u k t = ⟨t⟩^b·𝒜(t;k,kt)·‖u(t,k)‖` — the weighted modulus, a **nonnegative real**;
* `wAbsTrunc P T u k` — its zero-extension outside `(0,T]`, the single device that moves the
  bounded interval `(0,T]` of `def:P10-Nb` onto the half-line `(0,∞)` of the base's Young layer;
* `NbSqMode P T u k` — the per-mode `∫⁻`, `[0,∞]`-valued;
* `Nb` (over `k ≠ 0`, the source's `kstar`) and `NbAll` (over all of `ℤ^d`). The two differ
  exactly by the zero mode; see `Reduction.lean` and
  `_formalization/deferrals.yaml#LBL-P07-F4`. **This line used to describe `NbAll` as "the index
  set the landed `LandauDamping.Rho_eps` uses"; since 2026-08-15 (P14 repair R2) `Rho_eps` is
  indexed by `kstar`, i.e. by `Nb`.**

## Why `[0,∞]` and not `ℝ`

`N_b` is a `∫⁻` of a nonnegative integrand, so it is **total**: no integrability hypothesis is
needed to write it down, and `N_b[u] ≠ ∞` is the honest spelling of the source's "`u` lies in the
space". This is `run_acceleration.md` §3.4's rule, and it is what lets
`thm:P10-resolvent-bound`(ii) carry no integrability hypothesis at all — finiteness of the right
side *implies* the left side's inner integral converges (`thm:P10-resolvent-bound`(i)).

The landed `LandauDamping.Rho_eps` makes the opposite *representation* choice (`√((…).toReal)`, a
real with a junk `0` on the divergent branch). The bridge is `Reduction.Nb_eq_Rho_eps`. It no
longer makes the opposite *index-set* choice: since 2026-08-15 both sum over `kstar`.

## The one summation device

Every Layer-C bound is proved **per mode** and then summed by `Nb_le_of_mode_le`: because the
constant of `eq:P10-Cres` is `k`-free, a mode-by-mode inequality between the `L²(0,T)` norms
squares, sums and takes a square root without any `ℓ²` Minkowski inequality. That is why no
countable triangle inequality appears anywhere in this subtree.
-/

open MeasureTheory CylinderFourier PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra.Resolvent

open LandauDamping

variable {d : ℕ}

/-! ## The weighted modulus -/

/-- The **weighted modulus** `⟨t⟩^b·𝒜(t;k,kt)·‖u(t,k)‖` of `def:P10-Nb`'s integrand: a
nonnegative real whose square is the integrand of `NbSqMode`. Regime: every `P`, `u`, `k`, `t`. -/
noncomputable def wAbs (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ) (k : LatticeVec d)
    (t : ℝ) : ℝ :=
  jbr t ^ P.b * streamSymbolA P t k * ‖u t k‖

theorem wAbs_def (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (t : ℝ) :
    wAbs P u k t = jbr t ^ P.b * streamSymbolA P t k * ‖u t k‖ := rfl

theorem wAbs_nonneg (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (t : ℝ) :
    0 ≤ wAbs P u k t :=
  mul_nonneg (jbr_rpow_mul_streamSymbolA_pos P t k).le (norm_nonneg _)

/-- **`eq:P10-dominated`, applied form.** The unweighted modulus is dominated by the weighted
one, because `⟨t⟩^b·𝒜 ≥ 1` (`one_le_jbr_rpow_mul_streamSymbolA`). -/
theorem norm_le_wAbs (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (t : ℝ) :
    ‖u t k‖ ≤ wAbs P u k t :=
  abs_le_weighted (P := P) t k (u t k)

theorem measurable_wAbs (P : LDParameters d) {u : ℝ → LatticeVec d → ℂ} {k : LatticeVec d}
    (hu : Measurable fun t => u t k) : Measurable (wAbs P u k) :=
  ((continuous_jbr_rpow_mul_streamSymbolA P k).measurable).mul hu.norm

/-- The zero-extension of the weighted modulus outside the source's time interval `(0,T]`. This
is the **only** place the bounded interval of `def:P10-Nb` is traded for the half-line `(0,∞)` on
which `Volterra.volterra_absorption_Lp` is stated; the trade is exact, not approximate, because
extension by zero changes neither `L²` norm. -/
noncomputable def wAbsTrunc (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ)
    (k : LatticeVec d) : ℝ → ℝ :=
  Set.indicator (Set.Ioc 0 T) (wAbs P u k)

theorem wAbsTrunc_apply {P : LDParameters d} {T t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    (u : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) :
    wAbsTrunc P T u k t = wAbs P u k t := Set.indicator_of_mem ht _

theorem wAbsTrunc_nonneg (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ)
    (k : LatticeVec d) (t : ℝ) : 0 ≤ wAbsTrunc P T u k t :=
  Set.indicator_nonneg (fun s _ => wAbs_nonneg P u k s) t

theorem measurable_wAbsTrunc (P : LDParameters d) (T : ℝ) {u : ℝ → LatticeVec d → ℂ}
    {k : LatticeVec d} (hu : Measurable fun t => u t k) : Measurable (wAbsTrunc P T u k) :=
  (measurable_wAbs P hu).indicator measurableSet_Ioc

/-! ## `def:P10-Nb` -/

/-- The **per-mode squared** density functional
`∫_0^T ⟨t⟩^{2b}·𝒜(t;k,kt)²·‖u(t,k)‖² dt ∈ [0,∞]`. Total: no integrability hypothesis. -/
noncomputable def NbSqMode (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ)
    (k : LatticeVec d) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 T,
    ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k ^ 2 * ‖u t k‖ ^ 2)

/-- **`def:P10-Nb`.** `N_b[u](T) = (∑_{k ≠ 0} ∫_0^T ⟨t⟩^{2b}𝒜²‖u‖²)^{1/2} ∈ [0,∞]`, over the
source's punctured lattice `kstar`. -/
noncomputable def Nb (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ) : ℝ≥0∞ :=
  (∑' k : {k : LatticeVec d // k ≠ 0}, NbSqMode P T u k.1) ^ (1 / 2 : ℝ)

theorem Nb_def (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ) :
    Nb P T u
      = (∑' k : {k : LatticeVec d // k ≠ 0},
          ∫⁻ t in Set.Ioc 0 T,
            ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2))
        ^ (1 / 2 : ℝ) := rfl

/-- The **all-modes** sibling of `Nb`, summing over all of `ℤ^d` including `k = 0`.

*This docstring used to read: "This is the index set the landed `LandauDamping.Rho_eps` uses, and
it exists only so that `Nb_eq_Rho_eps` can be stated."* Both halves are obsolete as of
2026-08-15 (P14 repair R2): `Rho_eps` is now indexed by `kstar`, so `Nb_eq_Rho_eps` is stated at
`Nb`. `NbAll` is kept as the record of the former convention, and its consumers are
`LandauDamping.Rho_epsAll_le_Rho_eps_add_zeroMode` and `NbAll_eq_Nb_of_zero_mode` in
`Reduction.lean`. Every estimate in this subtree is at `Nb`. See
`_formalization/deferrals.yaml#LBL-P07-F4`. -/
noncomputable def NbAll (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ) : ℝ≥0∞ :=
  (∑' k : LatticeVec d, NbSqMode P T u k) ^ (1 / 2 : ℝ)

theorem NbAll_def (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ) :
    NbAll P T u = (∑' k : LatticeVec d, NbSqMode P T u k) ^ (1 / 2 : ℝ) := rfl

/-- `N_b` never sees more than `N_b^{all}`: the punctured sum is a subsum. -/
theorem Nb_le_NbAll (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ) :
    Nb P T u ≤ NbAll P T u := by
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _

/-! ## The per-mode `L²` reading -/

/-- The integrand of `NbSqMode` is the square of the weighted modulus. -/
theorem NbSqMode_eq_lintegral_sq (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ)
    (k : LatticeVec d) :
    NbSqMode P T u k = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (wAbs P u k t ^ 2) := by
  refine lintegral_congr fun t => ?_
  congr 1
  have hjbr : (jbr t ^ P.b) ^ 2 = jbr t ^ (2 * P.b) := by
    rw [← Real.rpow_natCast (jbr t ^ P.b) 2, ← Real.rpow_mul (jbr_pos t).le]
    norm_num
    ring_nf
  rw [wAbs_def]
  rw [← hjbr]
  ring

/-- The raw `L²` seminorm of the truncated weighted modulus is the square root of the
per-mode functional. The identity uses the lower integral and holds for every profile. -/
theorem eLpNorm'_wAbsTrunc (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ)
    (k : LatticeVec d) :
    eLpNorm' (wAbsTrunc P T u k) 2 (volume.restrict (Set.Ioi 0))
      = NbSqMode P T u k ^ (1 / 2 : ℝ) := by
  rw [eLpNorm'_eq_lintegral_eNorm, NbSqMode_eq_lintegral_sq]
  congr 1
  have hpt : ∀ t : ℝ, ‖wAbsTrunc P T u k t‖ₑ ^ (2 : ℝ)
      = Set.indicator (Set.Ioc (0 : ℝ) T) (fun t => ENNReal.ofReal (wAbs P u k t ^ 2)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
    · rw [Set.indicator_of_mem ht, wAbsTrunc_apply ht,
        Real.enorm_of_nonneg (wAbs_nonneg P u k t),
        ENNReal.ofReal_rpow_of_nonneg (wAbs_nonneg P u k t) (by norm_num)]
      norm_num
    · rw [Set.indicator_of_notMem ht, wAbsTrunc, Set.indicator_of_notMem ht]
      simp
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]

/-- For an a.e. strongly measurable truncated weighted modulus the two seminorms agree. -/
theorem eLpNorm_wAbsTrunc (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ)
    (k : LatticeVec d)
    (hm : AEStronglyMeasurable (wAbsTrunc P T u k) (volume.restrict (Set.Ioi 0))) :
    eLpNorm (wAbsTrunc P T u k) 2 (volume.restrict (Set.Ioi 0))
      = NbSqMode P T u k ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm, ENNReal.toReal_ofNat,
    eLpNorm'_wAbsTrunc]

/-- A measurable majorant controls the square root of the per-mode functional. -/
theorem NbSqMode_rpow_le_of_ae_norm_le (P : LDParameters d) (T : ℝ)
    (u : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Set.Ioi 0)))
    (hdom : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖wAbsTrunc P T u k t‖ ≤ G t) :
    NbSqMode P T u k ^ (1 / 2 : ℝ)
      ≤ eLpNorm G 2 (volume.restrict (Set.Ioi 0)) := by
  rw [← eLpNorm'_wAbsTrunc, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hG,
    ENNReal.toReal_ofNat]
  exact eLpNorm'_mono_ae (by norm_num)
    (hdom.mono fun t ht => ht.trans (by simpa only [Real.norm_eq_abs] using le_abs_self (G t)))

/-- For a measurable profile, a finite per-mode functional gives `L²((0,∞))` membership. -/
theorem memLp_wAbsTrunc (P : LDParameters d) {T : ℝ} {u : ℝ → LatticeVec d → ℂ}
    {k : LatticeVec d} (hu : Measurable fun t => u t k) (hfin : NbSqMode P T u k ≠ ∞) :
    MemLp (wAbsTrunc P T u k) 2 (volume.restrict (Set.Ioi 0)) := by
  apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
  rw [eLpNorm_wAbsTrunc P T u k (measurable_wAbsTrunc P T hu).aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin

/-! ## Finiteness and summation -/

/-- Finiteness of `N_b` is finiteness of every nonzero mode. -/
theorem NbSqMode_ne_top (P : LDParameters d) {T : ℝ} {u : ℝ → LatticeVec d → ℂ}
    (hfin : Nb P T u ≠ ∞) {k : LatticeVec d} (hk : k ≠ 0) : NbSqMode P T u k ≠ ∞ := by
  have hS : (∑' j : {j : LatticeVec d // j ≠ 0}, NbSqMode P T u j.1) ≠ ∞ := by
    intro hcon
    exact hfin (by rw [Nb, hcon, ENNReal.top_rpow_of_pos (by norm_num)])
  exact ne_top_of_le_ne_top hS
    (ENNReal.le_tsum (f := fun j : {j : LatticeVec d // j ≠ 0} => NbSqMode P T u j.1) ⟨k, hk⟩)

/-- **The summation device.** A mode-by-mode inequality `N_b[u]_k ≤ C·N_b[v]_k` between the
per-mode `L²(0,T)` norms — at a `k`-free `C` — squares, sums and takes a square root.

This replaces the source's `ℓ²(kstar;L²(0,T))` triangle inequality everywhere in this subtree:
because `eq:P10-Cres`'s constant is `k`-free (`rem:P10-Tfree`), no countable Minkowski inequality
is ever needed. -/
theorem Nb_le_of_mode_le (P : LDParameters d) {T : ℝ} {u v : ℝ → LatticeVec d → ℂ} {C : ℝ≥0∞}
    (h : ∀ k : LatticeVec d, k ≠ 0 →
      NbSqMode P T u k ^ (1 / 2 : ℝ) ≤ C * NbSqMode P T v k ^ (1 / 2 : ℝ)) :
    Nb P T u ≤ C * Nb P T v := by
  have hsq : ∀ k : LatticeVec d, k ≠ 0 →
      NbSqMode P T u k ≤ C ^ (2 : ℝ) * NbSqMode P T v k := by
    intro k hk
    calc NbSqMode P T u k = (NbSqMode P T u k ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ (C * NbSqMode P T v k ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (h k hk) (by norm_num)
      _ = C ^ (2 : ℝ) * NbSqMode P T v k := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hsum : (∑' k : {k : LatticeVec d // k ≠ 0}, NbSqMode P T u k.1)
      ≤ C ^ (2 : ℝ) * ∑' k : {k : LatticeVec d // k ≠ 0}, NbSqMode P T v k.1 := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => hsq k.1 k.2
  calc Nb P T u ≤ (C ^ (2 : ℝ)
        * ∑' k : {k : LatticeVec d // k ≠ 0}, NbSqMode P T v k.1) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsum (by norm_num)
    _ = C * Nb P T v := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
        norm_num
        rfl

end Volterra.Resolvent
