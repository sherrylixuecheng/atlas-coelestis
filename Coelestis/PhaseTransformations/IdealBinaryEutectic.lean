import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Coelestis.PhaseTransformations.IdealBinaryLens

/-!
# PT-20 · Ideal binary eutectic: Schröder–van Laar liquidus curves and the eutectic point (proof)

**Theory.** Two components A and B that are completely immiscible in the solid state and form an
ideal liquid solution give a simple eutectic phase diagram. Each pure solid coexists with the
liquid along its liquidus curve; the two liquidus curves meet at the eutectic point, where the
liquid coexists with both pure solids.

**Setting and assumptions** (each an explicit hypothesis below). Pure A melts at `T_A > 0`, pure B
at `T_B > 0` (no ordering of `T_A` and `T_B` is needed); gas constant `R > 0`; temperature `T > 0`;
molar enthalpies of fusion `ΔH_A, ΔH_B > 0`, independent of temperature (`ΔC_p = 0`).
* Fusion Gibbs energies (liquid minus solid of the pure component):
  `G_i^l(T) − G_i^s(T) = ΔG_i(T) = ΔH_i (1 − T/T_i)` (`fusionGibbs` from PT-19), hypotheses `hG`,
  `hGA`, `hGB`; for the eutectic point they are assumed at every `T > 0`, with the pure-component
  Gibbs energies given as functions of `T`.
* The solids are pure (immiscible, activity one): the chemical potential of solid `i` is
  `G_i^s = idealChemPot G_i^s RT 1`.
* The liquid is an ideal solution with A mole fraction `x`: `μ_A = G_A^l + RT ln x`,
  `μ_B = G_B^l + RT ln (1 − x)` (`idealChemPot` from PT-19).
* Liquid of composition `x` coexists with pure solid `i` when the two chemical potentials of `i`
  are equal (`CoexistsWithPureSolid`); the eutectic point is a pair `(T, x)` at which the liquid
  coexists with both pure solids (`IsEutecticPoint`).

**Version.** The Schröder–van Laar form `ln x_i = −(ΔH_i/R)(1/T − 1/T_i)` of each liquidus, with
`x_A = x` and `x_B = 1 − x`. Equivalently `x_i = k_i(T)` with the partition ratio
`k_i = exp(−ΔG_i/(RT))` (`partitionRatio` from PT-19), so the A-liquidus is `x = k_A(T)` and the
B-liquidus is `x = 1 − k_B(T)`.

**Results.**
* `log_partitionRatio`: `ln k(T) = −(ΔH/R)(1/T − 1/T_m)`.
* `coexistsWithPureSolid_iff`, `schroederVanLaar`: for `x > 0`, coexistence with pure solid `i`
  holds iff `x_i = k_i(T)`, iff `ln x_i = −(ΔH_i/R)(1/T − 1/T_i)`.
* `partitionRatio_mem_Ioo_iff`: the liquidus composition lies in `(0, 1)` iff `T < T_i`.
* `strictMonoOn_partitionRatio`: `k_i` is strictly increasing in `T > 0` (each liquidus rises
  monotonically to its pure-component melting point).
* `isEutecticPoint_iff`: at `T > 0` and `x ∈ (0, 1)`, `(T, x)` is a eutectic point iff
  `x = k_A(T)` and `1 − x = k_B(T)`.
* `existsUnique_eutecticTemperature`: there is exactly one `T > 0` with `k_A(T) + k_B(T) = 1`.
* `idealEutectic_existsUnique`: there is exactly one eutectic point `(T_E, x_E)` with `T_E > 0` and
  `x_E ∈ (0, 1)`.
* `isEutecticPoint_lt_melting`: every eutectic point lies below both melting points.

**Proof sketch.** Equality of chemical potentials with `x_s = 1` is the partition law
`x = k(T)` (PT-19 `idealChemPot_eq_iff`), and `−ΔG/(RT) = −(ΔH/R)(1/T − 1/T_m)`. Hence
`k(T) = exp(−(ΔH/R)(1/T − 1/T_m))` is continuous and strictly increasing on `T > 0`, tends to `0`
as `T → 0⁺`, and equals `1` at `T_m`. The sum `k_A + k_B` therefore tends to `0` at `0⁺` and
exceeds `1` at `min(T_A, T_B)`; the intermediate value theorem gives a root, and strict
monotonicity makes it unique. The composition is then `x_E = k_A(T_E)`.

**Not covered.** Partial solid solubility (terminal solid solutions); a non-ideal liquid;
temperature-dependent `ΔH` or `ΔC_p ≠ 0`; pressure dependence; stability of the three-phase
equilibrium against other phase assemblages (common tangent construction, PT-02); the lever rule
(TH-09) and the solidification path; the lens diagram with complete solid miscibility (PT-19).

Catalogue id: not registered (proposed extension of PT-19 / PT-09). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- Liquid with mole fraction `x` of a component coexists with the pure (immiscible) solid of
that component: the chemical potential `G_s` of the pure solid (activity one) equals the
ideal-solution chemical potential `G_l + RT ln x` in the liquid. `Gs, Gl` are the pure-component
molar Gibbs energies of solid and liquid, `RT` the thermal energy. -/
def CoexistsWithPureSolid (Gs Gl RT x : ℝ) : Prop :=
  idealChemPot Gs RT 1 = idealChemPot Gl RT x

/-- Eutectic point of an ideal binary A–B system with immiscible solids: at temperature `T` the
ideal liquid of A mole fraction `x` coexists with pure solid A and with pure solid B.
`GAs, GAl, GBs, GBl` are the pure-component molar Gibbs energies of solid and liquid A and B as
functions of temperature, `R` the gas constant. -/
def IsEutecticPoint (GAs GAl GBs GBl : ℝ → ℝ) (R T x : ℝ) : Prop :=
  CoexistsWithPureSolid (GAs T) (GAl T) (R * T) x ∧
    CoexistsWithPureSolid (GBs T) (GBl T) (R * T) (1 - x)

/-! ### The partition ratio in Schröder–van Laar form -/

private theorem partitionRatio_eq_exp_inv {ΔH Tm R T : ℝ} (hTm : Tm ≠ 0) (hR : R ≠ 0)
    (hT : T ≠ 0) :
    partitionRatio ΔH Tm R T = Real.exp (-(ΔH / R) * (1 / T - 1 / Tm)) := by
  unfold partitionRatio fusionGibbs
  congr 1
  field_simp

/-- **Schröder–van Laar exponent.** `ln k(T) = −(ΔH/R)(1/T − 1/T_m)`. -/
theorem log_partitionRatio {ΔH Tm R T : ℝ} (hTm : Tm ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) :
    Real.log (partitionRatio ΔH Tm R T) = -(ΔH / R) * (1 / T - 1 / Tm) := by
  rw [partitionRatio_eq_exp_inv hTm hR hT, Real.log_exp]

/-! ### Liquidus curves -/

/-- Coexistence of the ideal liquid with a pure solid is the partition law `x = k(T)`. -/
theorem coexistsWithPureSolid_iff {R T Tm ΔH Gs Gl x : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hG : Gl - Gs = fusionGibbs ΔH Tm T) (hx : 0 < x) :
    CoexistsWithPureSolid Gs Gl (R * T) x ↔ x = partitionRatio ΔH Tm R T := by
  unfold CoexistsWithPureSolid
  rw [idealChemPot_eq_iff (mul_pos hR hT) one_pos hx, mul_one, hG]
  exact Iff.rfl

/-- **Schröder–van Laar liquidus.** The ideal liquid with mole fraction `x > 0` of a component
coexists with that pure solid iff `ln x = −(ΔH/R)(1/T − 1/T_m)`. -/
theorem schroederVanLaar {R T Tm ΔH Gs Gl x : ℝ} (hR : 0 < R) (hT : 0 < T) (hTm : 0 < Tm)
    (hG : Gl - Gs = fusionGibbs ΔH Tm T) (hx : 0 < x) :
    CoexistsWithPureSolid Gs Gl (R * T) x ↔ Real.log x = -(ΔH / R) * (1 / T - 1 / Tm) := by
  rw [coexistsWithPureSolid_iff hR hT hG hx, ← log_partitionRatio hTm.ne' hR.ne' hT.ne']
  have hk : 0 < partitionRatio ΔH Tm R T := Real.exp_pos _
  constructor
  · intro h
    rw [h]
  · intro h
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hk) h

/-- The liquidus composition `k(T)` lies in `(0, 1)` exactly below the melting point. -/
theorem partitionRatio_mem_Ioo_iff {ΔH Tm R T : ℝ} (hH : 0 < ΔH) (hTm : 0 < Tm) (hR : 0 < R)
    (hT : 0 < T) : partitionRatio ΔH Tm R T ∈ Ioo (0 : ℝ) 1 ↔ T < Tm := by
  rw [← partitionRatio_lt_one_iff hH hTm hR hT]
  exact ⟨fun h => h.2, fun h => ⟨Real.exp_pos _, h⟩⟩

/-- The liquidus composition `k(T)` is strictly increasing in `T > 0`. -/
theorem strictMonoOn_partitionRatio {ΔH Tm R : ℝ} (hH : 0 < ΔH) (hTm : Tm ≠ 0) (hR : 0 < R) :
    StrictMonoOn (partitionRatio ΔH Tm R) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := hs
  have ht0 : 0 < t := ht
  rw [partitionRatio_eq_exp_inv hTm hR.ne' hs0.ne', partitionRatio_eq_exp_inv hTm hR.ne' ht0.ne',
    Real.exp_lt_exp]
  have hinv : 1 / t < 1 / s := one_div_lt_one_div_of_lt hs0 hst
  have hc : 0 < ΔH / R := div_pos hH hR
  nlinarith [mul_lt_mul_of_pos_left hinv hc]

private theorem continuousOn_partitionRatio (ΔH Tm : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (partitionRatio ΔH Tm R) (Ioi 0) := by
  have h : ContinuousOn (fun t : ℝ => -fusionGibbs ΔH Tm t / (R * t)) (Ioi 0) :=
    ContinuousOn.div (f := fun t : ℝ => -fusionGibbs ΔH Tm t) (g := fun t : ℝ => R * t)
      (by unfold fusionGibbs; fun_prop) (by fun_prop)
      (fun t ht => mul_ne_zero hR.ne' (Set.mem_Ioi.1 ht).ne')
  show ContinuousOn (fun t : ℝ => Real.exp (-fusionGibbs ΔH Tm t / (R * t))) (Ioi 0)
  exact h.rexp

private theorem tendsto_partitionRatio_zero {ΔH Tm R : ℝ} (hH : 0 < ΔH) (hTm : Tm ≠ 0)
    (hR : 0 < R) : Tendsto (partitionRatio ΔH Tm R) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => T⁻¹ + -Tm⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun T : ℝ => -(ΔH / R) * (T⁻¹ + -Tm⁻¹)) (𝓝[>] 0) atBot :=
    h1.const_mul_atTop_of_neg (neg_neg_of_pos (div_pos hH hR))
  have h3 := Real.tendsto_exp_atBot.comp h2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  show Real.exp (-(ΔH / R) * (T⁻¹ + -Tm⁻¹)) = partitionRatio ΔH Tm R T
  rw [partitionRatio_eq_exp_inv hTm hR.ne' (Set.mem_Ioi.1 hT).ne']
  congr 1
  ring

/-! ### The eutectic point -/

/-- At `T > 0` and `x ∈ (0, 1)`, `(T, x)` is a eutectic point iff `x` lies on the A-liquidus
`x = k_A(T)` and on the B-liquidus `1 − x = k_B(T)`. -/
theorem isEutecticPoint_iff {R T TA TB ΔHA ΔHB x : ℝ} {GAs GAl GBs GBl : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hGA : GAl T - GAs T = fusionGibbs ΔHA TA T) (hGB : GBl T - GBs T = fusionGibbs ΔHB TB T)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IsEutecticPoint GAs GAl GBs GBl R T x ↔
      x = partitionRatio ΔHA TA R T ∧ 1 - x = partitionRatio ΔHB TB R T := by
  unfold IsEutecticPoint
  rw [coexistsWithPureSolid_iff hR hT hGA hx.1,
    coexistsWithPureSolid_iff hR hT hGB (sub_pos.2 hx.2)]

/-- Every eutectic point lies strictly below both melting points. -/
theorem isEutecticPoint_lt_melting {R T TA TB ΔHA ΔHB x : ℝ} {GAs GAl GBs GBl : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hTA : 0 < TA) (hTB : 0 < TB) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB)
    (hGA : GAl T - GAs T = fusionGibbs ΔHA TA T) (hGB : GBl T - GBs T = fusionGibbs ΔHB TB T)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hE : IsEutecticPoint GAs GAl GBs GBl R T x) :
    T < TA ∧ T < TB := by
  obtain ⟨h1, h2⟩ := (isEutecticPoint_iff hR hT hGA hGB hx).1 hE
  refine ⟨(partitionRatio_lt_one_iff hHA hTA hR hT).1 ?_,
    (partitionRatio_lt_one_iff hHB hTB hR hT).1 ?_⟩
  · rw [← h1]
    exact hx.2
  · rw [← h2]
    linarith [hx.1]

/-- **Eutectic temperature.** There is exactly one `T > 0` at which the two liquidus curves meet,
`k_A(T) + k_B(T) = 1`. -/
theorem existsUnique_eutecticTemperature {R TA TB ΔHA ΔHB : ℝ} (hR : 0 < R) (hTA : 0 < TA)
    (hTB : 0 < TB) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB) :
    ∃! T : ℝ, 0 < T ∧ partitionRatio ΔHA TA R T + partitionRatio ΔHB TB R T = 1 := by
  have hmono : StrictMonoOn
      (fun T : ℝ => partitionRatio ΔHA TA R T + partitionRatio ΔHB TB R T) (Ioi 0) :=
    fun s hs t ht hst => add_lt_add (strictMonoOn_partitionRatio hHA hTA.ne' hR hs ht hst)
      (strictMonoOn_partitionRatio hHB hTB.ne' hR hs ht hst)
  have hcont : ContinuousOn
      (fun T : ℝ => partitionRatio ΔHA TA R T + partitionRatio ΔHB TB R T) (Ioi 0) :=
    (continuousOn_partitionRatio ΔHA TA hR).add (continuousOn_partitionRatio ΔHB TB hR)
  have hlim : Tendsto (fun T : ℝ => partitionRatio ΔHA TA R T + partitionRatio ΔHB TB R T)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_partitionRatio_zero hHA hTA.ne' hR).add
      (tendsto_partitionRatio_zero hHB hTB.ne' hR)
    rwa [add_zero] at h
  have hm : 0 < min TA TB := lt_min hTA hTB
  have hfm : 1 < partitionRatio ΔHA TA R (min TA TB) + partitionRatio ΔHB TB R (min TA TB) := by
    have hA0 : 0 < partitionRatio ΔHA TA R (min TA TB) := Real.exp_pos _
    have hB0 : 0 < partitionRatio ΔHB TB R (min TA TB) := Real.exp_pos _
    rcases min_choice TA TB with h | h
    · rw [h] at hB0 ⊢
      rw [partitionRatio_self ΔHA R hTA.ne']
      linarith
    · rw [h] at hA0 ⊢
      rw [partitionRatio_self ΔHB R hTB.ne']
      linarith
  obtain ⟨a, hfa, ha⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (Ioo_mem_nhdsGT hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min TA TB))).exists
  have hsub : Icc a (min TA TB) ⊆ Ioi 0 := fun t ht => ha.1.trans_le ht.1
  obtain ⟨T, hT, hfT⟩ := intermediate_value_Icc ha.2.le (hcont.mono hsub) ⟨hfa.le, hfm.le⟩
  have hT0 : 0 < T := ha.1.trans_le hT.1
  refine ⟨T, ⟨hT0, hfT⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact hmono.injOn hy hT0 (hfy.trans hfT.symm)

/-- **Ideal eutectic point.** For immiscible pure solids and an ideal liquid, there is exactly one
eutectic point `(T_E, x_E)` with `T_E > 0` and `x_E ∈ (0, 1)`. -/
theorem idealEutectic_existsUnique {R TA TB ΔHA ΔHB : ℝ} {GAs GAl GBs GBl : ℝ → ℝ}
    (hR : 0 < R) (hTA : 0 < TA) (hTB : 0 < TB) (hHA : 0 < ΔHA) (hHB : 0 < ΔHB)
    (hGA : ∀ T, 0 < T → GAl T - GAs T = fusionGibbs ΔHA TA T)
    (hGB : ∀ T, 0 < T → GBl T - GBs T = fusionGibbs ΔHB TB T) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ IsEutecticPoint GAs GAl GBs GBl R p.1 p.2 := by
  obtain ⟨T, ⟨hT, hsum⟩, huniq⟩ := existsUnique_eutecticTemperature hR hTA hTB hHA hHB
  have hA0 : 0 < partitionRatio ΔHA TA R T := Real.exp_pos _
  have hB0 : 0 < partitionRatio ΔHB TB R T := Real.exp_pos _
  have hx : partitionRatio ΔHA TA R T ∈ Ioo (0 : ℝ) 1 := ⟨hA0, by linarith⟩
  refine ⟨(T, partitionRatio ΔHA TA R T), ⟨hT, hx, ?_⟩, ?_⟩
  · exact (isEutecticPoint_iff hR hT (hGA T hT) (hGB T hT) hx).2 ⟨rfl, by linarith⟩
  · rintro ⟨T', x'⟩ ⟨hT', hx', hE⟩
    dsimp only at hT' hx' hE
    obtain ⟨h1, h2⟩ := (isEutecticPoint_iff hR hT' (hGA T' hT') (hGB T' hT') hx').1 hE
    have hTT : T' = T := huniq T' ⟨hT', by linarith⟩
    rw [hTT] at h1
    exact Prod.ext hTT h1

end Coelestis.PhaseTransformations
