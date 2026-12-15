import ChemPaperLib.NuclearAndRadiochemistry.DecayChains
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope

/-!
# NR-06 · Isochron dating: Rb–Sr and Pb–Pb linear isochrons (statement)

**Theory.** A set of cogenetic samples (minerals of one rock, or whole-rock samples) that formed
together a time `t` ago and have stayed closed to parent and daughter ever since lie on a straight
line, the isochron, in a ratio–ratio plot normalised to a stable, non-radiogenic isotope of the
daughter element. The slope of the line gives the age.

**Rb–Sr (single parent → single daughter).** For each sample `i` let `P₀ᵢ` and `D₀ᵢ` be the
amounts of parent (⁸⁷Rb) and daughter (⁸⁷Sr) when the system closed, and `Sᵢ ≠ 0` the amount of the
stable reference isotope (⁸⁶Sr), which does not change. The assumptions are explicit hypotheses:

* closed system, constant decay constant `λ`: the parent today is `Pᵢ = P₀ᵢ e^{−λt}`
  (FormalChem's exponential decay `batemanN1 λ P₀ᵢ t`, the NP-01 law), and every decayed parent
  atom is now a daughter atom, `Dᵢ = D₀ᵢ + (P₀ᵢ − Pᵢ)`;
* common initial ratio: `D₀ᵢ / Sᵢ = R₀` for every sample (isotopic homogenisation at formation).

Then `Dᵢ/Sᵢ = R₀ + (e^{λt} − 1) · Pᵢ/Sᵢ` (`isochron_collinear`): all points
`(⁸⁷Rb/⁸⁶Sr, ⁸⁷Sr/⁸⁶Sr)` lie on one line with intercept the initial ratio and slope
`e^{λt} − 1` (`isochronSlope`). The slope is strictly increasing in `t` for `λ > 0`
(`isochronSlope_strictMono`) and `t = ln(1 + m)/λ` recovers the age (`isochronAge_slope`), so any two
samples with different parent ratios fix the age (`isochron_age_of_two_samples`). The same algebra
covers every single-parent isochron (Sm–Nd, Lu–Hf, …).

**Pb–Pb (two uranium chains).** ²³⁸U decays (through its chain, treated as one step, i.e. secular
equilibrium of the intermediates) to ²⁰⁶Pb with constant `λ₂₃₈`, and ²³⁵U to ²⁰⁷Pb with `λ₂₃₅`;
²⁰⁴Pb is the stable reference. With closed systems, common initial ratios
`(²⁰⁶Pb/²⁰⁴Pb)₀ = a₀`, `(²⁰⁷Pb/²⁰⁴Pb)₀ = b₀`, and a present-day ²³⁵U/²³⁸U ratio `r` common to all
samples, the points `(²⁰⁶Pb/²⁰⁴Pb, ²⁰⁷Pb/²⁰⁴Pb)` lie on a line through `(a₀, b₀)` with slope
`r (e^{λ₂₃₅t} − 1)/(e^{λ₂₃₈t} − 1)` (`pbPb_collinear`, `pbPbSlope`), which is independent of the
uranium content. For `0 < λ₂₃₈ < λ₂₃₅` and `r > 0` it is strictly increasing on `t > 0`
(`pbPbSlope_strictMonoOn`), so the slope determines the age (`pbPbSlope_injOn`,
`pbPb_age_of_two_samples`).

**Proof sketch.** Substituting `P₀ = P e^{λt}` gives the line. Monotonicity of `e^{λt} − 1` is that
of `exp`. For Pb–Pb, put `X = e^{λ₂₃₈t} > 1` and `k = λ₂₃₅/λ₂₃₈ > 1`: then
`(e^{λ₂₃₅t} − 1)/(e^{λ₂₃₈t} − 1) = (X^k − 1)/(X − 1)` is the slope of a secant of the strictly
convex `x ↦ x^k` from `1` to `X`, which increases with `X`.

**Not covered.** Open-system behaviour (gain or loss of parent or daughter, partial resetting,
mixing lines that mimic isochrons), error-weighted regression of real data (York fits, MSWD),
U–Pb concordia and discordia, intermediate members of the uranium chains out of secular equilibrium,
variable present-day ²³⁵U/²³⁸U, and the numerical values of the decay constants.
This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nuclear/Isochron.lean` under the same names, and `lake comparator`
checks that they prove exactly these statements. Catalogue id NR-06.
-/

namespace Coelestis.Nuclear

open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Slope `e^{λt} − 1` of a single-parent (e.g. Rb–Sr) isochron of age `t`. -/
noncomputable def isochronSlope (l t : ℝ) : ℝ := Real.exp (l * t) - 1

/-- Age `ln(1 + m)/λ` read from a single-parent isochron of slope `m`. -/
noncomputable def isochronAge (l m : ℝ) : ℝ := Real.log (1 + m) / l

/-- Slope `r (e^{λ₂₃₅t} − 1)/(e^{λ₂₃₈t} − 1)` of a Pb–Pb isochron of age `t`, with present-day
²³⁵U/²³⁸U ratio `r`. -/
noncomputable def pbPbSlope (r l235 l238 t : ℝ) : ℝ :=
  r * (Real.exp (l235 * t) - 1) / (Real.exp (l238 * t) - 1)

/-- **Rb–Sr isochron equation.** Cogenetic samples, closed to parent and daughter since a common
time `t` ago (parent `Pᵢ = P₀ᵢ e^{−λt}`, daughter `Dᵢ = D₀ᵢ + (P₀ᵢ − Pᵢ)`), with a common initial
daughter ratio `D₀ᵢ/Sᵢ = R₀` to a stable reference isotope `Sᵢ ≠ 0`, all satisfy
`Dᵢ/Sᵢ = R₀ + (e^{λt} − 1) · Pᵢ/Sᵢ`: the points lie on one line of slope `isochronSlope λ t`. -/
theorem isochron_collinear {ι : Type*} (P0 D0 S P D : ι → ℝ) (l t R0 : ℝ)
    (hS : ∀ i, S i ≠ 0) (hInit : ∀ i, D0 i / S i = R0)
    (hParent : ∀ i, P i = batemanN1 l (P0 i) t) (hDaughter : ∀ i, D i = D0 i + (P0 i - P i)) :
    ∀ i, D i / S i = R0 + isochronSlope l t * (P i / S i) := by
  sorry

/-- The single-parent isochron slope `e^{λt} − 1` is strictly increasing in the age `t` for
`λ > 0`. -/
theorem isochronSlope_strictMono {l : ℝ} (hl : 0 < l) : StrictMono (isochronSlope l) := by
  sorry

/-- The age formula `t = ln(1 + m)/λ` inverts the isochron slope `m = e^{λt} − 1`. -/
theorem isochronAge_slope {l : ℝ} (hl : l ≠ 0) (t : ℝ) :
    isochronAge l (isochronSlope l t) = t := by
  sorry

/-- **Age from two samples.** Under the hypotheses of `isochron_collinear` with `λ ≠ 0`, any two
samples `i`, `j` with different parent ratios determine the age: `t = ln(1 + m)/λ`, where
`m = (Dⱼ/Sⱼ − Dᵢ/Sᵢ)/(Pⱼ/Sⱼ − Pᵢ/Sᵢ)` is the slope through their two points. -/
theorem isochron_age_of_two_samples {ι : Type*} (P0 D0 S P D : ι → ℝ) (l t R0 : ℝ)
    (hl : l ≠ 0) (hS : ∀ i, S i ≠ 0) (hInit : ∀ i, D0 i / S i = R0)
    (hParent : ∀ i, P i = batemanN1 l (P0 i) t) (hDaughter : ∀ i, D i = D0 i + (P0 i - P i))
    (i j : ι) (hij : P i / S i ≠ P j / S j) :
    t = isochronAge l ((D j / S j - D i / S i) / (P j / S j - P i / S i)) := by
  sorry

/-- **Pb–Pb isochron.** Cogenetic samples closed since a common time `t` ago: ²³⁸U and ²³⁵U decay
with constants `λ₂₃₈`, `λ₂₃₅` (`U = U₀ e^{−λt}`) into ²⁰⁶Pb and ²⁰⁷Pb (`Pb = Pb₀ + (U₀ − U)`),
with common initial ratios `Pb6₀/Pb4 = a₀`, `Pb7₀/Pb4 = b₀` to the stable ²⁰⁴Pb (`Pb4 ≠ 0`) and a
common present ²³⁵U/²³⁸U ratio `r` (`U5 = r · U8`). If `λ₂₃₈ ≠ 0` and `t ≠ 0`, every sample satisfies
`Pb7/Pb4 − b₀ = pbPbSlope r λ₂₃₅ λ₂₃₈ t · (Pb6/Pb4 − a₀)`: the points lie on one line through
`(a₀, b₀)` whose slope depends only on `t`, the decay constants and `r`. -/
theorem pbPb_collinear {ι : Type*} (U8₀ U5₀ Pb4 Pb6₀ Pb7₀ U8 U5 Pb6 Pb7 : ι → ℝ)
    (l238 l235 t a0 b0 r : ℝ) (hl238 : l238 ≠ 0) (ht : t ≠ 0)
    (hPb4 : ∀ i, Pb4 i ≠ 0) (hInit6 : ∀ i, Pb6₀ i / Pb4 i = a0)
    (hInit7 : ∀ i, Pb7₀ i / Pb4 i = b0)
    (hU8 : ∀ i, U8 i = batemanN1 l238 (U8₀ i) t) (hU5 : ∀ i, U5 i = batemanN1 l235 (U5₀ i) t)
    (hPb6 : ∀ i, Pb6 i = Pb6₀ i + (U8₀ i - U8 i)) (hPb7 : ∀ i, Pb7 i = Pb7₀ i + (U5₀ i - U5 i))
    (hRatio : ∀ i, U5 i = r * U8 i) :
    ∀ i, Pb7 i / Pb4 i - b0 = pbPbSlope r l235 l238 t * (Pb6 i / Pb4 i - a0) := by
  sorry

/-- **Pb–Pb slope is strictly monotone in the age.** For `r > 0` and `0 < λ₂₃₈ < λ₂₃₅` (²³⁵U is
the shorter-lived isotope), `t ↦ r (e^{λ₂₃₅t} − 1)/(e^{λ₂₃₈t} − 1)` is strictly increasing on
`t > 0`. -/
theorem pbPbSlope_strictMonoOn {r l235 l238 : ℝ} (hr : 0 < r) (hl238 : 0 < l238)
    (hlt : l238 < l235) : StrictMonoOn (pbPbSlope r l235 l238) (Set.Ioi 0) := by
  sorry

/-- **The Pb–Pb slope fixes the age.** Under the hypotheses of `pbPbSlope_strictMonoOn`, two
positive ages with the same Pb–Pb slope are equal. -/
theorem pbPbSlope_injOn {r l235 l238 : ℝ} (hr : 0 < r) (hl238 : 0 < l238)
    (hlt : l238 < l235) : Set.InjOn (pbPbSlope r l235 l238) (Set.Ioi 0) := by
  sorry

/-- **Pb–Pb age from two samples.** Under the hypotheses of `pbPb_collinear` with `t > 0`,
`r > 0` and `0 < λ₂₃₈ < λ₂₃₅`, if two samples have different ²⁰⁶Pb/²⁰⁴Pb then any positive age `t'`
whose Pb–Pb slope equals the slope through their two points is the true age `t`. -/
theorem pbPb_age_of_two_samples {ι : Type*} (U8₀ U5₀ Pb4 Pb6₀ Pb7₀ U8 U5 Pb6 Pb7 : ι → ℝ)
    (l238 l235 t a0 b0 r : ℝ) (hr : 0 < r) (hl238 : 0 < l238) (hlt : l238 < l235) (ht : 0 < t)
    (hPb4 : ∀ i, Pb4 i ≠ 0) (hInit6 : ∀ i, Pb6₀ i / Pb4 i = a0)
    (hInit7 : ∀ i, Pb7₀ i / Pb4 i = b0)
    (hU8 : ∀ i, U8 i = batemanN1 l238 (U8₀ i) t) (hU5 : ∀ i, U5 i = batemanN1 l235 (U5₀ i) t)
    (hPb6 : ∀ i, Pb6 i = Pb6₀ i + (U8₀ i - U8 i)) (hPb7 : ∀ i, Pb7 i = Pb7₀ i + (U5₀ i - U5 i))
    (hRatio : ∀ i, U5 i = r * U8 i) (i j : ι) (hij : Pb6 i / Pb4 i ≠ Pb6 j / Pb4 j)
    {t' : ℝ} (ht' : 0 < t')
    (hslope : pbPbSlope r l235 l238 t' =
      (Pb7 j / Pb4 j - Pb7 i / Pb4 i) / (Pb6 j / Pb4 j - Pb6 i / Pb4 i)) :
    t' = t := by
  sorry

end Coelestis.Nuclear
