import Coelestis.Organic.CurtinHammett
import ChemPaperLib.Electrochemistry.Marcus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# OR-06 · Brønsted catalysis law (from a linear free-energy relation) (proof)

**Theory.** A reaction is catalysed by each acid `HAᵢ` of a family (indexed by `i : ι`), the
rate-determining step being proton transfer from the catalyst to the substrate. Write
* `ΔG°ᵢ` for the standard free energy of acid dissociation of `HAᵢ`, so that its acid
  dissociation constant is `K_a,i = exp(−ΔG°ᵢ / (R T))`;
* `ΔG‡ᵢ` for the activation free energy of the catalysed step, so that its rate constant is the
  Eyring rate `kᵢ = (k_B T / h) exp(−ΔG‡ᵢ / (R T))` (transmission coefficient `1`).
If the activation free energies follow a **linear free-energy relation** across the family,
`ΔG‡ᵢ = α ΔG°ᵢ + c` with the same `α` and `c` for every acid, then
* **Brønsted catalysis law**: `log₁₀ kᵢ = α log₁₀ K_a,i + C` with the family constant
  `C = log₁₀(k_B T / h) − c / (R T ln 10)`; conversely the law with this `C` gives back the
  linear free-energy relation, so the two are equivalent;
* in ratio form, `kᵢ / kⱼ = (K_a,i / K_a,j)^α` for any two acids;
* when `0 ≤ α ≤ 1` (the Brønsted range) a stronger acid never catalyses more slowly and never
  gains more than its equilibrium advantage: `K_a,j ≤ K_a,i` gives `kⱼ ≤ kᵢ` and
  `kᵢ / kⱼ ≤ K_a,i / K_a,j`.

**Where `α` comes from (Marcus-type interpolation).** If the activation free energy is the
intersecting-parabola (Marcus) barrier of the proton-transfer step,
`ΔG‡ = (λ + ΔG°_PT)² / (4λ)` with intrinsic reorganisation free energy `λ > 0`, where the
proton-transfer free energy differs from the dissociation free energy by a constant `d` fixed by
the substrate, `ΔG°_PT = ΔG° + d`, then the local Brønsted coefficient is
`d log₁₀ k / d log₁₀ K_a = α(ΔG°_PT) = (λ + ΔG°_PT)/(2λ)` (FormalChem's `transferCoeff`).
It equals `1/2` at `ΔG°_PT = 0`, is strictly increasing, lies in `(0, 1)` exactly when
`|ΔG°_PT| < λ`, tends to `0` at the strongly exergonic extreme `ΔG°_PT → −λ⁺` and to `1` at the
strongly endergonic extreme `ΔG°_PT → λ⁻`. The Brønsted slope measured between two acids is
exactly `α` at the midpoint of their proton-transfer free energies, since the barrier is
quadratic.

**Setting and reuse.** Rate constants use the Eyring form `eyringRate` of OR-04
(`Coelestis.Organic.eyringRate kBoltz h R T ΔG‡ = kBoltz T / h · exp(−ΔG‡ / (R T))`); the
Marcus barrier and transfer coefficient are the vendored FormalChem definitions
`ChemPaperLib.Electrochemistry.Marcus.marcusBarrier` and `transferCoeff` (as in OR-05 and RT-09).
The acid dissociation constant and linear relation are explicit hypotheses (`hKa`, `hk`, `hLFER`).
`K_a` is dimensionless and `log k` uses fixed units; `k_B`, `h`, `R`, `T` are positive.
The log law needs no bound on `α`; `0 ≤ α ≤ 1` is assumed only where it is used.

**Proof sketch.** `log₁₀` of the Eyring form is `log₁₀(k_B T/h) − ΔG‡/(R T ln 10)`; substitute
the linear relation. Ratios are `exp(−α(ΔG°ᵢ − ΔG°ⱼ)/(R T)) = (K_a,i/K_a,j)^α`, and
`1 ≤ x^α ≤ x` for `x ≥ 1`, `0 ≤ α ≤ 1`. For the Marcus part, differentiate with the chain rule
using FormalChem's `hasDerivAt_marcusBarrier`; the rest is real algebra and continuity.

**Not covered.** A derivation of the linear free-energy relation itself (it is the hypothesis);
statistical corrections for catalysts with several equivalent protons or basic sites (the
`p`, `q` factors); general base catalysis (`log k = β log K_b + C`, the same algebra with
`K_b`); diffusion-controlled limits (Eigen), where `α` reaches exactly `0` or `1` outside the
parabola model; the Marcus inverted region `|ΔG°_PT| > λ`, where `α` leaves `[0, 1]`;
transmission coefficients other than `1`; solvent and temperature dependence of `α`.

Catalogue id: OR-06.

Proofs of the statements in `CoelestisStatements/Organic/BronstedCatalysis.lean`, under the same
names.
-/

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus Filter Topology

/-- `log₁₀ exp(−y/(R T)) = −y/(R T ln 10)`. -/
private lemma logb_exp_neg_div (R T y : ℝ) :
    Real.logb 10 (Real.exp (-y / (R * T))) = -y / (R * T * Real.log 10) := by
  rw [Real.logb, Real.log_exp]; ring

/-- `log₁₀` of the Eyring rate: `log₁₀(k_B T/h) − ΔG‡/(R T ln 10)`. -/
private lemma logb_eyringRate {kBoltz h R T : ℝ} (hkB : 0 < kBoltz) (hh : 0 < h) (hT : 0 < T)
    (g : ℝ) :
    Real.logb 10 (eyringRate kBoltz h R T g) =
      Real.logb 10 (kBoltz * T / h) - g / (R * T * Real.log 10) := by
  unfold eyringRate
  rw [Real.logb_mul (by positivity) (Real.exp_pos _).ne', logb_exp_neg_div]; ring

private lemma eyringRate_pos {kBoltz h R T : ℝ} (hkB : 0 < kBoltz) (hh : 0 < h) (hT : 0 < T)
    (g : ℝ) : 0 < eyringRate kBoltz h R T g := by
  unfold eyringRate; positivity

/-- Ratio of Eyring rates under the linear relation, as an exponential. -/
private lemma eyring_ratio {kBoltz h R T : ℝ} (hkB : 0 < kBoltz) (hh : 0 < h) (hT : 0 < T)
    (a b : ℝ) :
    eyringRate kBoltz h R T a / eyringRate kBoltz h R T b = Real.exp (-(a - b) / (R * T)) := by
  unfold eyringRate
  have : kBoltz * T / h ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ this, ← Real.exp_sub]; congr 1; ring

/-- **Brønsted catalysis law.** A linear free-energy relation `ΔG‡ᵢ = α ΔG°ᵢ + c` across a family
of acid catalysts gives `log₁₀ kᵢ = α log₁₀ K_a,i + (log₁₀(k_B T/h) − c/(R T ln 10))`. -/
theorem bronsted_law {ι : Type*} {kBoltz h R T α c : ℝ} {dG0 dGa k Ka : ι → ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T)
    (hKa : ∀ i, Ka i = Real.exp (-dG0 i / (R * T)))
    (hk : ∀ i, k i = eyringRate kBoltz h R T (dGa i))
    (hLFER : ∀ i, dGa i = α * dG0 i + c) (i : ι) :
    Real.logb 10 (k i) =
      α * Real.logb 10 (Ka i) + (Real.logb 10 (kBoltz * T / h) - c / (R * T * Real.log 10)) := by
  have hlog : Real.log 10 ≠ 0 := by positivity
  rw [hk, logb_eyringRate hkB hh hT, hKa, logb_exp_neg_div, hLFER]
  field_simp
  ring

/-- **Equivalence.** The Brønsted law with constant `log₁₀(k_B T/h) − c/(R T ln 10)` holds for
every acid of the family exactly when the linear free-energy relation `ΔG‡ᵢ = α ΔG°ᵢ + c` does. -/
theorem bronsted_iff_lfer {ι : Type*} {kBoltz h R T α c : ℝ} {dG0 dGa k Ka : ι → ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T)
    (hKa : ∀ i, Ka i = Real.exp (-dG0 i / (R * T)))
    (hk : ∀ i, k i = eyringRate kBoltz h R T (dGa i)) :
    (∀ i, dGa i = α * dG0 i + c) ↔
      ∀ i, Real.logb 10 (k i) =
        α * Real.logb 10 (Ka i) + (Real.logb 10 (kBoltz * T / h) - c / (R * T * Real.log 10)) := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hRT : 0 < R * T * Real.log 10 := by positivity
  constructor
  · intro hLFER i
    rw [hk, logb_eyringRate hkB hh hT, hKa, logb_exp_neg_div, hLFER]
    field_simp
    ring
  · intro hB i
    have h := hB i
    rw [hk, logb_eyringRate hkB hh hT, hKa, logb_exp_neg_div] at h
    field_simp at h
    nlinarith [h]

/-- **Ratio form.** Under the linear free-energy relation, `kᵢ / kⱼ = (K_a,i / K_a,j)^α`. -/
theorem bronsted_rate_ratio {ι : Type*} {kBoltz h R T α c : ℝ} {dG0 dGa k Ka : ι → ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T)
    (hKa : ∀ i, Ka i = Real.exp (-dG0 i / (R * T)))
    (hk : ∀ i, k i = eyringRate kBoltz h R T (dGa i))
    (hLFER : ∀ i, dGa i = α * dG0 i + c) (i j : ι) :
    k i / k j = (Ka i / Ka j) ^ α := by
  rw [hk, hk, eyring_ratio hkB hh hT, hKa, hKa, ← Real.exp_sub, ← Real.exp_mul, hLFER, hLFER]
  congr 1; ring

/-- **Brønsted range.** With `0 ≤ α ≤ 1`, a stronger acid (`K_a,j ≤ K_a,i`) catalyses at least as
fast, and its rate advantage never exceeds its equilibrium advantage:
`kⱼ ≤ kᵢ` and `kᵢ / kⱼ ≤ K_a,i / K_a,j`. -/
theorem bronsted_rate_ratio_bounds {ι : Type*} {kBoltz h R T α c : ℝ} {dG0 dGa k Ka : ι → ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T)
    (hKa : ∀ i, Ka i = Real.exp (-dG0 i / (R * T)))
    (hk : ∀ i, k i = eyringRate kBoltz h R T (dGa i))
    (hLFER : ∀ i, dGa i = α * dG0 i + c) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j : ι}
    (hKij : Ka j ≤ Ka i) :
    k j ≤ k i ∧ k i / k j ≤ Ka i / Ka j := by
  have hKj : 0 < Ka j := by rw [hKa]; exact Real.exp_pos _
  have hx : 1 ≤ Ka i / Ka j := (one_le_div hKj).mpr hKij
  have hkj : 0 < k j := by rw [hk]; exact eyringRate_pos hkB hh hT _
  have hratio := bronsted_rate_ratio hkB hh hR hT hKa hk hLFER i j
  have h1 : 1 ≤ k i / k j := hratio ▸ Real.one_le_rpow hx hα0
  refine ⟨(one_le_div hkj).mp h1, ?_⟩
  rw [hratio]
  calc (Ka i / Ka j) ^ α ≤ (Ka i / Ka j) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hα1
    _ = Ka i / Ka j := Real.rpow_one _

/-- **Local Brønsted coefficient in the Marcus model.** With the Marcus barrier
`ΔG‡ = marcusBarrier λ (ΔG° + d)`, as functions of the dissociation free energy `ΔG°`:
`d log₁₀ k / dΔG° = α · (−1/(R T ln 10))` with `α = transferCoeff λ (ΔG° + d)`, and
`d log₁₀ K_a / dΔG° = −1/(R T ln 10)`; so `d log₁₀ k / d log₁₀ K_a = α`. -/
theorem bronsted_marcus_hasDerivAt {kBoltz h R T lam d : ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T) (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (fun y => Real.logb 10 (eyringRate kBoltz h R T (marcusBarrier lam (y + d))))
        (transferCoeff lam (x + d) * -(1 / (R * T * Real.log 10))) x ∧
      HasDerivAt (fun y => Real.logb 10 (Real.exp (-y / (R * T))))
        (-(1 / (R * T * Real.log 10))) x := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hRT : R * T * Real.log 10 ≠ 0 := by positivity
  have hfun : (fun y => Real.logb 10 (eyringRate kBoltz h R T (marcusBarrier lam (y + d)))) =
      fun y => Real.logb 10 (kBoltz * T / h) - marcusBarrier lam (y + d) / (R * T * Real.log 10) := by
    funext y; exact logb_eyringRate hkB hh hT _
  have hfun2 : (fun y => Real.logb 10 (Real.exp (-y / (R * T)))) =
      fun y => -y / (R * T * Real.log 10) := by
    funext y; exact logb_exp_neg_div R T y
  rw [hfun, hfun2]
  have hB : HasDerivAt (fun y => marcusBarrier lam (y + d)) (transferCoeff lam (x + d)) x := by
    exact (hasDerivAt_marcusBarrier hlam (x + d)).comp_add_const x d
  constructor
  · have := (hB.div_const (R * T * Real.log 10)).const_sub (Real.logb 10 (kBoltz * T / h))
    convert this using 1; ring
  · have := ((hasDerivAt_id' x).neg).div_const (R * T * Real.log 10)
    rw [show -(1 / (R * T * Real.log 10)) = -1 / (R * T * Real.log 10) by ring]
    exact this

/-- **Measured Brønsted slope between two acids in the Marcus model.** For two acids with
proton-transfer free energies `x₁ ≠ x₂`, the slope of `log₁₀ k` against `log₁₀ K_a` is exactly
`transferCoeff λ ((x₁ + x₂)/2)`, the local coefficient at the midpoint. -/
theorem bronsted_marcus_secant {kBoltz h R T lam : ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T) (hlam : 0 < lam) {x₁ x₂ : ℝ}
    (hx : x₁ ≠ x₂) :
    (Real.logb 10 (eyringRate kBoltz h R T (marcusBarrier lam x₂)) -
        Real.logb 10 (eyringRate kBoltz h R T (marcusBarrier lam x₁))) /
      (Real.logb 10 (Real.exp (-x₂ / (R * T))) - Real.logb 10 (Real.exp (-x₁ / (R * T)))) =
      transferCoeff lam ((x₁ + x₂) / 2) := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hRT : R * T * Real.log 10 ≠ 0 := by positivity
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [logb_eyringRate hkB hh hT, logb_eyringRate hkB hh hT, logb_exp_neg_div, logb_exp_neg_div]
  unfold marcusBarrier transferCoeff
  rw [div_eq_iff (by
    rw [← sub_div]; exact div_ne_zero (by intro h; apply hsub; linarith) hRT)]
  field_simp
  ring

/-- **Marcus interpolation of `α`.** The Brønsted coefficient `α(x) = transferCoeff λ x` of the
Marcus model is `1/2` for thermoneutral proton transfer, strictly increasing in the
proton-transfer free energy `x`, in `(0, 1)` exactly when `|x| < λ`, and tends to `0` as
`x → −λ⁺` (strongly exergonic) and to `1` as `x → λ⁻` (strongly endergonic). -/
theorem bronsted_marcus_alpha {lam : ℝ} (hlam : 0 < lam) :
    transferCoeff lam 0 = 1 / 2 ∧ StrictMono (transferCoeff lam) ∧
      (∀ x, |x| < lam ↔ transferCoeff lam x ∈ Set.Ioo 0 1) ∧
      Tendsto (transferCoeff lam) (𝓝[>] (-lam)) (𝓝 0) ∧
      Tendsto (transferCoeff lam) (𝓝[<] lam) (𝓝 1) := by
  have hne : lam ≠ 0 := hlam.ne'
  have hc : Continuous (transferCoeff lam) := by
    unfold transferCoeff; fun_prop
  refine ⟨transferCoeff_selfExchange hlam, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    unfold transferCoeff
    have : a / lam < b / lam := div_lt_div_of_pos_right hab hlam
    linarith
  · intro x
    rw [transferCoeff_mem_Ioo_iff hlam x]; rfl
  · have := (hc.tendsto (-lam)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-lam)))
    convert this using 2
    unfold transferCoeff; field_simp; ring
  · have := (hc.tendsto lam).mono_left (nhdsWithin_le_nhds (s := Set.Iio lam))
    convert this using 2
    unfold transferCoeff; field_simp; ring

end Coelestis.Organic

/-!
## The Brønsted law inside the Marcus model: approximate, not exact

The linear free-energy relation `hLFER` above is an empirical input. Inside the Marcus
intersecting-parabola model it is false for three or more acids (`marcus_not_linear`: the
barrier has nonzero second difference), so it cannot be derived there. What the model does give
is the law with `α = 1/2` up to an explicit error: if every proton-transfer free energy
`ΔG°ᵢ + d` lies within `δ` of zero, then for any two acids
`|log₁₀(kᵢ/kⱼ) − ½ log₁₀(K_a,i/K_a,j)| ≤ δ/(2λ) · |log₁₀(K_a,i/K_a,j)|`
(`bronsted_law_of_marcus`). The constant is attained when both energies tend to `δ`.
Added by Claude Opus 5.5 medium (OR-06.8, OR-06.9).
-/

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus

/-- **Brønsted law from Marcus barriers, with error bound.** For proton-transfer free energies
`ΔG°ᵢ + d` within `δ` of zero, two catalysts obey the `α = 1/2` law up to the relative error
`δ/(2λ)`. -/
theorem bronsted_law_of_marcus {ι : Type*} {kBoltz h R T lam d δ : ℝ} {dG0 k Ka : ι → ℝ}
    (hkB : 0 < kBoltz) (hh : 0 < h) (hR : 0 < R) (hT : 0 < T) (hlam : 0 < lam)
    (hKa : ∀ i, Ka i = Real.exp (-dG0 i / (R * T)))
    (hk : ∀ i, k i = eyringRate kBoltz h R T (marcusBarrier lam (dG0 i + d)))
    (hSmall : ∀ i, |dG0 i + d| ≤ δ) (i j : ι) :
    |Real.logb 10 (k i / k j) - 1 / 2 * Real.logb 10 (Ka i / Ka j)| ≤
      δ / (2 * lam) * |Real.logb 10 (Ka i / Ka j)| := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hRT : 0 < R * T * Real.log 10 := by positivity
  have hkpos : ∀ m, 0 < k m := fun m => by rw [hk]; exact eyringRate_pos hkB hh hT _
  have hKpos : ∀ m, 0 < Ka m := fun m => by rw [hKa]; exact Real.exp_pos _
  have hLval : Real.logb 10 (Ka i / Ka j) = -(dG0 i - dG0 j) / (R * T * Real.log 10) := by
    rw [Real.logb_div (hKpos i).ne' (hKpos j).ne', hKa, hKa, logb_exp_neg_div,
      logb_exp_neg_div]
    ring
  have hkval : Real.logb 10 (k i / k j) = Real.logb 10 (Ka i / Ka j) *
      (1 / 2 + ((dG0 i + d) + (dG0 j + d)) / (4 * lam)) := by
    rw [Real.logb_div (hkpos i).ne' (hkpos j).ne', hk, hk, logb_eyringRate hkB hh hT,
      logb_eyringRate hkB hh hT, hLval]
    unfold marcusBarrier
    field_simp
    ring
  rw [hkval]
  have hsplit : Real.logb 10 (Ka i / Ka j) *
        (1 / 2 + ((dG0 i + d) + (dG0 j + d)) / (4 * lam)) -
      1 / 2 * Real.logb 10 (Ka i / Ka j) =
      Real.logb 10 (Ka i / Ka j) * (((dG0 i + d) + (dG0 j + d)) / (4 * lam)) := by ring
  have h4 : (0 : ℝ) < 4 * lam := by positivity
  rw [hsplit, abs_mul, abs_div, abs_of_pos h4]
  have hab : |(dG0 i + d) + (dG0 j + d)| ≤ 2 * δ :=
    (abs_add_le _ _).trans (by linarith [hSmall i, hSmall j])
  calc |Real.logb 10 (Ka i / Ka j)| * (|(dG0 i + d) + (dG0 j + d)| / (4 * lam))
      ≤ |Real.logb 10 (Ka i / Ka j)| * (2 * δ / (4 * lam)) := by
        gcongr
    _ = δ / (2 * lam) * |Real.logb 10 (Ka i / Ka j)| := by
        field_simp
        ring

/-- **The exact linear law fails for Marcus barriers.** Three equally spaced proton-transfer
free energies never lie on one line `ΔG‡ = α x + c`, since the second difference of the barrier
is `s²/(2λ) ≠ 0`. -/
theorem marcus_not_linear {lam x s : ℝ} (hlam : 0 < lam) (hs : s ≠ 0) :
    ¬ ∃ α c : ℝ, marcusBarrier lam x = α * x + c ∧
      marcusBarrier lam (x + s) = α * (x + s) + c ∧
      marcusBarrier lam (x + 2 * s) = α * (x + 2 * s) + c := by
  rintro ⟨α, c, h0, h1, h2⟩
  have key : marcusBarrier lam (x + 2 * s) - 2 * marcusBarrier lam (x + s) +
      marcusBarrier lam x = s ^ 2 / (2 * lam) := by
    unfold marcusBarrier
    field_simp
    ring
  rw [h0, h1, h2] at key
  have hzero : s ^ 2 / (2 * lam) = 0 := by rw [← key]; ring
  exact div_ne_zero (pow_ne_zero 2 hs) (by positivity) hzero

end Coelestis.Organic
