import ChemPaperLib.Electrochemistry.Marcus
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# OR-05 · Bell–Evans–Polanyi principle and Hammond postulate (intersecting-parabola model)

**Theory.** Along a single reaction coordinate `x`, the reactant valley is the parabola
`E_R(x) = λ x²` (minimum `0` at `x = 0`) and the product valley is the parabola of the same
curvature `E_P(x) = λ (x − 1)² + ΔE` (minimum `ΔE` at `x = 1`). Here `ΔE` is the reaction energy
(`ΔE < 0` exothermic, `ΔE > 0` endothermic) and `λ = E_R(1) > 0` is the energy needed to distort
the reactant into the product geometry without reacting. The transition state is taken to be the
crossing of the two curves (the zero-coupling limit). Then
* the crossing is unique, at `x‡ = (λ + ΔE)/(2λ)`, and lies strictly between the two minima when
  `|ΔE| < λ`; the barrier is `E_a(ΔE) = E_R(x‡) = (λ + ΔE)²/(4λ)`;
* **Bell–Evans–Polanyi**: `dE_a/dΔE = (λ + ΔE)/(2λ) = x‡`, which is `1/2` at `ΔE = 0` and lies in
  `(0, 1)` for `|ΔE| < λ`. Exactly, `E_a(ΔE) = λ/4 + ΔE/2 + ΔE²/(4λ)`, so to first order in `ΔE`
  the barrier obeys the linear BEP relation `E_a ≈ E_a(0) + α ΔE` with `α = 1/2`. The barrier is
  strictly increasing on `ΔE ≥ −λ` and strictly convex in `ΔE`;
* **Hammond**: the transition-state position `x‡` is strictly increasing in `ΔE`. An exothermic
  step has an early transition state (`x‡ < 1/2`, nearer the reactant) whose energy is closer to
  that of the reactant (`E_a < E_a − ΔE`); an endothermic step has a late transition state
  (`x‡ > 1/2`, nearer the product) whose energy is closer to that of the product
  (`E_a − ΔE < E_a`). As `ΔE → λ⁻` the transition state merges with the product, `x‡ → 1` and
  `E_a − ΔE → 0`; as `ΔE → −λ⁺` it merges with the reactant, `x‡ → 0` and `E_a → 0`.

**Setting and reuse.** The parabolas, the crossing point, the barrier and its slope are the
definitions of the vendored FormalChem Marcus module (`ChemPaperLib.Electrochemistry.Marcus`, the
import behind RT-09), specialised to force constant `k = 2λ`, reactant minimum `q_R = 0` and
product minimum `q_P = 1`: `G_R (2λ) 0 x = λ x²`, `G_P (2λ) 1 ΔE x = λ (x − 1)² + ΔE`,
`qTS (2λ) 0 1 ΔE = x‡`, `marcusBarrier λ ΔE = (λ + ΔE)²/(4λ)` and
`transferCoeff λ ΔE = (λ + ΔE)/(2λ)`. Energies may be read as energies or free energies; the
assumption `λ > 0` is explicit in every theorem, and `|ΔE| < λ` wherever it is needed.

**Proof sketch.** Real algebra: the crossing equation is linear in `x`; the barrier and its
expansion are `field_simp; ring`; the derivative is FormalChem's `hasDerivAt_marcusBarrier`;
convexity is `a u² + b v² − (a u + b v)² = a b (u − v)²` for `a + b = 1`; the limits follow from
continuity.

**Not covered.** The Marcus inverted region `|ΔE| > λ` (there the crossing leaves `[0, 1]`);
anharmonic or unequal-curvature wells; electronic coupling at the crossing (adiabatic splitting);
multidimensional surfaces; the Marcus or Eyring rate itself (RT-05, RT-09). The vendored PhotoLean
Sabatier files (`vendor/PhotoLean/PhotoLean/Sabatier/`) take *linear* Brønsted–Evans–Polanyi
branches as definitions for volcano plots; that is a different statement and is not used here.

Catalogue id: OR-05.
-/

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus Filter Topology

/-- The FormalChem wells with `k = 2λ`, `q_R = 0`, `q_P = 1` are `λ x²` and `λ (x − 1)² + ΔE`. -/
theorem bep_wells (lam dE x : ℝ) :
    G_R (2 * lam) 0 x = lam * x ^ 2 ∧ G_P (2 * lam) 1 dE x = lam * (x - 1) ^ 2 + dE := by
  constructor <;> simp only [G_R, G_P] <;> ring

/-- **Crossing point.** For `λ > 0` the two wells cross exactly once, at
`x‡ = qTS (2λ) 0 1 ΔE = (λ + ΔE)/(2λ)`. -/
theorem bep_crossing_iff {lam : ℝ} (hlam : 0 < lam) (dE x : ℝ) :
    G_R (2 * lam) 0 x = G_P (2 * lam) 1 dE x ↔ x = qTS (2 * lam) 0 1 dE := by
  exact crossing_iff_eq_qTS (by positivity) zero_ne_one dE x

/-- The crossing point is `(λ + ΔE)/(2λ)`, which is FormalChem's transfer coefficient. -/
theorem bep_qTS_eq {lam : ℝ} (hlam : 0 < lam) (dE : ℝ) :
    qTS (2 * lam) 0 1 dE = (lam + dE) / (2 * lam) ∧
      qTS (2 * lam) 0 1 dE = transferCoeff lam dE := by
  have hne : lam ≠ 0 := hlam.ne'
  constructor <;> simp only [qTS, transferCoeff] <;> field_simp <;> ring

/-- For `|ΔE| < λ` the crossing lies strictly between the reactant and product minima. -/
theorem bep_qTS_mem_Ioo {lam dE : ℝ} (hlam : 0 < lam) (hdE : |dE| < lam) :
    qTS (2 * lam) 0 1 dE ∈ Set.Ioo 0 1 := by
  rw [(bep_qTS_eq hlam dE).2]
  exact (transferCoeff_mem_Ioo_iff hlam dE).1 hdE

/-- **Barrier.** The energy of the crossing above the reactant minimum is
`marcusBarrier λ ΔE = (λ + ΔE)²/(4λ)`. -/
theorem bep_barrier_eq {lam : ℝ} (hlam : 0 < lam) (dE : ℝ) :
    G_R (2 * lam) 0 (qTS (2 * lam) 0 1 dE) - G_R (2 * lam) 0 0 = marcusBarrier lam dE ∧
      marcusBarrier lam dE = (lam + dE) ^ 2 / (4 * lam) := by
  have hne : lam ≠ 0 := hlam.ne'
  refine ⟨?_, rfl⟩
  simp only [G_R, qTS, marcusBarrier]
  field_simp
  ring

/-- **Bell–Evans–Polanyi slope.** `dE_a/dΔE = x‡ = (λ + ΔE)/(2λ)`. -/
theorem bep_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (dE : ℝ) :
    HasDerivAt (marcusBarrier lam) (qTS (2 * lam) 0 1 dE) dE := by
  rw [(bep_qTS_eq hlam dE).2]
  exact hasDerivAt_marcusBarrier hlam dE

/-- The BEP slope is `1/2` for a thermoneutral reaction. -/
theorem bep_slope_zero {lam : ℝ} (hlam : 0 < lam) : qTS (2 * lam) 0 1 0 = 1 / 2 := by
  rw [(bep_qTS_eq hlam 0).2]
  exact transferCoeff_selfExchange hlam

/-- **Linear BEP relation with `α = 1/2`.** Exact expansion
`E_a(ΔE) = E_a(0) + ΔE/2 + ΔE²/(4λ)`, with `E_a(0) = λ/4`: the remainder is second order. -/
theorem bep_expansion {lam : ℝ} (hlam : 0 < lam) (dE : ℝ) :
    marcusBarrier lam 0 = lam / 4 ∧
      marcusBarrier lam dE = marcusBarrier lam 0 + dE / 2 + dE ^ 2 / (4 * lam) := by
  have hne : lam ≠ 0 := hlam.ne'
  constructor <;> simp only [marcusBarrier] <;> field_simp <;> ring

/-- The barrier is strictly increasing in `ΔE` on `ΔE ≥ −λ` (in particular on `|ΔE| < λ`). -/
theorem bep_barrier_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (marcusBarrier lam) (Set.Ici (-lam)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only [marcusBarrier]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- The barrier is strictly convex in `ΔE`. -/
theorem bep_barrier_strictConvexOn {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (marcusBarrier lam) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ huv a b ha hb hab
  simp only [marcusBarrier, smul_eq_mul]
  have h4 : 0 < 4 * lam := by positivity
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_lt_div_iff_of_pos_right h4]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq : 0 < (u - v) ^ 2 := by
    have : u - v ≠ 0 := sub_ne_zero.mpr huv
    positivity
  nlinarith [mul_pos (mul_pos ha hb) hsq]

/-- **Hammond, position.** The transition-state position is strictly increasing in `ΔE`. -/
theorem hammond_qTS_strictMono {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun dE => qTS (2 * lam) 0 1 dE) := by
  intro a b hab
  simp only [(bep_qTS_eq hlam _).1]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The energy of the transition state above the product minimum is the reverse barrier
`E_a − ΔE = marcusBarrier λ (−ΔE) = (λ − ΔE)²/(4λ)`. -/
theorem hammond_reverse_barrier {lam : ℝ} (hlam : 0 < lam) (dE : ℝ) :
    G_R (2 * lam) 0 (qTS (2 * lam) 0 1 dE) - G_P (2 * lam) 1 dE 1 = marcusBarrier lam dE - dE ∧
      marcusBarrier lam dE - dE = marcusBarrier lam (-dE) := by
  have hne : lam ≠ 0 := hlam.ne'
  constructor <;> simp only [G_R, G_P, qTS, marcusBarrier] <;> field_simp <;> ring

/-- **Hammond, exothermic.** For `−λ < ΔE < 0` the transition state is early: it lies between the
reactant minimum and the midpoint, and its energy is closer to the reactant's than to the
product's (`E_a < E_a − ΔE`). -/
theorem hammond_exothermic {lam dE : ℝ} (hlam : 0 < lam) (hneg : dE < 0) (hgt : -lam < dE) :
    0 < qTS (2 * lam) 0 1 dE ∧ qTS (2 * lam) 0 1 dE < 1 / 2 ∧
      marcusBarrier lam dE < marcusBarrier lam dE - dE := by
  have h2 : 0 < 2 * lam := by positivity
  rw [(bep_qTS_eq hlam dE).1]
  refine ⟨div_pos (by linarith) h2, ?_, by linarith⟩
  rw [div_lt_iff₀ h2]
  linarith

/-- **Hammond, endothermic.** For `0 < ΔE < λ` the transition state is late: it lies between the
midpoint and the product minimum, and its energy is closer to the product's than to the
reactant's (`E_a − ΔE < E_a`). -/
theorem hammond_endothermic {lam dE : ℝ} (hlam : 0 < lam) (hpos : 0 < dE) (hlt : dE < lam) :
    1 / 2 < qTS (2 * lam) 0 1 dE ∧ qTS (2 * lam) 0 1 dE < 1 ∧
      marcusBarrier lam dE - dE < marcusBarrier lam dE := by
  have h2 : 0 < 2 * lam := by positivity
  rw [(bep_qTS_eq hlam dE).1]
  refine ⟨?_, ?_, by linarith⟩
  · rw [lt_div_iff₀ h2]; linarith
  · rw [div_lt_iff₀ h2]; linarith

/-- **Hammond, limits.** As `ΔE → λ⁻` the transition state merges with the product
(`x‡ → 1`, `E_a − ΔE → 0`); as `ΔE → −λ⁺` it merges with the reactant (`x‡ → 0`, `E_a → 0`). -/
theorem hammond_limits {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun dE => qTS (2 * lam) 0 1 dE) (𝓝[<] lam) (𝓝 1) ∧
      Tendsto (fun dE => marcusBarrier lam dE - dE) (𝓝[<] lam) (𝓝 0) ∧
      Tendsto (fun dE => qTS (2 * lam) 0 1 dE) (𝓝[>] (-lam)) (𝓝 0) ∧
      Tendsto (fun dE => marcusBarrier lam dE) (𝓝[>] (-lam)) (𝓝 0) := by
  have hne : lam ≠ 0 := hlam.ne'
  have hq : Continuous (fun dE => qTS (2 * lam) 0 1 dE) := by
    simp only [qTS]; fun_prop
  have hb : Continuous (fun dE => marcusBarrier lam dE) := by
    simp only [marcusBarrier]; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hq.tendsto lam).mono_left (nhdsWithin_le_nhds (s := Set.Iio lam))
    convert this using 2
    simp only [qTS]; field_simp; ring
  · have hr : Continuous (fun dE => marcusBarrier lam dE - dE) := by
      simp only [marcusBarrier]; fun_prop
    have := (hr.tendsto lam).mono_left (nhdsWithin_le_nhds (s := Set.Iio lam))
    convert this using 2
    simp only [marcusBarrier]; field_simp; ring
  · have := (hq.tendsto (-lam)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-lam)))
    convert this using 2
    simp only [qTS]; field_simp; ring
  · have := (hb.tendsto (-lam)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-lam)))
    convert this using 2
    simp only [marcusBarrier]; ring

end Coelestis.Organic
