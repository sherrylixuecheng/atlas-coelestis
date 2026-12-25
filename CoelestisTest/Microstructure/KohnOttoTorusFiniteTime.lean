import Coelestis.Microstructure.KohnOttoTorusFiniteTime
import CoelestisTest.Microstructure.KohnOttoTorusCoarsening

/-!
# Tests for MK-15 · Kohn–Otto coarsening for Cahn–Hilliard solutions on `[0, T]`

The module defines no new objects, so the known answers check the scalar ODE lemma and the
finite-time dissipation identity on explicit data.

* Known answer: the constant state `c` on `[0, T]` has energy `(1 - c²)²/2` and the finite-time
  dissipation identity gives the derivative `-‖0‖²_{Ḣ⁻¹} = 0` within `[0, T]`.
* Non-vacuity of the finite-time hypotheses, with a field that is a Cahn–Hilliard solution on
  `[0, T]` only: `u(s, y) = c + max 0 (s - T)`. It is constant on `[0, T]`, so every hypothesis
  of `chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc`, `chTorus_mean_conserved_Icc` and
  `torusHMinusOneNorm_slope_tendsto_Icc` holds with `∂ₜu = 0`, `μ = 2c³ - 2c`; for `s > T` it
  grows linearly, so `∂ₜu = 1 ≠ Δμ = 0` there and the all-time hypotheses fail.
* Non-vacuity of `kohnOtto_time_integral_sq_Icc` on the explicit history `E = 1`, `L = 1`,
  `e = l = 0` over `T = 128/3` (one-sided derivatives at both endpoints), with the known value
  `∫₀ᵀ 1 = T`.
* End to end for `chTorus_coarsening_Icc`: the public witness `u0` of
  `CoelestisTest.Microstructure.KohnOttoTorusCoarsening` (`ε = 10⁻⁴`, zero mean, `E ≤ 1/48`),
  held fixed on `[0, T]`, over the shortest admissible window.

The Cahn–Hilliard headline theorems `chTorus_coarsening_cahnHilliard_Icc` and
`chTorus_coarsening_cahnHilliard_mean_Icc` are not instantiated: they need a nonconstant
Cahn–Hilliard solution with small energy, and no existence theory is formalized. A constant state
has `E = (1 - c²)²/2`, above the smallness thresholds unless `c² ≈ 1`, where the mean condition
fails.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology
open Coelestis.Microstructure

noncomputable section

namespace CoelestisTest.Microstructure.KohnOttoTorusFiniteTime

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A field that is a (constant) Cahn–Hilliard solution on `[0, T]` and leaves it afterwards. -/
def uF (T c : ℝ) (s : ℝ) (_y : UnitAddTorus (Fin 2)) : ℝ := c + max 0 (s - T)

theorem uF_eq {T c s : ℝ} (hs : s ∈ Icc 0 T) (y : UnitAddTorus (Fin 2)) : uF T c s y = c := by
  simp [uF, max_eq_left (sub_nonpos.2 hs.2)]

theorem uF_continuousOn (T c : ℝ) :
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 2) => uF T c p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hc : Continuous (fun p : ℝ × UnitAddTorus (Fin 2) => c + max 0 (p.1 - T)) := by fun_prop
  exact hc.continuousOn

theorem uF_time (T c : ℝ) :
    ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => uF T c s y)
      ((fun (_ : ℝ) (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) t y) (Icc 0 T) t :=
  fun t ht y => (hasDerivWithinAt_const t (Icc 0 T) c).congr (fun _s hs => uF_eq hs y) (uF_eq ht y)

theorem uF_grad (T c t : ℝ) (j : Fin 2) : TorusPartial (uF T c t) (fun _ => 0) j := by
  intro y
  simp only [uF]
  exact hasDerivAt_const _ _

/-- The finite-time solution `uF` leaves the equation after `T`: its right time derivative at
`T` is `1`, not `Δμ = 0`. -/
example (T c : ℝ) (y : UnitAddTorus (Fin 2)) :
    HasDerivWithinAt (fun s => uF T c s y) 1 (Ici T) T := by
  have h := ((hasDerivAt_id T).sub_const T).const_add c
  refine (h.hasDerivWithinAt.congr (fun s hs => ?_) ?_)
  · simp [uF, max_eq_right (sub_nonneg.2 (mem_Ici.1 hs))]
  · simp [uF]

/-- Known answer: the energy of the constant state `c` is `(1 - c²)²/2`. -/
example (ε T c s : ℝ) (hs : s ∈ Icc 0 T) :
    chTorusEnergy ε (uF T c s) (fun _ _ => 0) = (1 - c ^ 2) ^ 2 / 2 := by
  have e : uF T c s = fun _ => c := funext fun y => uF_eq hs y
  rw [e]
  simp [chTorusEnergy]

/-- Non-vacuity of `chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc` with the finite-time
solution `uF`; the derivative within `[0, T]` is `-‖0‖² = 0`, also at the endpoints. -/
example (ε T c t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => chTorusEnergy ε (uF T c s) ((fun _ _ _ => 0) s))
      (-torusHMinusOneNorm ((fun (_ : ℝ) (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) t) ^ 2)
      (Icc 0 T) t :=
  chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc ε T (uF T c) (fun _ _ => 0)
    (fun _ _ => 2 * c ^ 3 - 2 * c)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (uF_continuousOn T c) continuousOn_const continuousOn_const
    (fun _ _ => continuous_const) (fun _ _ => continuous_const) (fun _ _ => continuous_const)
    (fun _ _ => continuous_const) (uF_time T c)
    (fun t _ j => uF_grad T c t j)
    (fun _ _ _ _ => hasDerivAt_const _ _) (fun _ _ _ _ => hasDerivAt_const _ _)
    (fun _ _ _ _ => hasDerivAt_const _ _)
    (fun t ht y => by rw [uF_eq ht]; simp) (fun _ _ _ => by simp) ht

/-- Non-vacuity of `chTorus_mean_conserved_Icc` with the finite-time solution `uF`. -/
example (T c t : ℝ) (ht : t ∈ Icc 0 T) : ∫ y, uF T c t y = ∫ y, uF T c 0 y :=
  chTorus_mean_conserved_Icc T (uF T c) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (uF_continuousOn T c) continuousOn_const (fun _ _ => continuous_const)
    (fun _ _ => continuous_const) (uF_time T c) (fun _ _ _ _ => hasDerivAt_const _ _)
    (fun _ _ _ => by simp) ht

/-- Non-vacuity of `torusHMinusOneNorm_slope_tendsto_Icc` with the finite-time solution `uF`. -/
example (T c t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => torusHMinusOneNorm (fun y => (uF T c s y - uF T c t y) / (s - t) -
      (fun (_ : ℝ) (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) t y)) (𝓝[Icc 0 T \ {t}] t) (𝓝 0) :=
  torusHMinusOneNorm_slope_tendsto_Icc T (uF T c) (fun _ _ => 0) ht (uF_continuousOn T c)
    continuousOn_const (uF_time T c)

/-- Non-vacuity of `kohnOtto_time_integral_sq_Icc`: the history `E = L = 1`, `e = l = 0` on
`[0, 128/3]`, with derivatives within the interval (one-sided at both ends). -/
example : 3 * (128 / 3 : ℝ) / 128 ≤ (∫ _t in (0 : ℝ)..(128 / 3), (fun _ => (1 : ℝ)) _t ^ 2) ^ 3 :=
  kohnOtto_time_integral_sq_Icc (by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun t _ => hasDerivWithinAt_const t _ _) (fun t _ => hasDerivWithinAt_const t _ _)
    (by norm_num)

/-- Known value of the bound in the previous example: `3T/128 = 1` and `∫₀ᵀ 1 = T = 128/3`. -/
example : 3 * (128 / 3 : ℝ) / 128 = 1 ∧ ∫ _t in (0 : ℝ)..(128 / 3), (1 : ℝ) ^ 2 = 128 / 3 := by
  constructor
  · norm_num
  · simp

open CoelestisTest.Microstructure.KohnOttoTorusCoarsening in
/-- Non-vacuity of `chTorus_coarsening_Icc` end to end, with the public witness `u0` held fixed
on `[0, T]` (derivatives within `[0, T]`), over the shortest admissible window. -/
example :
    let κ : ℝ := ε0 / (84 * (Fintype.card (Fin 1) : ℝ) ^ 2)
    let T : ℝ := 128 * torusHMinusOneNorm u0 ^ 3 / (3 * κ)
    3 * κ ^ 4 * T / 128 ≤ (∫ _t in (0 : ℝ)..T, chTorusEnergy ε0 u0 γ0 ^ 2) ^ 3 := by
  intro κ T
  have hκ : 0 < κ := by simp only [κ, ε0]; norm_num
  have hT : 0 ≤ T := by
    have : 0 ≤ torusHMinusOneNorm u0 := by unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _
    simp only [T]; positivity
  exact chTorus_coarsening_Icc (by norm_num [ε0]) hT (fun _ => u0) (fun _ => γ0) (fun _ => 0)
    (fun _ => 0) (fun _ _ => u0_continuous) (fun _ _ => γ0_continuous) (fun _ _ => u0_grad)
    (fun _ _ => u0_mean) (fun t _ => hasDerivWithinAt_const t _ _)
    (fun t _ => hasDerivWithinAt_const t _ _) (fun _ _ => by norm_num) u0_energy
    (by
      show 128 * torusHMinusOneNorm u0 ^ 3 ≤ 3 * κ * T
      rw [show 3 * κ * T = 128 * torusHMinusOneNorm u0 ^ 3 by simp only [T]; field_simp])

end CoelestisTest.Microstructure.KohnOttoTorusFiniteTime
