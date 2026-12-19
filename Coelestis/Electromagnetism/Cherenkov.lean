import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# EL-21 · Cherenkov radiation: emission threshold and cone angle (Huygens construction) (proof)

**Theory.** A point charge `q` moving uniformly with speed `v` along the `z` axis through a
homogeneous, isotropic, nonmagnetic, lossless medium of refractive index `n` (at the frequency
considered) emits Cherenkov radiation only if `v n > c`. In Huygens' picture the disturbance emitted
when the charge was at `z = v s` spreads as a spherical wavelet with phase speed `c/n`; it reaches the
point with axial coordinate `z` and distance `ρ` from the axis at the *arrival time*

  `T(s) = s + n √((z − v s)² + ρ²) / c`.

Wavelets reinforce (common envelope, stationary phase) at an emission time where `T'(s) = 0`, i.e.
`1 − (n v / c) cos θ = 0`, where `θ` is the angle between the velocity and the direction from the
emission point to the observation point. Hence

* `T'(s) = 1 − n v cos θ(s) / c`;
* off the axis a stationary emission time exists **iff** `n v > c` (Cherenkov threshold); for
  `n v ≤ c` the arrival time is strictly increasing in `s` (no envelope, no Cherenkov front);
* at every stationary emission time `cos θ = c / (n v)` (Cherenkov cone angle);
* for `n v > c` the first arrival time at `(z, ρ)` is `z/v + |ρ| √(n²v²/c² − 1) / v`, attained at a
  stationary emission time, so the wavefront at time `t` is the cone `v t − z = |ρ| √(n²v²/c² − 1)`
  with apex at the charge and half-angle `α` given by `sin α = c / (n v)` (so `α = π/2 − θ`).

For the Frank–Tamm spectral factor `F = (q² μ ω / 4π)(1 − c²/(v² n²))` only algebraic properties
are proved, not its derivation. In SI units `μ` is the absolute permeability; in this nonmagnetic
setting `μ = μ₀`, and `q² μ₀ ω/(4π)` has units J·s/m, as required for energy per path length per
angular frequency. The physical spectrum uses `F` only where `n v > c` and is zero at or below
threshold; `frankTamm` is the raw factor, which is negative below threshold. The factor is positive iff
`n v > c` (for `q ≠ 0`, `μ, ω, v, n, c > 0`) and equals `(q² μ ω / 4π) sin² θ` with
`θ = arccos(c/(n v))` above threshold. With `q = e`, `μ = μ₀`, `μ₀ ε₀ c² = 1` and
`α_fs = e²/(4π ε₀ ħ c)`, above threshold the photon number per unit length and angular frequency
`(dW/dx dω)/(ħ ω)` is `(α_fs / c)(1 − c²/(v² n²))`.

**Setting.** SI units; `z` and `ρ` are lengths, `s` and `t` are times, `c` and `v` are speeds, and `n`
is dimensionless. By axial symmetry the observation point is described by its axial coordinate `z`
and its signed transverse distance `ρ` (off-axis means `ρ ≠ 0`); `c > 0`, `n > 0`, `v > 0` are explicit
hypotheses. The index `n` is that at one fixed frequency (dispersion enters only through which
frequencies satisfy `n(ω) v > c`). The whole infinite straight trajectory is used in the Huygens
model. The first-arrival time is the minimum for these phase-speed wavelets, not a claim about the
signal front in a dispersive medium.

**Proof sketch.** Chain rule for `√`; `|z − v s| < R(s)` off axis gives `T' > 0` when `n v ≤ c`; for
`n v > c` the explicit point `z − v s = |ρ| / γ`, `γ = √(n²v²/c² − 1)`, is stationary; the lower bound is
Cauchy–Schwarz `w + |ρ| γ ≤ √(w² + ρ²) √(1 + γ²)`.

**Not covered.** The derivation of the Frank–Tamm formula itself (separate entry EL-45): the Fourier-space field of a
uniformly moving charge in a dispersive medium, the radiation condition, the large-distance (Hankel)
asymptotics or the Plemelj prescription of the transverse-momentum integral, and the energy flux
through a cylinder around the path. Also not covered: the link to the Liénard–Wiechert potentials of
EL-14 (stated there only for subluminal motion in vacuum), polarization of the emitted field,
absorption, magnetic media, finite path length and transition radiation.

Catalogue id EL-21; the Frank–Tamm derivation is the separate todo entry EL-45.
-/

namespace Coelestis.Electromagnetism

open Real

/-- Arrival time at the point (axial coordinate `z`, transverse distance `ρ`) of the wavelet emitted,
with phase speed `c / n`, when the charge moving at speed `v` along the axis was at `z = v s`. -/
noncomputable def cherenkovArrival (c n v z ρ s : ℝ) : ℝ :=
  s + n * √((z - v * s) ^ 2 + ρ ^ 2) / c

/-- Frank–Tamm algebraic spectral factor `(q² μ ω / 4π)(1 − c² / (v² n²))`. In SI units `μ` is the
absolute permeability (`μ₀` in the nonmagnetic setting). The physical spectrum uses this factor only
above threshold and is zero otherwise; only algebraic properties of this raw factor are proved here. -/
noncomputable def frankTamm (q μ ω v c n : ℝ) : ℝ :=
  q ^ 2 * μ * ω / (4 * π) * (1 - c ^ 2 / (v ^ 2 * n ^ 2))

private lemma dist_pos_of_ne {w ρ : ℝ} (hρ : ρ ≠ 0) : 0 < w ^ 2 + ρ ^ 2 := by
  positivity

private lemma abs_lt_sqrt_of_ne (w : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : |w| < √(w ^ 2 + ρ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := pow_pos (abs_pos.mpr hρ) 2; rw [sq_abs] at this; linarith)

/-- Derivative of the arrival time: `T'(s) = 1 − n v cos θ / c` with `cos θ = (z − v s)/R(s)`. -/
theorem cherenkovArrival_hasDerivAt {c n v z ρ : ℝ} (s : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (cherenkovArrival c n v z ρ)
      (1 - n * v * ((z - v * s) / √((z - v * s) ^ 2 + ρ ^ 2)) / c) s := by
  have hpos := dist_pos_of_ne (w := z - v * s) hρ
  have hin : HasDerivAt (fun u => (z - v * u) ^ 2 + ρ ^ 2) (2 * (z - v * s) * (-v)) s := by
    have h1 : HasDerivAt (fun u => z - v * u) (-v) s := by
      simpa using (hasDerivAt_id s |>.const_mul v).const_sub z
    simpa using (h1.pow 2).add_const (ρ ^ 2)
  have hsq := hin.sqrt hpos.ne'
  have h := (hasDerivAt_id s).add ((hsq.const_mul n).div_const c)
  have hR : √((z - v * s) ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hderiv : (1 : ℝ) + n * (2 * (z - v * s) * -v / (2 * √((z - v * s) ^ 2 + ρ ^ 2))) / c
      = 1 - n * v * ((z - v * s) / √((z - v * s) ^ 2 + ρ ^ 2)) / c := by
    field_simp
    ring
  rw [← hderiv]
  exact h

/-- Below or at threshold (`n v ≤ c`) the arrival time at an off-axis point is strictly increasing in
the emission time: wavelets have no common envelope. -/
theorem cherenkovArrival_strictMono {c n v z ρ : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hsub : n * v ≤ c) : StrictMono (cherenkovArrival c n v z ρ) := by
  apply strictMono_of_hasDerivAt_pos (fun s => cherenkovArrival_hasDerivAt s hρ)
  intro s
  set R := √((z - v * s) ^ 2 + ρ ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (dist_pos_of_ne hρ)
  have hlt : z - v * s < R := lt_of_le_of_lt (le_abs_self _) (abs_lt_sqrt_of_ne _ hρ)
  have hcos : (z - v * s) / R < 1 := (div_lt_one hR).mpr hlt
  have hnv : 0 < n * v := mul_pos hn hv
  have : n * v * ((z - v * s) / R) < c := by
    calc n * v * ((z - v * s) / R) < n * v * 1 := mul_lt_mul_of_pos_left hcos hnv
      _ ≤ c := by simpa using hsub
  have : n * v * ((z - v * s) / R) / c < 1 := (div_lt_one hc).mpr this
  linarith

/-- Cherenkov cone angle: at a stationary emission time, `cos θ = c / (n v)`. -/
theorem cherenkov_cone_angle {c n v z ρ s : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hstat : HasDerivAt (cherenkovArrival c n v z ρ) 0 s) :
    (z - v * s) / √((z - v * s) ^ 2 + ρ ^ 2) = c / (n * v) := by
  have h := (cherenkovArrival_hasDerivAt (c := c) (n := n) (v := v) (z := z) s hρ).unique hstat
  have hnv : n * v ≠ 0 := (mul_pos hn hv).ne'
  field_simp at h ⊢
  linarith

/-- Cherenkov threshold: off the axis, a stationary emission time (common wavelet envelope) exists iff
`n v > c`. -/
theorem cherenkov_threshold {c n v z ρ : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) :
    (∃ s, HasDerivAt (cherenkovArrival c n v z ρ) 0 s) ↔ c < n * v := by
  constructor
  · rintro ⟨s, hs⟩
    by_contra hle
    push Not at hle
    have hd := (cherenkovArrival_hasDerivAt (c := c) (n := n) (v := v) (z := z) s hρ).unique hs
    set R := √((z - v * s) ^ 2 + ρ ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (dist_pos_of_ne hρ)
    have hlt : z - v * s < R := lt_of_le_of_lt (le_abs_self _) (abs_lt_sqrt_of_ne _ hρ)
    have hcos : (z - v * s) / R < 1 := (div_lt_one hR).mpr hlt
    have hnv : 0 < n * v := mul_pos hn hv
    have h1 : n * v * ((z - v * s) / R) < c :=
      calc n * v * ((z - v * s) / R) < n * v * 1 := mul_lt_mul_of_pos_left hcos hnv
        _ ≤ c := by simpa using hle
    have : n * v * ((z - v * s) / R) / c < 1 := (div_lt_one hc).mpr h1
    linarith
  · intro hsup
    set β := n * v / c with hβ
    have hβ1 : 1 < β := (one_lt_div hc).mpr hsup
    set γ := √(β ^ 2 - 1) with hγ
    have hγpos : 0 < γ := Real.sqrt_pos.mpr (by nlinarith)
    have hγsq : γ ^ 2 = β ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    -- emission point with `z − v s = |ρ| / γ`
    refine ⟨(z - |ρ| / γ) / v, ?_⟩
    have hw : z - v * ((z - |ρ| / γ) / v) = |ρ| / γ := by field_simp; ring
    have hd := cherenkovArrival_hasDerivAt (c := c) (n := n) (v := v) (z := z)
      ((z - |ρ| / γ) / v) hρ
    rw [hw] at hd
    convert hd using 1
    have hρa : 0 < |ρ| := abs_pos.mpr hρ
    have hRval : √((|ρ| / γ) ^ 2 + ρ ^ 2) = |ρ| * β / γ := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      have : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      field_simp
      rw [this]; nlinarith [hγsq]
    rw [hRval]
    have hβpos : 0 < β := by linarith
    field_simp
    rw [hβ]
    field_simp
    norm_num

private lemma cs_bound {w a γ : ℝ} :
    w + a * γ ≤ √(1 + γ ^ 2) * √(w ^ 2 + a ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (w * γ - a)]

/-- First arrival (Huygens envelope): above threshold the least arrival time at an off-axis point is
`z / v + |ρ| √(n²v²/c² − 1) / v`. -/
theorem cherenkov_firstArrival {c n v z ρ : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hsup : c < n * v) :
    IsLeast (Set.range (cherenkovArrival c n v z ρ))
      (z / v + |ρ| * √((n * v / c) ^ 2 - 1) / v) := by
  set β := n * v / c with hβ
  have hβ1 : 1 < β := (one_lt_div hc).mpr hsup
  set γ := √(β ^ 2 - 1) with hγ
  have hγpos : 0 < γ := Real.sqrt_pos.mpr (by nlinarith)
  have hγsq : γ ^ 2 = β ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hβeq : √(1 + γ ^ 2) = β := by
    rw [hγsq, show 1 + (β ^ 2 - 1) = β ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hρa : 0 < |ρ| := abs_pos.mpr hρ
  have hnc : n / c = β / v := by rw [hβ]; field_simp
  have hform : ∀ s, cherenkovArrival c n v z ρ s
      = s + β * √((z - v * s) ^ 2 + ρ ^ 2) / v := by
    intro s; unfold cherenkovArrival
    rw [mul_div_right_comm, hnc]; ring
  constructor
  · refine ⟨(z - |ρ| / γ) / v, ?_⟩
    rw [hform]
    have hw : z - v * ((z - |ρ| / γ) / v) = |ρ| / γ := by field_simp; ring
    rw [hw]
    have hRval : √((|ρ| / γ) ^ 2 + ρ ^ 2) = |ρ| * β / γ := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      have : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      field_simp
      rw [this]; nlinarith [hγsq]
    rw [hRval]
    field_simp
    nlinarith [hγsq]
  · rintro _ ⟨s, rfl⟩
    rw [hform]
    have hcs := cs_bound (w := z - v * s) (a := |ρ|) (γ := γ)
    rw [hβeq, sq_abs] at hcs
    have : z + |ρ| * γ ≤ v * s + β * √((z - v * s) ^ 2 + ρ ^ 2) := by linarith
    have e1 : z / v + |ρ| * γ / v = (z + |ρ| * γ) / v := by ring
    have e2 : s + β * √((z - v * s) ^ 2 + ρ ^ 2) / v
        = (v * s + β * √((z - v * s) ^ 2 + ρ ^ 2)) / v := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right this hv.le

/-- For a point on the wavefront `v t − z = |ρ| √(n²v²/c² − 1)`, the acute trailing-cone half-angle
`α := arcsin (|ρ| / √((v t − z)² + ρ²))`, measured from the backward track axis, satisfies
`sin α = c / (n v)`. -/
theorem cherenkov_cone_halfAngle {c n v z ρ t : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hsup : c < n * v)
    (hfront : v * t - z = |ρ| * √((n * v / c) ^ 2 - 1)) :
    Real.sin (Real.arcsin (|ρ| / √((v * t - z) ^ 2 + ρ ^ 2))) = c / (n * v) := by
  set β := n * v / c with hβ
  have hβ1 : 1 < β := (one_lt_div hc).mpr hsup
  have hγsq : √(β ^ 2 - 1) ^ 2 = β ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hρa : 0 < |ρ| := abs_pos.mpr hρ
  have hR : √((v * t - z) ^ 2 + ρ ^ 2) = |ρ| * β := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), hfront]
    have : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
    rw [this]; nlinarith [hγsq]
  have hratio : |ρ| / √((v * t - z) ^ 2 + ρ ^ 2) = c / (n * v) := by
    rw [hR, hβ]
    field_simp
  have hx0 : -1 ≤ c / (n * v) := by
    have : 0 ≤ c / (n * v) := by positivity
    linarith
  have hx1 : c / (n * v) ≤ 1 := (div_le_one (by positivity)).mpr hsup.le
  rw [hratio]
  exact Real.sin_arcsin hx0 hx1

/-- The Frank–Tamm expression is positive iff `n v > c` (for `q ≠ 0` and positive `μ, ω, v, n, c`). -/
theorem frankTamm_pos_iff {q μ ω v c n : ℝ} (hq : q ≠ 0) (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v)
    (hc : 0 < c) (hn : 0 < n) : 0 < frankTamm q μ ω v c n ↔ c < n * v := by
  unfold frankTamm
  have hpre : 0 < q ^ 2 * μ * ω / (4 * π) := by
    have hq2 := pow_pos (abs_pos.mpr hq) 2
    rw [sq_abs] at hq2
    exact div_pos (mul_pos (mul_pos hq2 hμ) hω) (by positivity)
  rw [mul_pos_iff_of_pos_left hpre, sub_pos, div_lt_one (mul_pos (pow_pos hv 2) (pow_pos hn 2)),
    ← mul_pow, pow_lt_pow_iff_left₀ hc.le (mul_pos hv hn).le two_ne_zero, mul_comm]

/-- Above threshold the Frank–Tamm expression is `(q² μ ω / 4π) sin² θ` with `cos θ = c / (n v)`. -/
theorem frankTamm_eq_sin_sq {q μ ω v c n : ℝ} (hv : 0 < v) (hc : 0 < c) (hn : 0 < n)
    (hsup : c < n * v) :
    frankTamm q μ ω v c n = q ^ 2 * μ * ω / (4 * π) * Real.sin (Real.arccos (c / (n * v))) ^ 2 := by
  have hx0 : 0 ≤ c / (n * v) := by positivity
  have hx1 : c / (n * v) ≤ 1 := (div_le_one (by positivity)).mpr hsup.le
  unfold frankTamm
  rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
  congr 1
  field_simp

/-- Above threshold, photon number per unit length and angular frequency for `q = e`, `μ = μ₀` with
`μ₀ ε₀ c² = 1`: `(dW/dx dω)/(ħ ω) = (α_fs / c)(1 − c²/(v² n²))`,
`α_fs = e² / (4π ε₀ ħ c)`. -/
theorem frankTamm_photonNumber {e μ₀ ε₀ ħ ω v c n : ℝ} (hε : 0 < ε₀) (hħ : 0 < ħ) (hω : 0 < ω)
    (hc : 0 < c) (hv : 0 < v) (hn : 0 < n) (hsup : c < n * v)
    (hvac : μ₀ * ε₀ * c ^ 2 = 1) :
    frankTamm e μ₀ ω v c n / (ħ * ω)
      = e ^ 2 / (4 * π * ε₀ * ħ * c) / c * (1 - c ^ 2 / (v ^ 2 * n ^ 2)) := by
  have hμ : μ₀ = 1 / (ε₀ * c ^ 2) := by field_simp; linarith
  unfold frankTamm
  rw [hμ]
  field_simp

end Coelestis.Electromagnetism
