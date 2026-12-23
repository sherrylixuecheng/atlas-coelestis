import Coelestis.AMOPhysics.FanoAffineContinuum
import Mathlib

/-!
# AM-55 · Driven continuum absorption from the Friedrichs equations (part of AM-28)

On a finite band the real continuum transition is t times the real
coupling c(u), with discrete transition d. Write B = ∫ c(u) ψ(u) du.
The measured spectral response in this convention is minus the imaginary
part of d A + t B. Eliminate the channels before taking the upper boundary
limit. The normalized absorption is the Fano profile, with half-width Γ
and effective q = (d/t + shift)/Γ. The shift and width may vary with x.
This is a single channel with proportional drive, not a claim of a
constant line parameter for arbitrary optical matrix elements.
-/

set_option autoImplicit false
open Complex Filter
open scoped Topology
namespace Coelestis.AMOPhysics

/-- The field equations give the optical matrix element without assuming
a Breit–Wigner amplitude or a phase condition on its residue. -/
theorem fano_optical_elimination (a b E d t : ℝ) (c : ℝ → ℝ)
    (z A : ℂ) (ψ : ℝ → ℂ) (hz : 0 < z.im)
    (hd : (z - E) * A - (∫ u in a..b, (c u : ℂ) * ψ u) = d)
    (hc : ∀ u : ℝ, (z - (u : ℂ)) * ψ u = (c u : ℂ) * (A + t)) :
    let selfEnergy := ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z - (u : ℂ))
    ((d : ℂ) * A + t * (∫ u in a..b, (c u : ℂ) * ψ u)) * (z - E - selfEnergy) =
      ((d : ℂ) + t * (z - E)) ^ 2 -
      (2 * (d : ℂ) * t + (t : ℂ) ^ 2 * (z - E)) * (z - E - selfEnergy) := by
  let w := z - E
  let S := ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z - (u : ℂ))
  let B := ∫ u in a..b, (c u : ℂ) * ψ u
  let F : ℂ := d + t * w
  let G : ℂ := 2 * (d : ℂ) * t + (t : ℂ) ^ 2 * w
  have hψ (u : ℝ) : ψ u = (c u : ℂ) * (A + t) / (z - (u : ℂ)) := by
    have him : (z - (u : ℂ)).im = z.im := by simp
    have hu : z - (u : ℂ) ≠ 0 := by
      intro hu
      rw [hu, Complex.zero_im] at him
      exact hz.ne' him.symm
    exact (eq_div_iff hu).2 (by simpa only [mul_comm (ψ u)] using hc u)
  have hfactor : B = (A + t) * S := by
    dsimp only [B, S]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [hψ u, Complex.ofReal_pow]
    ring
  change w * A - B = d at hd
  have hdiscrete : w * A = d + B := sub_eq_iff_eq_add.mp hd
  have hshifted : (A + t) * (w - S) = F := by
    calc
      _ = w * A - (A + t) * S + t * w := by ring
      _ = F := by rw [← hfactor, hd]
  have hresponse : (d : ℂ) * A + t * B = F * (A + t) - G := by
    rw [show B = w * A - d by rw [hdiscrete, add_sub_cancel_left]]
    dsimp only [F, G]
    ring
  change ((d : ℂ) * A + t * B) * (w - S) = F ^ 2 - G * (w - S)
  calc
    _ = F * ((A + t) * (w - S)) - G * (w - S) := by rw [hresponse]; ring
    _ = _ := by rw [hshifted, pow_two]

/-- The optical identity at a real energy. -/
theorem fano_optical_normalization (w Δ Γ d t : ℝ) (hΓ : 0 < Γ) (ht : t ≠ 0) :
    let D : ℂ := ((w - Δ : ℝ) : ℂ) + (Γ : ℂ) * I
    let ε := (w - Δ) / Γ
    let q := (d / t + Δ) / Γ;
    -(Complex.im ((((d + t * w : ℝ) : ℂ) ^ 2 / D) - ((2*d*t + t^2*w : ℝ) : ℂ))) /
      (t^2 * Γ) = (q + ε)^2 / (1 + ε^2) := by
  let α := w - Δ
  let D : ℂ := (α : ℂ) + (Γ : ℂ) * I
  let ε := α / Γ
  let q := (d / t + Δ) / Γ
  let p := d + t * w
  change -((((p : ℂ) ^ 2 / D) - ((2 * d * t + t ^ 2 * w : ℝ) : ℂ)).im) /
    (t ^ 2 * Γ) = (q + ε) ^ 2 / (1 + ε ^ 2)
  have hRe : D.re = α := by simp [D]
  have hIm : D.im = Γ := by simp [D]
  have hDensity : Complex.normSq D = α ^ 2 + Γ ^ 2 := by
    rw [Complex.normSq_apply, hRe, hIm, pow_two, pow_two]
  have hAbs :
      -((((p : ℂ) ^ 2 / D) - ((2 * d * t + t ^ 2 * w : ℝ) : ℂ)).im) =
        p ^ 2 * Γ / (α ^ 2 + Γ ^ 2) := by
    rw [← Complex.ofReal_pow, Complex.sub_im, Complex.div_im, hDensity, hIm]
    simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub,
      sub_zero, neg_neg]
  have hScale : p = (t * Γ) * (q + ε) := by
    dsimp only [p, q, ε, α]
    field_simp [ht, hΓ.ne']
    ring
  have hWidth : α ^ 2 + Γ ^ 2 = Γ ^ 2 * (1 + ε ^ 2) := by
    dsimp only [ε]
    field_simp [hΓ.ne']
    ring
  have hn : 1 + ε ^ 2 ≠ 0 := (by positivity : 0 < 1 + ε ^ 2).ne'
  rw [hAbs, hScale, hWidth]
  field_simp [ht, hΓ.ne', hn]

set_option maxHeartbeats 800000 in
/-- Boundary-value theorem for any band with a given self-energy limit. -/
theorem fano_optical_absorption (a b E d t x Δ Γ : ℝ) (c : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (hΓ : 0 < Γ) (ht : t ≠ 0)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hc : ∀ r : ℝ, 0 < r → ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t))
    (hs : Tendsto (fun r : ℝ => ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) /
      ((x : ℂ) + (r : ℂ) * I - u)) (𝓝[>] 0) (𝓝 ((Δ : ℂ) - (Γ : ℂ) * I))) :
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
      (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  let z (r : ℝ) : ℂ := (x : ℂ) + (r : ℂ) * I
  let S (r : ℝ) := ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z r - u)
  let w (r : ℝ) := z r - E
  let D (r : ℝ) := w r - S r
  let w₀ : ℂ := ((x - E : ℝ) : ℂ)
  let D₀ : ℂ := ((x - E - Δ : ℝ) : ℂ) + (Γ : ℂ) * I
  have hD₀ : D₀ ≠ 0 := by
    have him : D₀.im = Γ := by simp [D₀]
    intro hzero
    rw [hzero, Complex.zero_im] at him
    exact hΓ.ne' him.symm
  have hw : Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
    have hCW : Continuous w := by dsimp only [w, z]; fun_prop
    simpa [w, z, w₀] using (hCW.tendsto 0).mono_left nhdsWithin_le_nhds
  have hD : Tendsto D (𝓝[>] 0) (𝓝 D₀) := by
    have hlimit : w₀ - ((Δ : ℂ) - (Γ : ℂ) * I) = D₀ := by
      dsimp only [w₀, D₀]
      push_cast
      ring
    exact hlimit ▸ hw.sub hs
  let p (w : ℂ) : ℂ := d + t * w
  let corr (w : ℂ) : ℂ := 2 * (d : ℂ) * t + (t : ℂ) ^ 2 * w
  let response (r : ℝ) : ℂ := (d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hcorr : Continuous corr := by dsimp only [corr]; fun_prop
  have hresponse : Tendsto response (𝓝[>] 0) (𝓝 (p w₀ ^ 2 / D₀ - corr w₀)) := by
    have hformula : Tendsto (fun r => p (w r) ^ 2 / D r - corr (w r)) (𝓝[>] 0)
        (𝓝 (p w₀ ^ 2 / D₀ - corr w₀)) :=
      ((((hp.tendsto w₀).comp hw).pow 2).div hD hD₀).sub ((hcorr.tendsto w₀).comp hw)
    apply hformula.congr'
    filter_upwards [self_mem_nhdsWithin, hD.eventually_ne hD₀] with r (hr : 0 < r) hrD
    have helim : response r * D r = p (w r) ^ 2 - corr (w r) * D r :=
      fano_optical_elimination a b E d t c (z r) (A r) (ψ r)
        (by simpa [z] using hr) (hd r hr) (hc r hr)
    have hquotient : response r + corr (w r) = p (w r) ^ 2 / D r := by
      apply (eq_div_iff hrD).2
      rw [add_mul, helim, sub_add_cancel]
    exact (eq_sub_of_add_eq hquotient).symm
  have him := ((Complex.continuous_im.tendsto _).comp hresponse).neg.div_const (t ^ 2 * Γ)
  have hnorm :
      -(p w₀ ^ 2 / D₀ - corr w₀).im / (t ^ 2 * Γ) =
        ((d / t + Δ) / Γ + (x - E - Δ) / Γ) ^ 2 / (1 + ((x - E - Δ) / Γ) ^ 2) := by
    simpa only [p, corr, w₀, D₀, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using fano_optical_normalization (x - E) Δ Γ d t hΓ ht
  rw [hnorm] at him
  exact him

/-- For affine coupling density the shift and width follow from the band
integral itself. Nonnegativity on the band follows from the real coupling. -/
theorem fano_affine_optical_profile (a b m k E d t x : ℝ) (c : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hg : 0 < m*x+k) (ht : t ≠ 0)
    (hband : ∀ u ∈ Set.Icc a b, c u ^ 2 = m*u+k)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hc : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t)) :
    let Δ := fanoFlatShift a b (m*x+k) x - m * (b-a)
    let Γ := Real.pi * (m*x+k)
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
      (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  let z (r : ℝ) : ℂ := (x : ℂ) + (r : ℂ) * I
  have hSame (r : ℝ) : (∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z r - u)) =
      fanoAffineSelfEnergy a b m k (z r) := by
    unfold fanoAffineSelfEnergy
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    exact congrArg (fun ρ : ℝ => (ρ : ℂ) / (z r - u))
      (hband u (Set.uIcc_of_le (ha.trans hb).le ▸ hu))
  have hBoundary :
      Tendsto (fun r : ℝ => ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z r - u))
        (𝓝[>] 0)
        (𝓝 ((↑(fanoFlatShift a b (m * x + k) x - m * (b - a)) : ℂ) -
          (↑(Real.pi * (m * x + k)) : ℂ) * I)) := by
    simp_rw [hSame]
    simpa only [z, Complex.ofReal_sub] using fano_affine_self_energy_boundary a b m k x ha hb
  exact fano_optical_absorption a b E d t x
    (fanoFlatShift a b (m * x + k) x - m * (b - a)) (Real.pi * (m * x + k))
    c A ψ (mul_pos Real.pi_pos hg) ht hd hc hBoundary

end Coelestis.AMOPhysics
