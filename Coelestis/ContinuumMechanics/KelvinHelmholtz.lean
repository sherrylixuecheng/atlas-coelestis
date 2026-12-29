import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

open Filter
open scoped Topology

/-!
# Kelvin–Helmholtz vortex-sheet dispersion (FL-19)

For two uniform horizontal streams in unbounded half-spaces with positive
densities, no gravity and no surface tension, use a single Fourier mode with
spatial dependence exp(ikx), time dependence exp(λt) and unit interface amplitude.
The decaying harmonic potentials below and above have normal derivatives k a and
-k b at the interface. The kinematic condition in each stream equates this to
λ + ikU. Linear Bernoulli requires equality of the density-weighted advective
derivatives of the two potentials. Elimination gives the complex dispersion
relation and completing its square identifies the growth term.
-/

namespace Coelestis.ContinuumMechanics

/-- Exact equivalence between the modal interface equations and the dispersion relation. -/
theorem kelvin_helmholtz_dispersion_iff {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    (hk : 0 < k) :
    (∃ a b : ℂ,
      (k : ℂ) * a = lam + Complex.I * (k * Ul : ℝ) ∧
      -(k : ℂ) * b = lam + Complex.I * (k * Uu : ℝ) ∧
      (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) * a =
        (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) * b) ↔
    (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    linear_combination (k : ℂ) * hp -
      (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) * ha -
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) * hb
  · intro h
    refine ⟨(lam + Complex.I * (k * Ul : ℝ)) / k,
      -(lam + Complex.I * (k * Uu : ℝ)) / k, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · field_simp
      linear_combination h

/-- In the density-weighted moving frame, the squared growth exponent is real,
positive for unequal stream velocities when both densities and the wavenumber are positive. -/
theorem kelvin_helmholtz_dispersion_completed_square {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    (hl : 0 < ρl) (hu : 0 < ρu) :
    ((ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0) ↔
    (lam + Complex.I * (k * ((ρl * Ul + ρu * Uu) / (ρl + ρu)) : ℝ)) ^ 2 =
      ((ρl * ρu * (k * (Ul - Uu)) ^ 2 / (ρl + ρu) ^ 2 : ℝ) : ℂ) := by
  have hsum : (ρl : ℂ) + (ρu : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos hl hu).ne'
  let L := (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
    (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2
  let M := lam + Complex.I * (k * ((ρl * Ul + ρu * Uu) / (ρl + ρu)) : ℝ)
  let R : ℂ := (ρl * ρu * (k * (Ul - Uu)) ^ 2 / (ρl + ρu) ^ 2 : ℝ)
  have hidentity : ((ρl : ℂ) + (ρu : ℂ)) * (M ^ 2 - R) = L := by
    dsimp [L, M, R]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  change L = 0 ↔ M ^ 2 = R
  rw [← hidentity, mul_eq_zero]
  simp [hsum, sub_eq_zero]


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Normal-mode derivation of the interface equations (FL-19.3, FL-19.4)

Each half-space carries a perturbation potential of normal-mode form
`φ(x, z, t) = f(z) · exp(i k x + λ t)` and the interface displacement is
`η(x, t) = exp(i k x + λ t)`. Laplace's equation in the open half-spaces turns into
`f'' = k² f`; boundedness away from the interface leaves only the decaying
solutions `a e^{k z}` below and `b e^{-k z}` above. The linearized kinematic
condition `∂_z φ = ∂_t η + U ∂_x η` and continuity of the linearized pressure
`-ρ (∂_t φ + U ∂_x φ + g η)` at `z = 0` then give the modal equations used above.
The profiles are assumed twice differentiable up to the interface.
Written by Claude Opus 5.5 medium.
-/

private lemma mode_hasDerivAt_x (k : ℝ) (lam : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * k * y + lam * t))
      (Complex.I * k * Complex.exp (Complex.I * k * x + lam * t)) x := by
  have h := (((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * k)).add_const
    (lam * t)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

private lemma mode_hasDerivAt_t (k : ℝ) (lam : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * x + lam * s))
      (lam * Complex.exp (Complex.I * k * x + lam * t)) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul lam).const_add
    (Complex.I * k * x)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

private lemma real_exp_hasDerivAt (c z : ℝ) :
    HasDerivAt (fun w : ℝ => Complex.exp (c * w)) (c * Complex.exp (c * z)) z := by
  have h := ((hasDerivAt_id (z : ℂ)).const_mul (c : ℂ)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

/-- Laplace's equation for a normal mode reduces to the profile equation `f'' = k² f`. -/
private lemma mode_laplace_ode {k : ℝ} {lam : ℂ} {f f' f'' : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ∀ z ∈ s, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ s, HasDerivAt f' (f'' z) z) {x t z : ℝ} (hz : z ∈ s)
    (hlap : deriv (fun y : ℝ => deriv (fun y' : ℝ =>
        f z * Complex.exp (Complex.I * k * y' + lam * t)) y) x +
      deriv (fun w => deriv (fun w' =>
        f w' * Complex.exp (Complex.I * k * x + lam * t)) w) z = 0) :
    f'' z = (k : ℂ) ^ 2 * f z := by
  set E := Complex.exp (Complex.I * k * x + lam * t) with hE
  have hx1 : (fun y : ℝ => deriv (fun y' : ℝ =>
      f z * Complex.exp (Complex.I * k * y' + lam * t)) y) =
      fun y : ℝ => f z * (Complex.I * k * Complex.exp (Complex.I * k * y + lam * t)) := by
    funext y
    exact ((mode_hasDerivAt_x k lam y t).const_mul (f z)).deriv
  have hx2 : deriv (fun y : ℝ => f z * (Complex.I * k *
      Complex.exp (Complex.I * k * y + lam * t))) x =
      f z * (Complex.I * k * (Complex.I * k * E)) :=
    (((mode_hasDerivAt_x k lam x t).const_mul (Complex.I * k)).const_mul (f z)).deriv
  have hz1 : (fun w => deriv (fun w' => f w' * E) w) =ᶠ[nhds z] fun w => f' w * E := by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact ((hf w hw).mul_const E).deriv
  have hz2 : deriv (fun w => deriv (fun w' => f w' * E) w) z = f'' z * E := by
    rw [hz1.deriv_eq]
    exact ((hf' z hz).mul_const E).deriv
  rw [hx1, hx2, hz2] at hlap
  have hprod : (f'' z - (k : ℂ) ^ 2 * f z) * E = 0 := by
    linear_combination hlap - (k : ℂ) ^ 2 * f z * E * Complex.I_sq
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  have := (mul_eq_zero.mp hprod).resolve_right hEne
  linear_combination this

/-- A profile with `f'' = k² f` on the open lower half-line that stays bounded there is
a multiple of `e^{k z}`; in particular `f'(0) = k f(0)`. -/
private lemma profile_decay_lower {k : ℝ} (hk : 0 < k) {f f' f'' : ℝ → ℂ}
    (hf : ∀ z ≤ 0, HasDerivAt f (f' z) z) (hf' : ∀ z ≤ 0, HasDerivAt f' (f'' z) z)
    (hode : ∀ z < 0, f'' z = (k : ℂ) ^ 2 * f z) (hbdd : ∃ C, ∀ z ≤ 0, ‖f z‖ ≤ C) :
    (∀ z ≤ 0, f z = f 0 * Complex.exp (k * z)) ∧ f' 0 = k * f 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  let g : ℝ → ℂ := fun z => (f' z - k * f z) * Complex.exp (k * z)
  let h : ℝ → ℂ := fun z => (f' z + k * f z) * Complex.exp ((-k : ℝ) * z)
  have hg' : ∀ z < 0, HasDerivAt g 0 z := by
    intro z hz
    have := ((hf' z hz.le).sub ((hf z hz.le).const_mul (k : ℂ))).mul
      (real_exp_hasDerivAt k z)
    convert this using 1
    rw [hode z hz]
    simp only [Pi.sub_apply]
    ring
  have hh' : ∀ z < 0, HasDerivAt h 0 z := by
    intro z hz
    have := ((hf' z hz.le).add ((hf z hz.le).const_mul (k : ℂ))).mul
      (real_exp_hasDerivAt (-k) z)
    convert this using 1
    rw [hode z hz]
    simp only [Pi.add_apply]
    push_cast
    ring
  have hgc : ∀ z ≤ 0, ContinuousAt g z := fun z hz =>
    ((hf' z hz).continuousAt.sub ((hf z hz).continuousAt.const_mul _)).mul
      (real_exp_hasDerivAt k z).continuousAt
  have hhc : ∀ z ≤ 0, ContinuousAt h z := fun z hz =>
    ((hf' z hz).continuousAt.add ((hf z hz).continuousAt.const_mul _)).mul
      (real_exp_hasDerivAt (-k) z).continuousAt
  have hconst : ∀ {F : ℝ → ℂ}, (∀ z < 0, HasDerivAt F 0 z) → (∀ z ≤ 0, ContinuousAt F z) →
      ∀ z ≤ 0, F z = F 0 := by
    intro F hF hFc z hz
    have key := constant_of_has_deriv_right_zero (a := z) (b := 0)
      (fun y hy => (hFc y hy.2).continuousWithinAt)
      (fun y hy => (hF y hy.2).hasDerivWithinAt) 0 ⟨hz, le_rfl⟩
    exact key.symm
  set d := g 0 with hd
  set c := h 0 with hc
  have hrep : ∀ z ≤ 0, 2 * (k : ℂ) * f z =
      c * Complex.exp (k * z) - d * Complex.exp ((-k : ℝ) * z) := by
    intro z hz
    have hgz : g z = d := hconst hg' hgc z hz
    have hhz : h z = c := hconst hh' hhc z hz
    have hAB : Complex.exp (k * z) * Complex.exp ((-k : ℝ) * z) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    simp only [g, h] at hgz hhz
    rw [← hgz, ← hhz]
    linear_combination (-(2 : ℂ) * k * f z) * hAB
  have hd0 : d = 0 := by
    by_contra hne
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hne
    set B := ‖c‖ + 2 * k * C
    set τ := B / ‖d‖ + 1
    have hB : 0 ≤ B := by positivity
    have hτ : 0 < τ := by positivity
    set z := -τ / k
    have hz : z ≤ 0 := by
      simp only [z]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
    have hkz : k * z = -τ := by
      simp only [z]
      field_simp
    have hbound : ‖d‖ * Real.exp τ ≤ B := by
      have hdz : d * Complex.exp ((-k : ℝ) * z) =
          c * Complex.exp (k * z) - 2 * (k : ℂ) * f z := by
        linear_combination hrep z hz
      have hn := congrArg norm hdz
      rw [norm_mul] at hn
      have hE1 : ‖Complex.exp ((-k : ℝ) * z)‖ = Real.exp τ := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        congr 1
        linarith
      have hE2 : ‖Complex.exp (k * z)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        rw [hkz, Real.exp_le_one_iff]
        linarith
      rw [hE1] at hn
      rw [hn]
      calc ‖c * Complex.exp (k * z) - 2 * (k : ℂ) * f z‖
          ≤ ‖c * Complex.exp (k * z)‖ + ‖2 * (k : ℂ) * f z‖ := norm_sub_le _ _
        _ ≤ ‖c‖ * 1 + 2 * k * C := by
          rw [norm_mul, norm_mul, norm_mul]
          gcongr
          · simp [abs_of_pos hk]
          · exact hC z hz
        _ = B := by ring
    have hlow : B < ‖d‖ * Real.exp τ := by
      have h1 : τ + 1 ≤ Real.exp τ := Real.add_one_le_exp τ
      have h2 : B = ‖d‖ * (B / ‖d‖) := by field_simp
      rw [h2]
      have : B / ‖d‖ < Real.exp τ := by simp only [τ] at h1 ⊢; linarith
      exact mul_lt_mul_of_pos_left this hdpos
    linarith
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h2k : (2 : ℂ) * k ≠ 0 := mul_ne_zero two_ne_zero hk0
  refine ⟨fun z hz => ?_, ?_⟩
  · have hz' := hrep z hz
    have h0 := hrep 0 le_rfl
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hd0, zero_mul,
      sub_zero] at h0 hz'
    apply mul_left_cancel₀ h2k
    rw [hz', ← mul_assoc, h0]
  · have : g 0 = 0 := by rw [← hd]; exact hd0
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at this
    linear_combination this

/-- **Shared normal-mode lemma.** Linearized potential flow in two unbounded half-spaces
with uniform streams `Ul` (below) and `Uu` (above), downward gravity `g`, no surface
tension, and a normal mode with horizontal wavenumber `k > 0` and complex time
exponent `λ`. Laplace's equation in the open half-spaces, boundedness of the potentials
away from the interface, the linearized kinematic conditions and continuity of the
linearized pressure at `z = 0` force decaying profiles `a e^{k z}`, `b e^{-k z}` and the
modal interface equations. -/
theorem interface_normal_mode_matching {ρl ρu g k Ul Uu : ℝ} {lam : ℂ}
    {φl φu : ℝ → ℝ → ℝ → ℂ} {η : ℝ → ℝ → ℂ} {fl fl' fl'' fu fu' fu'' : ℝ → ℂ}
    (hk : 0 < k)
    (hη : ∀ x t, η x t = Complex.exp (Complex.I * k * x + lam * t))
    (hφl : ∀ x z t, φl x z t = fl z * η x t)
    (hφu : ∀ x z t, φu x z t = fu z * η x t)
    (hfl : ∀ z ≤ 0, HasDerivAt fl (fl' z) z) (hfl' : ∀ z ≤ 0, HasDerivAt fl' (fl'' z) z)
    (hfu : ∀ z ≥ 0, HasDerivAt fu (fu' z) z) (hfu' : ∀ z ≥ 0, HasDerivAt fu' (fu'' z) z)
    (hlapl : ∀ x z t, z < 0 →
      deriv (fun y => deriv (fun y' => φl y' z t) y) x +
        deriv (fun w => deriv (fun w' => φl x w' t) w) z = 0)
    (hlapu : ∀ x z t, 0 < z →
      deriv (fun y => deriv (fun y' => φu y' z t) y) x +
        deriv (fun w => deriv (fun w' => φu x w' t) w) z = 0)
    (hbddl : ∀ x t, ∃ C, ∀ z ≤ 0, ‖φl x z t‖ ≤ C)
    (hbddu : ∀ x t, ∃ C, ∀ z ≥ 0, ‖φu x z t‖ ≤ C)
    (hkinl : ∀ x t, deriv (fun w => φl x w t) 0 =
      deriv (fun s => η x s) t + Ul * deriv (fun y => η y t) x)
    (hkinu : ∀ x t, deriv (fun w => φu x w t) 0 =
      deriv (fun s => η x s) t + Uu * deriv (fun y => η y t) x)
    (hbern : ∀ x t,
      (ρl : ℂ) * (deriv (fun s => φl x 0 s) t + Ul * deriv (fun y => φl y 0 t) x +
        g * η x t) =
      (ρu : ℂ) * (deriv (fun s => φu x 0 s) t + Uu * deriv (fun y => φu y 0 t) x +
        g * η x t)) :
    ∃ a b : ℂ, (∀ z ≤ 0, fl z = a * Complex.exp (k * z)) ∧
      (∀ z ≥ 0, fu z = b * Complex.exp (-(k * z))) ∧
      (k : ℂ) * a = lam + Complex.I * (k * Ul : ℝ) ∧
      -(k : ℂ) * b = lam + Complex.I * (k * Uu : ℝ) ∧
      (ρl : ℂ) * ((lam + Complex.I * (k * Ul : ℝ)) * a + g) =
        (ρu : ℂ) * ((lam + Complex.I * (k * Uu : ℝ)) * b + g) := by
  simp only [hφl, hφu, hη] at hlapl hlapu hbddl hbddu hkinl hkinu hbern
  -- Lower profile.
  have hodel : ∀ z < 0, fl'' z = (k : ℂ) ^ 2 * fl z := fun z hz =>
    mode_laplace_ode (lam := lam) (x := 0) (t := 0) (isOpen_Iio (a := (0 : ℝ)))
      (fun w hw => hfl w (le_of_lt hw)) (fun w hw => hfl' w (le_of_lt hw)) hz
      (hlapl 0 z 0 hz)
  have hbl : ∃ C, ∀ z ≤ 0, ‖fl z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbddl 0 0
    exact ⟨C, fun z hz => by simpa using hC z hz⟩
  obtain ⟨hprofl, hslopel⟩ := profile_decay_lower hk hfl hfl' hodel hbl
  -- Upper profile, by reflection `z ↦ -z`.
  have hFu : ∀ z ≤ 0, HasDerivAt (fun w => fu (-w)) (-fu' (-z)) z := by
    intro z hz
    have := (hfu (-z) (by linarith)).scomp z (hasDerivAt_neg z)
    simp only [neg_smul, one_smul] at this
    exact this
  have hFu' : ∀ z ≤ 0, HasDerivAt (fun w => -fu' (-w)) (fu'' (-z)) z := by
    intro z hz
    have := ((hfu' (-z) (by linarith)).scomp z (hasDerivAt_neg z)).neg
    simp only [neg_smul, one_smul, neg_neg] at this
    exact this
  have hodeu : ∀ z < 0, fu'' (-z) = (k : ℂ) ^ 2 * fu (-z) := by
    intro z hz
    exact mode_laplace_ode (lam := lam) (x := 0) (t := 0) (isOpen_Ioi (a := (0 : ℝ)))
      (fun w hw => hfu w (le_of_lt (Set.mem_Ioi.mp hw)))
      (fun w hw => hfu' w (le_of_lt (Set.mem_Ioi.mp hw)))
      (Set.mem_Ioi.mpr (neg_pos.mpr hz)) (hlapu 0 (-z) 0 (neg_pos.mpr hz))
  have hbu : ∃ C, ∀ z ≤ 0, ‖fu (-z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbddu 0 0
    exact ⟨C, fun z hz => by simpa using hC (-z) (by linarith)⟩
  obtain ⟨hprofu, hslopeu⟩ := profile_decay_lower (f := fun w => fu (-w))
    (f'' := fun w => fu'' (-w)) hk hFu hFu' hodeu hbu
  simp only [neg_zero] at hprofu hslopeu
  -- Interface conditions at `x = t = 0`.
  have hkl := hkinl 0 0
  have hku := hkinu 0 0
  have hb := hbern 0 0
  rw [((hfl 0 le_rfl).mul_const _).deriv, (mode_hasDerivAt_t k lam 0 0).deriv,
    (mode_hasDerivAt_x k lam 0 0).deriv] at hkl
  rw [((hfu 0 le_rfl).mul_const _).deriv, (mode_hasDerivAt_t k lam 0 0).deriv,
    (mode_hasDerivAt_x k lam 0 0).deriv] at hku
  rw [((mode_hasDerivAt_t k lam 0 0).const_mul (fl 0)).deriv,
    ((mode_hasDerivAt_x k lam 0 0).const_mul (fl 0)).deriv,
    ((mode_hasDerivAt_t k lam 0 0).const_mul (fu 0)).deriv,
    ((mode_hasDerivAt_x k lam 0 0).const_mul (fu 0)).deriv] at hb
  simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one] at hkl hku hb
  refine ⟨fl 0, fu 0, hprofl, fun z hz => ?_, ?_, ?_, ?_⟩
  · have := hprofu (-z) (by linarith)
    simpa using this
  · rw [← hslopel, hkl]; push_cast; ring
  · have : -(k : ℂ) * fu 0 = fu' 0 := by linear_combination hslopeu
    rw [this, hku]; push_cast; ring
  · push_cast
    linear_combination hb

/-- Kelvin–Helmholtz instability derived from linearized potential flow: under the
hypotheses of `interface_normal_mode_matching` without gravity, every bounded normal
mode satisfies the vortex-sheet dispersion relation. -/
theorem kelvin_helmholtz_normal_mode_dispersion {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    {φl φu : ℝ → ℝ → ℝ → ℂ} {η : ℝ → ℝ → ℂ} {fl fl' fl'' fu fu' fu'' : ℝ → ℂ}
    (hk : 0 < k)
    (hη : ∀ x t, η x t = Complex.exp (Complex.I * k * x + lam * t))
    (hφl : ∀ x z t, φl x z t = fl z * η x t)
    (hφu : ∀ x z t, φu x z t = fu z * η x t)
    (hfl : ∀ z ≤ 0, HasDerivAt fl (fl' z) z) (hfl' : ∀ z ≤ 0, HasDerivAt fl' (fl'' z) z)
    (hfu : ∀ z ≥ 0, HasDerivAt fu (fu' z) z) (hfu' : ∀ z ≥ 0, HasDerivAt fu' (fu'' z) z)
    (hlapl : ∀ x z t, z < 0 →
      deriv (fun y => deriv (fun y' => φl y' z t) y) x +
        deriv (fun w => deriv (fun w' => φl x w' t) w) z = 0)
    (hlapu : ∀ x z t, 0 < z →
      deriv (fun y => deriv (fun y' => φu y' z t) y) x +
        deriv (fun w => deriv (fun w' => φu x w' t) w) z = 0)
    (hbddl : ∀ x t, ∃ C, ∀ z ≤ 0, ‖φl x z t‖ ≤ C)
    (hbddu : ∀ x t, ∃ C, ∀ z ≥ 0, ‖φu x z t‖ ≤ C)
    (hkinl : ∀ x t, deriv (fun w => φl x w t) 0 =
      deriv (fun s => η x s) t + Ul * deriv (fun y => η y t) x)
    (hkinu : ∀ x t, deriv (fun w => φu x w t) 0 =
      deriv (fun s => η x s) t + Uu * deriv (fun y => η y t) x)
    (hbern : ∀ x t,
      (ρl : ℂ) * (deriv (fun s => φl x 0 s) t + Ul * deriv (fun y => φl y 0 t) x) =
      (ρu : ℂ) * (deriv (fun s => φu x 0 s) t + Uu * deriv (fun y => φu y 0 t) x)) :
    (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0 := by
  obtain ⟨a, b, -, -, ha, hb, hp⟩ := interface_normal_mode_matching (g := 0) hk hη hφl hφu
    hfl hfl' hfu hfu' hlapl hlapu hbddl hbddu hkinl hkinu
    (fun x t => by simpa using hbern x t)
  refine (kelvin_helmholtz_dispersion_iff hk).mp ⟨a, b, ha, hb, ?_⟩
  simpa [mul_assoc] using hp

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-19.3: the vortex-sheet matching from the linearized potential-flow normal mode

Coordinates (x, z); the lower stream (density ρl, velocity Ul) fills z < 0 and the upper
stream (ρu, Uu) fills z > 0; no gravity, no surface tension. Complex normal mode: the
interface is η = exp(λt + ikx), and the perturbation potentials are a e^{kz} η below and
b e^{−kz} η above. They are harmonic and decay away from the sheet. The linearized
kinematic condition ∂zφ = (∂t + U∂x)η at z = 0 holds in each stream, and the linearized
Bernoulli condition, continuity of the pressure −ρ(∂t + U∂x)φ at z = 0, holds for all
x and t. These hold for some amplitudes exactly when the dispersion relation
ρl (λ + ikUl)² + ρu (λ + ikUu)² = 0 holds. -/

/-- Interface displacement exp(λt + ikx) of the Kelvin–Helmholtz normal mode. -/
noncomputable def khInterface (k : ℝ) (lam : ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (lam * t + Complex.I * (k * x : ℝ))

/-- Perturbation potential a e^{kz} η of the lower stream (z < 0). -/
noncomputable def khLowerPotential (a : ℂ) (k : ℝ) (lam : ℂ) (x z t : ℝ) : ℂ :=
  a * (Real.exp (k * z) : ℂ) * khInterface k lam x t

/-- Perturbation potential b e^{−kz} η of the upper stream (z > 0). -/
noncomputable def khUpperPotential (b : ℂ) (k : ℝ) (lam : ℂ) (x z t : ℝ) : ℂ :=
  b * (Real.exp (-(k * z)) : ℂ) * khInterface k lam x t

/-- Kelvin–Helmholtz normal mode: the potentials are harmonic and decaying. The linearized
kinematic and pressure conditions at the vortex sheet hold for some amplitudes iff the
dispersion relation holds. -/
theorem kelvin_helmholtz_normal_mode {ρl ρu k Ul Uu : ℝ} {lam : ℂ} (hk : 0 < k) :
    (∀ a x z t, deriv (deriv (fun x' => khLowerPotential a k lam x' z t)) x +
        deriv (deriv (fun z' => khLowerPotential a k lam x z' t)) z = 0) ∧
    (∀ b x z t, deriv (deriv (fun x' => khUpperPotential b k lam x' z t)) x +
        deriv (deriv (fun z' => khUpperPotential b k lam x z' t)) z = 0) ∧
    (∀ a x t, Tendsto (fun z => khLowerPotential a k lam x z t) atBot (𝓝 0)) ∧
    (∀ b x t, Tendsto (fun z => khUpperPotential b k lam x z t) atTop (𝓝 0)) ∧
    ((∃ a b : ℂ,
      (∀ x t, deriv (fun z => khLowerPotential a k lam x z t) 0 =
        deriv (fun t' => khInterface k lam x t') t +
          (Ul : ℂ) * deriv (fun x' => khInterface k lam x' t) x) ∧
      (∀ x t, deriv (fun z => khUpperPotential b k lam x z t) 0 =
        deriv (fun t' => khInterface k lam x t') t +
          (Uu : ℂ) * deriv (fun x' => khInterface k lam x' t) x) ∧
      (∀ x t, (ρl : ℂ) * (deriv (fun t' => khLowerPotential a k lam x 0 t') t +
          (Ul : ℂ) * deriv (fun x' => khLowerPotential a k lam x' 0 t) x) =
        (ρu : ℂ) * (deriv (fun t' => khUpperPotential b k lam x 0 t') t +
          (Uu : ℂ) * deriv (fun x' => khUpperPotential b k lam x' 0 t) x))) ↔
      (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
        (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0) := by
  have d1 (C c1 c0 : ℂ) (s : ℝ) : HasDerivAt (fun s' : ℝ => C * Complex.exp (c1 * s' + c0))
      (C * (c1 * Complex.exp (c1 * s + c0))) s := by
    have h : HasDerivAt (fun w : ℂ => C * Complex.exp (c1 * w + c0))
        (C * (Complex.exp (c1 * s + c0) * (c1 * 1))) (s : ℂ) :=
      ((((hasDerivAt_id (s : ℂ)).const_mul c1).add_const c0).cexp).const_mul C
    exact (h.comp_ofReal).congr_deriv (by ring)
  have dd (C c1 c0 : ℂ) (s : ℝ) :
      deriv (deriv (fun s' : ℝ => C * Complex.exp (c1 * s' + c0))) s =
        c1 ^ 2 * (C * Complex.exp (c1 * s + c0)) := by
    have h1 : deriv (fun s' : ℝ => C * Complex.exp (c1 * s' + c0)) =
        fun s' : ℝ => (C * c1) * Complex.exp (c1 * s' + c0) :=
      funext fun s' => by rw [(d1 C c1 c0 s').deriv]; ring
    rw [h1, (d1 (C * c1) c1 c0 s).deriv]
    ring
  -- the mode in each variable, in the form C * exp (c1 * s + c0)
  have eX (C : ℂ) (t : ℝ) : (fun x' : ℝ => C * khInterface k lam x' t) =
      fun x' : ℝ => C * Complex.exp (Complex.I * k * x' + lam * t) :=
    funext fun x' => by
      simp only [khInterface]
      congr 2
      push_cast
      ring
  have eRe (s : ℝ) (z : ℝ) : ((Real.exp (s * z) : ℝ) : ℂ) = Complex.exp ((s : ℂ) * z + 0) := by
    rw [Complex.ofReal_exp, add_zero]
    push_cast
    ring_nf
  have hη0 : khInterface k lam 0 0 = 1 := by simp [khInterface]
  -- first derivatives at the sheet
  have hzL (a : ℂ) (x t : ℝ) : deriv (fun z => khLowerPotential a k lam x z t) 0 =
      k * a * khInterface k lam x t := by
    have e : (fun z => khLowerPotential a k lam x z t) =
        fun z : ℝ => (a * khInterface k lam x t) * Complex.exp ((k : ℂ) * z + 0) :=
      funext fun z => by simp only [khLowerPotential, eRe]; ring
    rw [e, (d1 _ _ _ 0).deriv]
    simp
    ring
  have hzU (b : ℂ) (x t : ℝ) : deriv (fun z => khUpperPotential b k lam x z t) 0 =
      -k * b * khInterface k lam x t := by
    have e : (fun z => khUpperPotential b k lam x z t) =
        fun z : ℝ => (b * khInterface k lam x t) * Complex.exp (((-k : ℝ) : ℂ) * z + 0) :=
      funext fun z => by
        simp only [khUpperPotential, ← eRe, neg_mul]
        ring
    rw [e, (d1 _ _ _ 0).deriv]
    simp
    ring
  have htI (C : ℂ) (x t : ℝ) : deriv (fun t' => C * khInterface k lam x t') t =
      lam * (C * khInterface k lam x t) := by
    show deriv (fun t' : ℝ => C * Complex.exp (lam * t' + Complex.I * (k * x : ℝ))) t = _
    rw [(d1 _ _ _ t).deriv]
    simp only [khInterface]
    ring
  have hxI (C : ℂ) (x t : ℝ) : deriv (fun x' => C * khInterface k lam x' t) x =
      Complex.I * k * (C * khInterface k lam x t) := by
    have hexp : Complex.exp (Complex.I * k * x + lam * t) = khInterface k lam x t := by
      simp only [khInterface]
      congr 1
      push_cast
      ring
    rw [eX, (d1 _ _ _ x).deriv, hexp]
    ring
  -- reshape the remaining derivatives
  have hη (x t : ℝ) : deriv (fun t' => khInterface k lam x t') t = lam * khInterface k lam x t := by
    simpa using htI 1 x t
  have hηx (x t : ℝ) : deriv (fun x' => khInterface k lam x' t) x =
      Complex.I * k * khInterface k lam x t := by
    simpa using hxI 1 x t
  have hL0 (a : ℂ) (x t : ℝ) : khLowerPotential a k lam x 0 t = a * khInterface k lam x t := by
    simp [khLowerPotential]
  have hU0 (b : ℂ) (x t : ℝ) : khUpperPotential b k lam x 0 t = b * khInterface k lam x t := by
    simp [khUpperPotential]
  have htL (a : ℂ) (x t : ℝ) : deriv (fun t' => khLowerPotential a k lam x 0 t') t =
      lam * (a * khInterface k lam x t) := by
    simp only [hL0]
    exact htI a x t
  have hxL (a : ℂ) (x t : ℝ) : deriv (fun x' => khLowerPotential a k lam x' 0 t) x =
      Complex.I * k * (a * khInterface k lam x t) := by
    simp only [hL0]
    exact hxI a x t
  have htU (b : ℂ) (x t : ℝ) : deriv (fun t' => khUpperPotential b k lam x 0 t') t =
      lam * (b * khInterface k lam x t) := by
    simp only [hU0]
    exact htI b x t
  have hxU (b : ℂ) (x t : ℝ) : deriv (fun x' => khUpperPotential b k lam x' 0 t) x =
      Complex.I * k * (b * khInterface k lam x t) := by
    simp only [hU0]
    exact hxI b x t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a x z t
    have ex : (fun x' => khLowerPotential a k lam x' z t) =
        fun x' : ℝ => (a * (Real.exp (k * z) : ℂ)) * khInterface k lam x' t :=
      funext fun x' => by simp only [khLowerPotential]
    have ez : (fun z' => khLowerPotential a k lam x z' t) =
        fun z' : ℝ => (a * khInterface k lam x t) * Complex.exp ((k : ℂ) * z' + 0) :=
      funext fun z' => by simp only [khLowerPotential, eRe]; ring
    rw [ex, eX, dd, ez, dd]
    simp only [khInterface, eRe]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro b x z t
    have ex : (fun x' => khUpperPotential b k lam x' z t) =
        fun x' : ℝ => (b * (Real.exp (-(k * z)) : ℂ)) * khInterface k lam x' t :=
      funext fun x' => by simp only [khUpperPotential]
    have ez : (fun z' => khUpperPotential b k lam x z' t) =
        fun z' : ℝ => (b * khInterface k lam x t) * Complex.exp (((-k : ℝ) : ℂ) * z' + 0) :=
      funext fun z' => by
        simp only [khUpperPotential, ← eRe, neg_mul]
        ring
    rw [ex, eX, dd, ez, dd]
    simp only [khInterface, ← eRe, neg_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro a x t
    have h : Tendsto (fun z => Real.exp (k * z)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
    have h1 : Tendsto (fun z => ((Real.exp (k * z) : ℝ) : ℂ)) atBot (𝓝 0) := by
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      rw [Complex.ofReal_zero] at h'
      exact h'
    have h2 := (h1.const_mul a).mul_const (khInterface k lam x t)
    rw [mul_zero, zero_mul] at h2
    exact h2
  · intro b x t
    have h : Tendsto (fun z => Real.exp (-(k * z))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
    have h1 : Tendsto (fun z => ((Real.exp (-(k * z)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      rw [Complex.ofReal_zero] at h'
      exact h'
    have h2 := (h1.const_mul b).mul_const (khInterface k lam x t)
    rw [mul_zero, zero_mul] at h2
    exact h2
  · rw [← kelvin_helmholtz_dispersion_iff (ρl := ρl) (ρu := ρu) (Ul := Ul) (Uu := Uu) hk]
    simp only [hzL, hzU, hη, hηx, htL, hxL, htU, hxU]
    constructor
    · rintro ⟨a, b, hA, hB, hP⟩
      refine ⟨a, b, ?_, ?_, ?_⟩
      · have h := hA 0 0
        rw [hη0] at h
        push_cast
        linear_combination h
      · have h := hB 0 0
        rw [hη0] at h
        push_cast
        linear_combination h
      · have h := hP 0 0
        rw [hη0] at h
        push_cast
        linear_combination h
    · rintro ⟨a, b, ha, hb, hp⟩
      push_cast at ha hb hp
      refine ⟨a, b, fun x t => ?_, fun x t => ?_, fun x t => ?_⟩
      · linear_combination khInterface k lam x t * ha
      · linear_combination khInterface k lam x t * hb
      · linear_combination khInterface k lam x t * hp

end Coelestis.ContinuumMechanics
