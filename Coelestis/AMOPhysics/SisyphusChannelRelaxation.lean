import Mathlib

/-!
# AM-23 · Uniform fast relaxation for damped optical channels

For each channel with fixed linewidth, detuning and Rabi coupling, compare the
coherence and excitation to the instantaneous steady state at its slowly varying
total population. The weighted squared error contracts at rate at least half
the linewidth up to an explicit forcing from the derivative of that steady
state. The contraction estimate is diagonal in the fast channels and allows
the population forcing to be supplied by a coupled slow system. A
multilevel Hamiltonian would supply the optical channels and branching
coefficients in a separate derivation.
-/

set_option autoImplicit false
open Set

namespace Coelestis.AMOPhysics

/-- The radiatively damped equations, with a time-dependent transition population. -/
def SisyphusChannelFlow (Γ δ Ω : ℝ) (p u v e : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt u (δ * v t - Γ / 2 * u t) t ∧
  HasDerivAt v (-δ * u t + Ω * (p t - 2 * e t) - Γ / 2 * v t) t ∧
  HasDerivAt e (Ω * v t / 2 - Γ * e t) t

noncomputable def sisyphusChannelError (u v e u₀ v₀ e₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (u t - u₀ t)^2 + (v t - v₀ t)^2 + 4 * (e t - e₀ t)^2

/-- Solve the instantaneous optical equations for an arbitrary prescribed population. -/
theorem sisyphus_channel_quasistatic (Γ δ Ω : ℝ) (p : ℝ → ℝ) (hΓ : 0 < Γ) (t : ℝ) :
    let D := Γ^2 + 4 * δ^2 + 2 * Ω^2
    let u := 4 * δ * Ω / D * p t
    let v := 2 * Γ * Ω / D * p t
    let e := Ω^2 / D * p t
    Γ / 2 * u = δ * v ∧ Γ / 2 * v = -δ * u + Ω * (p t - 2 * e) ∧
      Γ * e = Ω * v / 2 := by
  have hD : Γ^2 + 4 * δ^2 + 2 * Ω^2 ≠ 0 := (by positivity :
    0 < Γ^2 + 4 * δ^2 + 2 * Ω^2).ne'
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hD] <;> ring

theorem sisyphus_channel_error_dissipation (Γ δ Ω : ℝ) (hΓ : 0 < Γ)
    (p u v e u₀ v₀ e₀ : ℝ → ℝ) (t du dv de : ℝ)
    (hf : SisyphusChannelFlow Γ δ Ω p u v e t)
    (hs : Γ / 2 * u₀ t = δ * v₀ t ∧
      Γ / 2 * v₀ t = -δ * u₀ t + Ω * (p t - 2 * e₀ t) ∧
      Γ * e₀ t = Ω * v₀ t / 2)
    (hu : HasDerivAt u₀ du t) (hv : HasDerivAt v₀ dv t) (he : HasDerivAt e₀ de t) :
    ∃ d, HasDerivAt (sisyphusChannelError u v e u₀ v₀ e₀) d t ∧
      d ≤ -(Γ / 2) * sisyphusChannelError u v e u₀ v₀ e₀ t +
        2 / Γ * (du^2 + dv^2 + 4 * de^2) := by
  obtain ⟨hfu, hfv, hfe⟩ := hf
  obtain ⟨hsu, hsv, hse⟩ := hs
  have hw := (((hfu.sub hu).fun_pow 2).add ((hfv.sub hv).fun_pow 2)).add
    (((hfe.sub he).fun_pow 2).const_mul 4)
  refine ⟨_, hw, ?_⟩
  let U := u t - u₀ t
  let V := v t - v₀ t
  let E := e t - e₀ t
  have hU : δ * v t - Γ / 2 * u t - du = δ * V - Γ / 2 * U - du := by
    dsimp [U, V]
    linarith only [hsu]
  have hV : -δ * u t + Ω * (p t - 2 * e t) - Γ / 2 * v t - dv =
      -δ * U - 2 * Ω * E - Γ / 2 * V - dv := by
    dsimp [U, V, E]
    linarith only [hsv]
  have hE : Ω * v t / 2 - Γ * e t - de = Ω * V / 2 - Γ * E - de := by
    dsimp [V, E]
    linarith only [hse]
  rw [hU, hV, hE]
  change 2 * U ^ (2 - 1 : ℕ) * (δ * V - Γ / 2 * U - du) +
    2 * V ^ (2 - 1 : ℕ) * (-δ * U - 2 * Ω * E - Γ / 2 * V - dv) +
    4 * (2 * E ^ (2 - 1 : ℕ) * (Ω * V / 2 - Γ * E - de)) ≤
    -(Γ / 2) * (U^2 + V^2 + 4 * E^2) + 2 / Γ * (du^2 + dv^2 + 4 * de^2)
  norm_num only [Nat.reduceSub, pow_one]
  have hdiv : 2 / Γ * (du^2 + dv^2 + 4 * de^2) * Γ =
      2 * (du^2 + dv^2 + 4 * de^2) := by field_simp [hΓ.ne']
  apply (mul_le_mul_iff_of_pos_right hΓ).mp
  rw [add_mul (-(Γ / 2) * _) (2 / Γ * _) Γ, hdiv]
  nlinarith only [sq_nonneg (Γ * U + 2 * du), sq_nonneg (Γ * V + 2 * dv),
    sq_nonneg (Γ * E + 2 * de), sq_nonneg (Γ * E)]

/-- Explicit transient and tracking-error bounds for any scalar dissipation inequality. -/
theorem sisyphus_tracking_bound (Q : ℝ → ℝ) (a M s t : ℝ) (ha : 0 < a) (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, ∃ d, HasDerivAt Q d x ∧ d ≤ -a * Q x + a * M) :
    Q t ≤ M + Real.exp (-a * (t - s)) * (Q s - M) := by
  let G (x : ℝ) := Real.exp (a * (x - s)) * (Q x - M)
  have hd (x : ℝ) (hx : x ∈ Icc s t) :
      ∃ d, HasDerivAt G d x ∧ d ≤ 0 := by
    obtain ⟨d, hqd, hq⟩ := h x hx
    have he := (((hasDerivAt_id x).sub_const s).const_mul a).exp
    refine ⟨_, he.mul (hqd.sub_const M), ?_⟩
    simp only [id, mul_one]
    have hn : a * (Q x - M) + d ≤ 0 := by linarith only [hq]
    have hp := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (a * (x - s))) hn
    convert hp using 1
    ring
  have hanti : AntitoneOn G (Icc s t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun x hx => (hd x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => by
        obtain ⟨d, hD, hn⟩ := hd x (interior_subset hx)
        rwa [hD.deriv])
  have hG := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  change Real.exp (a * (t - s)) * (Q t - M) ≤
    Real.exp (a * (s - s)) * (Q s - M) at hG
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hG
  have hle := mul_le_mul_of_nonneg_left hG (Real.exp_nonneg (-a * (t - s)))
  rw [← mul_assoc, ← Real.exp_add, show -a * (t - s) + a * (t - s) = 0 by ring,
    Real.exp_zero, one_mul] at hle
  linarith only [hle]

/-- A uniform upper bound on the equilibrium-jet forcing yields the full
tracking estimate, including the exponentially damped initial layer. -/
theorem sisyphus_channel_tracking (Γ δ Ω s t L : ℝ) (hΓ : 0 < Γ) (hst : s ≤ t)
    (p u v e u₀ v₀ e₀ : ℝ → ℝ)
    (hf : ∀ x ∈ Icc s t, SisyphusChannelFlow Γ δ Ω p u v e x)
    (hs : ∀ x ∈ Icc s t, Γ / 2 * u₀ x = δ * v₀ x ∧
      Γ / 2 * v₀ x = -δ * u₀ x + Ω * (p x - 2 * e₀ x) ∧ Γ * e₀ x = Ω * v₀ x / 2)
    (h₀ : ∀ x ∈ Icc s t, ∃ du dv de, HasDerivAt u₀ du x ∧ HasDerivAt v₀ dv x ∧
      HasDerivAt e₀ de x ∧ du^2 + dv^2 + 4 * de^2 ≤ L) :
    let Q := sisyphusChannelError u v e u₀ v₀ e₀
    let M := 4 * L / Γ^2
    Q t ≤ M + Real.exp (-(Γ / 2) * (t - s)) * (Q s - M) := by
  dsimp only
  apply sisyphus_tracking_bound _ _ _ _ _ (half_pos hΓ) hst
  intro x hx
  obtain ⟨du, dv, de, hu, hv, he, hL⟩ := h₀ x hx
  obtain ⟨d, hd, hbound⟩ := sisyphus_channel_error_dissipation Γ δ Ω hΓ
    p u v e u₀ v₀ e₀ x du dv de (hf x hx) (hs x hx) hu hv he
  refine ⟨d, hd, hbound.trans ?_⟩
  have hcoef : Γ / 2 * (4 * L / Γ^2) = 2 / Γ * L := by
    field_simp [hΓ.ne']
    ring
  rw [hcoef]
  gcongr

end Coelestis.AMOPhysics
