/-
# One-dimensional elastodynamics: travelling waves and jump conditions

Continuum side of the model: a bar with mass density `ρ`, stress–strain law `σ(ε)` and
strain energy density `W(ε)`; displacement `u(x,t)`, strain `ε = u_x`, particle velocity
`w = u_t`, equation of motion `ρ u_tt = σ(u_x)_x`.
-/
import LatticeFracture.Prelude

namespace LatticeFracture

/-- Chain rule along a right-going characteristic, time derivative. -/
theorem hasDerivAt_comp_sub_mul {f : ℝ → ℝ} {f' c x t : ℝ} (hf : HasDerivAt f f' (x - c * t)) :
    HasDerivAt (fun s => f (x - c * s)) (-c * f') t := by
  have hm : HasDerivAt (fun s : ℝ => x - c * s) (-c) t := by
    have h := ((hasDerivAt_id t).const_mul c).const_sub x
    exact h.congr_deriv (by ring)
  have h : HasDerivAt (fun s => f (x - c * s)) (f' * (-c)) t :=
    HasDerivAt.comp (h := fun s : ℝ => x - c * s) t hf hm
  exact h.congr_deriv (by ring)

/-- Chain rule along a left-going characteristic, time derivative. -/
theorem hasDerivAt_comp_add_mul {g : ℝ → ℝ} {g' c x t : ℝ} (hg : HasDerivAt g g' (x + c * t)) :
    HasDerivAt (fun s => g (x + c * s)) (c * g') t := by
  have hp : HasDerivAt (fun s : ℝ => x + c * s) c t := by
    have h := ((hasDerivAt_id t).const_mul c).const_add x
    exact h.congr_deriv (by ring)
  have h : HasDerivAt (fun s => g (x + c * s)) (g' * c) t :=
    HasDerivAt.comp (h := fun s : ℝ => x + c * s) t hg hp
  exact h.congr_deriv (by ring)

/-- Chain rule for a shifted argument, space derivative. -/
theorem hasDerivAt_comp_add_const' {f : ℝ → ℝ} {f' x b : ℝ} (hf : HasDerivAt f f' (x + b)) :
    HasDerivAt (fun y => f (y + b)) f' x := by
  have hx : HasDerivAt (fun y : ℝ => y + b) 1 x := (hasDerivAt_id x).add_const b
  have h : HasDerivAt (fun y => f (y + b)) (f' * 1) x :=
    HasDerivAt.comp (h := fun y : ℝ => y + b) x hf hx
  exact h.congr_deriv (by ring)

/-- **d'Alembert.**  Every superposition `u(x,t) = f(x - c t) + g(x + c t)` of a
right-going and a left-going wave with twice differentiable profiles solves the wave
equation `u_tt = c² u_xx`. -/
theorem dAlembert_wave_equation {c : ℝ} {f g f' g' f'' g'' : ℝ → ℝ}
    (hf : ∀ ξ, HasDerivAt f (f' ξ) ξ) (hf' : ∀ ξ, HasDerivAt f' (f'' ξ) ξ)
    (hg : ∀ ξ, HasDerivAt g (g' ξ) ξ) (hg' : ∀ ξ, HasDerivAt g' (g'' ξ) ξ) :
    ∃ ut ux utt uxx : ℝ → ℝ → ℝ,
      (∀ x t, HasDerivAt (fun s => f (x - c * s) + g (x + c * s)) (ut x t) t) ∧
      (∀ x t, HasDerivAt (fun y => f (y - c * t) + g (y + c * t)) (ux x t) x) ∧
      (∀ x t, HasDerivAt (fun s => ut x s) (utt x t) t) ∧
      (∀ x t, HasDerivAt (fun y => ux y t) (uxx x t) x) ∧
      ∀ x t, utt x t = c ^ 2 * uxx x t := by
  have A : ∀ x t : ℝ, HasDerivAt (fun s => f (x - c * s) + g (x + c * s))
      (-c * f' (x - c * t) + c * g' (x + c * t)) t := fun x t =>
    (hasDerivAt_comp_sub_mul (hf _)).add (hasDerivAt_comp_add_mul (hg _))
  have B : ∀ x t : ℝ, HasDerivAt (fun y => f (y - c * t) + g (y + c * t))
      (f' (x - c * t) + g' (x + c * t)) x := by
    intro x t
    have h1 : HasDerivAt (fun y => f (y + -(c * t))) (f' (x - c * t)) x :=
      hasDerivAt_comp_add_const' (by rw [← sub_eq_add_neg]; exact hf _)
    simp only [← sub_eq_add_neg] at h1
    exact h1.add (hasDerivAt_comp_add_const' (hg _))
  have C : ∀ x t : ℝ, HasDerivAt (fun s => -c * f' (x - c * s) + c * g' (x + c * s))
      (c ^ 2 * f'' (x - c * t) + c ^ 2 * g'' (x + c * t)) t := by
    intro x t
    have h1 := (hasDerivAt_comp_sub_mul (hf' (x - c * t))).const_mul (-c)
    have h2 := (hasDerivAt_comp_add_mul (hg' (x + c * t))).const_mul c
    exact (h1.add h2).congr_deriv (by ring)
  have D : ∀ x t : ℝ, HasDerivAt (fun y => f' (y - c * t) + g' (y + c * t))
      (f'' (x - c * t) + g'' (x + c * t)) x := by
    intro x t
    have h1 : HasDerivAt (fun y => f' (y + -(c * t))) (f'' (x - c * t)) x :=
      hasDerivAt_comp_add_const' (by rw [← sub_eq_add_neg]; exact hf' _)
    simp only [← sub_eq_add_neg] at h1
    exact h1.add (hasDerivAt_comp_add_const' (hg' _))
  exact ⟨fun x t => -c * f' (x - c * t) + c * g' (x + c * t),
    fun x t => f' (x - c * t) + g' (x + c * t),
    fun x t => c ^ 2 * f'' (x - c * t) + c ^ 2 * g'' (x + c * t),
    fun x t => f'' (x - c * t) + g'' (x + c * t), A, B, C, D, fun x t => by ring⟩

/-- Jump (Rankine–Hugoniot) conditions across a front that moves with velocity `s` and
separates the uniform states `(εL, wL)` on its left and `(εR, wR)` on its right:
continuity of the displacement, and balance of momentum. -/
structure JumpConditions (ρ : ℝ) (σ : ℝ → ℝ) (s εL wL εR wR : ℝ) : Prop where
  /-- continuity of the displacement across the front -/
  kinematic : wR - wL = -s * (εR - εL)
  /-- balance of linear momentum across the front -/
  momentum : σ εR - σ εL = -ρ * s * (wR - wL)

/-- Energy flowing into a crack tip per unit crack advance (dynamic energy release rate),
for a tip moving with speed `v` into bonded material at rest, with strain `ε` just behind
the tip.  Since the displacement vanishes at the tip, the particle velocity behind it is
`-v ε`; the flux of work through a section just behind the tip minus the energy convected
with the tip gives `G = σ(ε) ε - W(ε) - ρ v² ε² / 2`. -/
noncomputable def tipEnergyRelease (ρ : ℝ) (W σ : ℝ → ℝ) (v ε : ℝ) : ℝ :=
  σ ε * ε - W ε - ρ / 2 * v ^ 2 * ε ^ 2

end LatticeFracture
