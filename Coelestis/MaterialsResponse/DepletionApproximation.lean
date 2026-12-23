import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# MR-34 · Depletion approximation of the abrupt p-n junction

**Theory.** In the depletion approximation an abrupt p-n junction at `x = 0` carries the space
charge `ρ = −q N_A` on `(−x_p, 0)` (ionized acceptors) and `ρ = +q N_D` on `(0, x_n)` (ionized
donors), and no charge or field outside `[−x_p, x_n]`. Integrating Poisson's equation
`dE/dx = ρ/ε` with zero field at both depletion edges gives a triangular field, charge neutrality
`N_A x_p = N_D x_n`, the peak field at the metallurgical junction, and, from the potential drop
`V_bi − V` across the layer, the depletion width
`W = x_p + x_n = √(2 ε (V_bi − V)(N_A + N_D) / (q N_A N_D))`. The charge per unit area on each
side is `Q = q N_A x_p = √(2 q ε N_A N_D (V_bi − V)/(N_A + N_D))`, and the small-signal depletion
capacitance per area `C = −dQ/dV = ε / W` scales as `(V_bi − V)^{−1/2}` (Shockley 1949; Sze and
Ng, *Physics of Semiconductor Devices*).

**Setting and assumptions** (all explicit hypotheses):
* One dimension, with the p side on `x < 0` and the n side on `x > 0`; uniform dopings
  `N_A, N_D > 0`, elementary charge `q > 0` and permittivity `ε > 0`, the same on both sides.
* Depletion edges `x_p, x_n > 0` are unknowns, fixed by the boundary conditions below.
* Full depletion: Poisson's equation with the piecewise-constant charge holds on the two open
  pieces, `E′ = −q N_A/ε` on `(−x_p, 0)` and `E′ = q N_D/ε` on `(0, x_n)`. The field `E` is
  continuous on `[−x_p, x_n]` (no surface charge at the junction).
* Neutral regions carry no field: `E(−x_p) = 0 = E(x_n)`.
* The electrostatic potential `ψ` is continuous on `[−x_p, x_n]` with `ψ′ = −E` on the two open
  pieces; its rise across the layer is `ψ(x_n) − ψ(−x_p) = V_bi − V` at applied bias `V`.
  The built-in potential `V_bi` is an input here; its value `(kT/q) ln(N_A N_D/n_i²)` is MR-14.1.

Version: abrupt junction, depletion approximation (sharp edges, no mobile carriers inside, none of
the Debye tails), stated as a boundary-value problem whose solution is derived, not assumed. The
capacitance is the derivative of the depletion charge with respect to bias.

Proof sketch: on each closed piece a function and an explicit antiderivative with the same
derivative on the open piece differ by a constant (mean value theorem). This gives the
triangular field, neutrality from the two values at `x = 0`, and the potential drop
`V_bi − V = q (N_A x_p² + N_D x_n²)/(2ε)`. Width, peak field and charge then follow by
writing each radicand as a square; the capacitance by the chain rule for `√`.

Not covered: linearly graded junctions; the Debye-length correction to the depletion edges; the
full Poisson–Boltzmann solution; heterojunctions with different permittivities; forward bias
beyond `V < V_bi`; diffusion (storage) capacitance; breakdown fields.

Notation follows MR-14 (`q`, `NA`, `ND`). Catalogue id: not yet assigned (canon batch B,
direction 54); a natural parent is MR-14, whose note lists depletion electrostatics as not covered.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Depletion width `W = √(2 ε U (N_A + N_D) / (q N_A N_D))` for a potential drop `U = V_bi − V`. -/
noncomputable def depletionWidth (q NA ND ε U : ℝ) : ℝ :=
  Real.sqrt (2 * ε * U * (NA + ND) / (q * NA * ND))

/-- Peak depletion field magnitude `√(2 q N_A N_D U / (ε (N_A + N_D)))` for `U = V_bi − V`. -/
noncomputable def depletionMaxField (q NA ND ε U : ℝ) : ℝ :=
  Real.sqrt (2 * q * NA * ND * U / (ε * (NA + ND)))

/-- Depletion charge per unit area on each side, `Q = √(2 q ε N_A N_D U / (N_A + N_D))`. -/
noncomputable def depletionCharge (q NA ND ε U : ℝ) : ℝ :=
  Real.sqrt (2 * q * ε * NA * ND * U / (NA + ND))

/-- Depletion capacitance per unit area `C = ε / W`. -/
noncomputable def depletionCapacitance (q NA ND ε U : ℝ) : ℝ :=
  ε / depletionWidth q NA ND ε U

/-- Two functions with the same derivative on `(a, b)`, continuous on `[a, b]`, have the same
increments on `[a, b]`. -/
private theorem sub_eq_of_hasDerivAt {f F g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hF : ContinuousOn F (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (g x) x) :
    ∀ x ∈ Set.Icc a b, f x - f a = F x - F a := by
  intro x hx
  rcases hx.1.eq_or_lt with hax | hax
  · subst hax
    simp
  have hsubI : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
  have hsubO : Set.Ioo a x ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hx.2
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope (fun y => f y - F y) (fun _ => (0 : ℝ)) hax
    ((hf.mono hsubI).sub (hF.mono hsubI))
    (fun y hy => by
      have h := (hfd y (hsubO hy)).sub (hFd y (hsubO hy))
      rw [sub_self] at h
      exact h)
  have hne : x - a ≠ 0 := sub_ne_zero.mpr hax.ne'
  have h0 := hz.symm
  rw [div_eq_zero_iff] at h0
  have := h0.resolve_right hne
  linarith

/-- The solved boundary-value problem: triangular field, neutrality and the potential drop. -/
private theorem depletion_solution (q NA ND ε xp xn Vbi V : ℝ) (E ψ : ℝ → ℝ)
    (hq : 0 < q) (hε : 0 < ε) (hxp : 0 < xp) (hxn : 0 < xn)
    (hECont : ContinuousOn E (Set.Icc (-xp) xn))
    (hPoissonP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt E (-(q * NA) / ε) x)
    (hPoissonN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt E (q * ND / ε) x)
    (hEdgeP : E (-xp) = 0) (hEdgeN : E xn = 0)
    (hψCont : ContinuousOn ψ (Set.Icc (-xp) xn))
    (hFieldP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt ψ (-E x) x)
    (hFieldN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt ψ (-E x) x)
    (hDrop : ψ xn - ψ (-xp) = Vbi - V) :
    NA * xp = ND * xn ∧
      (∀ x ∈ Set.Icc (-xp) 0, E x = -(q * NA) * (x + xp) / ε) ∧
      (∀ x ∈ Set.Icc 0 xn, E x = q * ND * (x - xn) / ε) ∧
      Vbi - V = q * (NA * xp ^ 2 + ND * xn ^ 2) / (2 * ε) := by
  have hP : Set.Icc (-xp) 0 ⊆ Set.Icc (-xp) xn := Set.Icc_subset_Icc_right hxn.le
  have hN : Set.Icc 0 xn ⊆ Set.Icc (-xp) xn := Set.Icc_subset_Icc_left (by linarith)
  have hpos : -xp < 0 := by linarith
  -- the field on the p side
  have hEP : ∀ x ∈ Set.Icc (-xp) 0, E x = -(q * NA) * (x + xp) / ε := by
    intro x hx
    have h := sub_eq_of_hasDerivAt (F := fun y => -(q * NA) / ε * y) (hECont.mono hP)
      (continuous_const.mul continuous_id).continuousOn hPoissonP
      (fun y _ => by simpa using (hasDerivAt_id y).const_mul (-(q * NA) / ε)) x hx
    rw [hEdgeP] at h
    have h' : E x = -(q * NA) / ε * x - -(q * NA) / ε * -xp := by linarith
    rw [h']
    field_simp
    ring
  -- the field on the n side, measured from the right edge
  have hEN : ∀ x ∈ Set.Icc 0 xn, E x = q * ND * (x - xn) / ε := by
    intro x hx
    have h := sub_eq_of_hasDerivAt (F := fun y => q * ND / ε * y) (hECont.mono hN)
      (continuous_const.mul continuous_id).continuousOn hPoissonN
      (fun y _ => by simpa using (hasDerivAt_id y).const_mul (q * ND / ε)) x hx
    have h2 := sub_eq_of_hasDerivAt (F := fun y => q * ND / ε * y) (hECont.mono hN)
      (continuous_const.mul continuous_id).continuousOn hPoissonN
      (fun y _ => by simpa using (hasDerivAt_id y).const_mul (q * ND / ε)) xn
      (Set.right_mem_Icc.mpr hxn.le)
    rw [hEdgeN] at h2
    have h' : E x = q * ND / ε * x - q * ND / ε * xn := by linarith
    rw [h']
    field_simp
  -- neutrality from the two values at the junction
  have hNeut : NA * xp = ND * xn := by
    have h1 := hEP 0 (Set.right_mem_Icc.mpr hpos.le)
    have h2 := hEN 0 (Set.left_mem_Icc.mpr hxn.le)
    rw [h1] at h2
    field_simp at h2
    linarith
  -- the potential drop across each side
  have hψP : ψ 0 - ψ (-xp) = q * NA * xp ^ 2 / (2 * ε) := by
    have h := sub_eq_of_hasDerivAt (g := fun y => -E y)
      (F := fun y => q * NA / (2 * ε) * (y + xp) ^ 2) (hψCont.mono hP)
      (by fun_prop) hFieldP
      (fun y hy => by
        have hd := (((hasDerivAt_id' y).add_const xp).pow 2).const_mul (q * NA / (2 * ε))
        rw [hEP y (Set.Ioo_subset_Icc_self hy)]
        convert hd using 1
        simp
        field_simp) 0 (Set.right_mem_Icc.mpr hpos.le)
    rw [h]
    field_simp
    ring
  have hψN : ψ xn - ψ 0 = q * ND * xn ^ 2 / (2 * ε) := by
    have h := sub_eq_of_hasDerivAt (g := fun y => -E y)
      (F := fun y => -(q * ND / (2 * ε)) * (y - xn) ^ 2) (hψCont.mono hN)
      (by fun_prop) hFieldN
      (fun y hy => by
        have hd := (((hasDerivAt_id' y).sub_const xn).pow 2).const_mul (-(q * ND / (2 * ε)))
        rw [hEN y (Set.Ioo_subset_Icc_self hy)]
        convert hd using 1
        simp
        field_simp) xn (Set.right_mem_Icc.mpr hxn.le)
    rw [h]
    field_simp
    ring
  refine ⟨hNeut, hEP, hEN, ?_⟩
  rw [← hDrop]
  have : ψ xn - ψ (-xp) = (ψ xn - ψ 0) + (ψ 0 - ψ (-xp)) := by ring
  rw [this, hψP, hψN]
  field_simp
  ring

/-- **Field profile and neutrality.** Solving Poisson's equation with zero field at both edges
gives the triangular field and `N_A x_p = N_D x_n`. -/
theorem depletion_field_neutrality (q NA ND ε xp xn Vbi V : ℝ) (E ψ : ℝ → ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hxp : 0 < xp) (hxn : 0 < xn)
    (hECont : ContinuousOn E (Set.Icc (-xp) xn))
    (hPoissonP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt E (-(q * NA) / ε) x)
    (hPoissonN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt E (q * ND / ε) x)
    (hEdgeP : E (-xp) = 0) (hEdgeN : E xn = 0)
    (hψCont : ContinuousOn ψ (Set.Icc (-xp) xn))
    (hFieldP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt ψ (-E x) x)
    (hFieldN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt ψ (-E x) x)
    (hDrop : ψ xn - ψ (-xp) = Vbi - V) :
    NA * xp = ND * xn ∧
      (∀ x ∈ Set.Icc (-xp) 0, E x = -(q * NA) * (x + xp) / ε) ∧
      (∀ x ∈ Set.Icc 0 xn, E x = q * ND * (x - xn) / ε) := by
  obtain ⟨hNeut, hEP, hEN, -⟩ := depletion_solution q NA ND ε xp xn Vbi V E ψ hq hε hxp hxn
    hECont hPoissonP hPoissonN hEdgeP hEdgeN hψCont hFieldP hFieldN hDrop
  exact ⟨hNeut, hEP, hEN⟩

/-- **Width, peak field and charge.** Under the same hypotheses the depletion width is
`W(V_bi − V)`, the field magnitude is largest at the junction with value
`√(2 q N_A N_D (V_bi − V)/(ε (N_A + N_D)))`, and the charge per area is `Q(V_bi − V)`. -/
theorem depletion_width_maxField (q NA ND ε xp xn Vbi V : ℝ) (E ψ : ℝ → ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hxp : 0 < xp) (hxn : 0 < xn)
    (hECont : ContinuousOn E (Set.Icc (-xp) xn))
    (hPoissonP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt E (-(q * NA) / ε) x)
    (hPoissonN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt E (q * ND / ε) x)
    (hEdgeP : E (-xp) = 0) (hEdgeN : E xn = 0)
    (hψCont : ContinuousOn ψ (Set.Icc (-xp) xn))
    (hFieldP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt ψ (-E x) x)
    (hFieldN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt ψ (-E x) x)
    (hDrop : ψ xn - ψ (-xp) = Vbi - V) :
    xp + xn = depletionWidth q NA ND ε (Vbi - V) ∧
      (∀ x ∈ Set.Icc (-xp) xn, |E x| ≤ |E 0|) ∧
      |E 0| = depletionMaxField q NA ND ε (Vbi - V) ∧
      q * NA * xp = depletionCharge q NA ND ε (Vbi - V) := by
  obtain ⟨hNeut, hEP, hEN, hU⟩ := depletion_solution q NA ND ε xp xn Vbi V E ψ hq hε hxp hxn
    hECont hPoissonP hPoissonN hEdgeP hEdgeN hψCont hFieldP hFieldN hDrop
  have hxnEq : xn = NA * xp / ND := by
    field_simp
    linarith
  have hk : 0 < q * NA / ε := by positivity
  have hm : 0 < q * ND / ε := by positivity
  have hE0 : E 0 = -(q * NA / ε * xp) := by
    rw [hEP 0 (Set.right_mem_Icc.mpr (by linarith))]
    ring
  have habs0 : |E 0| = q * NA / ε * xp := by
    rw [hE0, abs_neg, abs_of_pos (by positivity)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold depletionWidth
    have hrad : 2 * ε * (Vbi - V) * (NA + ND) / (q * NA * ND) = (xp + xn) ^ 2 := by
      rw [hU, hxnEq]
      field_simp
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  · intro x hx
    rw [habs0]
    rcases le_total x 0 with hx0 | hx0
    · have hEx : E x = -(q * NA / ε * (x + xp)) := by
        rw [hEP x ⟨hx.1, hx0⟩]
        ring
      have hnn : 0 ≤ q * NA / ε * (x + xp) := mul_nonneg hk.le (by linarith [hx.1])
      rw [hEx, abs_neg, abs_of_nonneg hnn]
      nlinarith
    · have hEx : E x = -(q * ND / ε * (xn - x)) := by
        rw [hEN x ⟨hx0, hx.2⟩]
        ring
      have hnn : 0 ≤ q * ND / ε * (xn - x) := mul_nonneg hm.le (by linarith [hx.2])
      have hpeak : q * ND / ε * xn = q * NA / ε * xp := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_assoc, ← hNeut]
      rw [hEx, abs_neg, abs_of_nonneg hnn, ← hpeak]
      nlinarith
  · rw [habs0]
    unfold depletionMaxField
    have hrad : 2 * q * NA * ND * (Vbi - V) / (ε * (NA + ND)) = (q * NA / ε * xp) ^ 2 := by
      rw [hU, hxnEq]
      field_simp
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  · unfold depletionCharge
    have hrad : 2 * q * ε * NA * ND * (Vbi - V) / (NA + ND) = (q * NA * xp) ^ 2 := by
      rw [hU, hxnEq]
      field_simp
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]

/-- **Depletion capacitance.** For `V < V_bi` the depletion charge decreases with bias at the
rate `C = ε / W`: `dQ/dV = −C`. -/
theorem depletionCharge_hasDerivAt (q NA ND ε Vbi V : ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hBias : V < Vbi) :
    HasDerivAt (fun v => depletionCharge q NA ND ε (Vbi - v))
      (-depletionCapacitance q NA ND ε (Vbi - V)) V := by
  have hU : 0 < Vbi - V := sub_pos.mpr hBias
  have hin : HasDerivAt (fun v => 2 * q * ε * NA * ND * (Vbi - v) / (NA + ND))
      (2 * q * ε * NA * ND * (-1) / (NA + ND)) V :=
    (((hasDerivAt_id' V).const_sub Vbi).const_mul (2 * q * ε * NA * ND)).div_const (NA + ND)
  have hpos : 0 < 2 * q * ε * NA * ND * (Vbi - V) / (NA + ND) := by positivity
  have hs := hin.sqrt hpos.ne'
  have hwpos : 0 < 2 * ε * (Vbi - V) * (NA + ND) / (q * NA * ND) := by positivity
  set A := Real.sqrt (2 * q * ε * NA * ND * (Vbi - V) / (NA + ND)) with hAdef
  set B := Real.sqrt (2 * ε * (Vbi - V) * (NA + ND) / (q * NA * ND)) with hBdef
  have hApos : 0 < A := Real.sqrt_pos.mpr hpos
  have hAB : A * B = 2 * ε * (Vbi - V) := by
    rw [hAdef, hBdef, ← Real.sqrt_mul hpos.le]
    have hprod : 2 * q * ε * NA * ND * (Vbi - V) / (NA + ND) *
        (2 * ε * (Vbi - V) * (NA + ND) / (q * NA * ND)) = (2 * ε * (Vbi - V)) ^ 2 := by
      field_simp
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hA2 : A ^ 2 = 2 * q * ε * NA * ND * (Vbi - V) / (NA + ND) := Real.sq_sqrt hpos.le
  have hB : B = 2 * ε * (Vbi - V) / A := by
    rw [eq_div_iff hApos.ne']
    linarith
  unfold depletionCharge depletionCapacitance depletionWidth
  convert hs using 1
  rw [← hBdef, hB]
  field_simp
  rw [hA2]
  field_simp

/-- **Mott–Schottky law.** `1/C² = 2 (V_bi − V)(N_A + N_D)/(q ε N_A N_D)`, linear in the bias, so
`C ∝ (V_bi − V)^{−1/2}`. -/
theorem depletionCapacitance_inv_sq (q NA ND ε Vbi V : ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hBias : V < Vbi) :
    1 / depletionCapacitance q NA ND ε (Vbi - V) ^ 2 =
      2 * (Vbi - V) * (NA + ND) / (q * ε * NA * ND) := by
  have hU : 0 < Vbi - V := sub_pos.mpr hBias
  unfold depletionCapacitance depletionWidth
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

end Coelestis.MaterialsResponse
