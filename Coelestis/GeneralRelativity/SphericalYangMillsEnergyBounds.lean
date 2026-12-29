import EYMStress
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Dominant pressure bounds for the reduced magnetic Yang–Mills stress (GR-42)

The imported spherical stress components can be written using two independent
nonnegative squares. This gives both radial and tangential principal-pressure
bounds, and identifies precisely when the lower radial bound is saturated.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The reduced Yang–Mills pressures obey the dominant inequalities, with sharp radial saturation. -/
theorem spherical_yang_mills_principal_pressure_bounds (g W W₁ r : ℝ)
    (hg : g ≠ 0) (hr : r ≠ 0) :
    let ρ := CFT.EYM.rho g W W₁ r
    let pᵣ := CFT.EYM.pr g W W₁ r
    let pₜ := CFT.EYM.pT g W W₁ r
    0 ≤ ρ ∧ |pᵣ| ≤ ρ ∧ |pₜ| ≤ ρ ∧ (pᵣ = -ρ ↔ W₁ = 0) := by
  obtain ⟨hρ, hRad, hTan, _⟩ := CFT.EYM.ym_stress g W W₁ r hg hr
  dsimp only
  rw [hρ, hRad, hTan]
  let a := W₁ ^ 2 / r ^ 2
  let b := (1 - W ^ 2) ^ 2 / (2 * r ^ 4)
  change 0 ≤ (a + b) / g ^ 2 ∧ |(a - b) / g ^ 2| ≤ (a + b) / g ^ 2 ∧
    |b / g ^ 2| ≤ (a + b) / g ^ 2 ∧ ((a - b) / g ^ 2 = -((a + b) / g ^ 2) ↔ W₁ = 0)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hG := sq_pos_of_ne_zero hg
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hG, div_le_div_iff_of_pos_right hG]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (div_nonneg hb hG.le), div_le_div_iff_of_pos_right hG]
    linarith
  · rw [← neg_div, div_left_inj₀ hG.ne']
    constructor
    · intro h
      have hzero : a = 0 := by linarith
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hr))
    · intro h
      have : a = 0 := by simp [a, h]
      simp [this]

-- ==== appended: R-GR03-GR32 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Reduced stress from the gauge potential (GR-32, restore)

Theory: for the static, spherically symmetric, purely magnetic `SU(2)` Yang–Mills potential
(abelian gauge) `A = W(r) τ₁ dθ + (W(r) sin θ τ₂ + cos θ τ₃) dφ`, the field strength
`F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` has the components `F_rθ = W′ τ₁`, `F_rφ = W′ sin θ τ₂`,
`F_θφ = −(1 − W²) sin θ τ₃`. In the orthonormal frame of the static spherically symmetric metric
`ds² = −α dt² + β dr² + r² (dθ² + sin²θ dφ²)`, the Yang–Mills stress tensor
`T_ab = (1/g²)(F̂_ac · F̂_b^c − ¼ η_ab F̂_cd · F̂^cd)` is diagonal with energy density, radial and
tangential pressures equal to the imported reduced formulas `CFT.EYM.rho`, `CFT.EYM.pr` and
`CFT.EYM.pT` at `W₁ = W′/√β` (so `W₁` is the frame derivative `e_r̂(W)`), and the Lagrangian
density `−(1/(4g²)) F̂_ab · F̂^ab` is `−ρ`.

Setting and assumptions: `su(2)` is `Fin 3 → ℝ` in a basis `τ₁, τ₂, τ₃` with
`[τ_i, τ_j] = ε_ijk τ_k` (the cross product) and invariant inner product the dot product (for
`τ_k = −i σ_k / 2` this is `−2 tr(XY)`; the matrix realization is not formalized). Coordinates
`(t, r, θ, φ)`; `W` differentiable at `r` with derivative `W′`; `r ≠ 0`, `sin θ ≠ 0`, `β > 0`.
Partial derivatives are derivatives of coordinate slices.

Not covered: the derivation of `T_ab` as the metric variation `−(2/√−g) δS/δg^ab` of the
Yang–Mills action (the canonical formula above is the definition used); the Einstein–Yang–Mills
field equations and any of their solutions (the cap and neck profiles of GR-32.2–GR-32.3 are not
shown to solve them); the gauge transformation to the `τ_r, τ_θ, τ_φ` frame of the source.
-/

section ReducedStress

open Real Matrix

/-- Partial derivative `∂_μ f(x)` of an `su(2)`-valued function of the coordinates
`(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`: the derivative of the coordinate slice through `x`. -/
noncomputable def coordPartialSU2 (f : (Fin 4 → ℝ) → Fin 3 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  deriv (fun s => f (Function.update x μ s)) (x μ)

/-- Static, spherically symmetric, purely magnetic `SU(2)` potential in the abelian gauge:
`A_t = A_r = 0`, `A_θ = W(r) τ₁`, `A_φ = W(r) sin θ τ₂ + cos θ τ₃`, with `su(2)` written in the
basis `τ₁, τ₂, τ₃` where `[τ_i, τ_j] = ε_ijk τ_k` (the cross product on `Fin 3 → ℝ`). -/
noncomputable def sphericalMagneticPotential (W : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![0, 0, W (x 1) • ![1, 0, 0], (W (x 1) * Real.sin (x 2)) • ![0, 1, 0] + Real.cos (x 2) • ![0, 0, 1]]

/-- Yang–Mills field strength `F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]`. -/
noncomputable def yangMillsFieldStrength (A : (Fin 4 → ℝ) → Fin 4 → Fin 3 → ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : Fin 3 → ℝ :=
  coordPartialSU2 (fun y => A y ν) μ x - coordPartialSU2 (fun y => A y μ) ν x + A x μ ⨯₃ A x ν

/-- Components in the orthonormal frame `e_a = ∂_a / h_a` of a diagonal metric with scale
factors `h`: `F̂_ab = F_ab / (h_a h_b)`. -/
noncomputable def orthonormalComponents (h : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (a b : Fin 4) : Fin 3 → ℝ :=
  (h a * h b)⁻¹ • F a b

/-- Minkowski metric `η = diag(−1, 1, 1, 1)` of the orthonormal frame. -/
def frameMinkowski (a : Fin 4) : ℝ := if a = 0 then -1 else 1

/-- Yang–Mills Lagrangian density `−(1/(4g²)) F̂_ab · F̂^ab` in an orthonormal frame. -/
noncomputable def yangMillsLagrangian (g : ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ) : ℝ :=
  -(1 / (4 * g ^ 2)) * ∑ c, ∑ d, frameMinkowski c * frameMinkowski d * (F c d ⬝ᵥ F c d)

/-- Yang–Mills stress tensor `T_ab = (1/g²)(F̂_ac · F̂_b^c − ¼ η_ab F̂_cd · F̂^cd)` in an
orthonormal frame. -/
noncomputable def yangMillsStress (g : ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ) (a b : Fin 4) : ℝ :=
  (1 / g ^ 2) * (∑ c, frameMinkowski c * (F a c ⬝ᵥ F b c) -
    (1 / 4) * (if a = b then frameMinkowski a else 0) *
      ∑ c, ∑ d, frameMinkowski c * frameMinkowski d * (F c d ⬝ᵥ F c d))

/-- Field strength of the spherical magnetic ansatz: `F_rθ = W′ τ₁`, `F_rφ = W′ sin θ τ₂`,
`F_θφ = −(1 − W²) sin θ τ₃`, all other components vanish or follow by antisymmetry. -/
theorem sphericalMagnetic_fieldStrength (W : ℝ → ℝ) (W' : ℝ) (x : Fin 4 → ℝ)
    (hW : HasDerivAt W W' (x 1)) :
    yangMillsFieldStrength (sphericalMagneticPotential W) x =
      ![![0, 0, 0, 0],
        ![0, 0, W' • ![1, 0, 0], (W' * Real.sin (x 2)) • ![0, 1, 0]],
        ![0, -(W' • ![1, 0, 0]), 0, (-(1 - W (x 1) ^ 2) * Real.sin (x 2)) • ![0, 0, 1]],
        ![0, -((W' * Real.sin (x 2)) • ![0, 1, 0]),
          -((-(1 - W (x 1) ^ 2) * Real.sin (x 2)) • ![0, 0, 1]), 0]] := by
  -- partial derivatives of the potential components
  have hP : ∀ μ ν : Fin 4, coordPartialSU2 (fun y => sphericalMagneticPotential W y ν) μ x =
      ![![0, 0, 0, 0],
        ![0, 0, W' • ![1, 0, 0], (W' * Real.sin (x 2)) • ![0, 1, 0]],
        ![0, 0, 0, (W (x 1) * Real.cos (x 2)) • ![0, 1, 0] - Real.sin (x 2) • ![0, 0, 1]],
        ![0, 0, 0, 0]] μ ν := by
    intro μ ν
    have h2r : HasDerivAt (fun s => W s • (![1, 0, 0] : Fin 3 → ℝ)) (W' • ![1, 0, 0]) (x 1) :=
      hW.smul_const _
    have h3r : HasDerivAt (fun s => (W s * Real.sin (x 2)) • (![0, 1, 0] : Fin 3 → ℝ) +
        Real.cos (x 2) • (![0, 0, 1] : Fin 3 → ℝ)) ((W' * Real.sin (x 2)) • ![0, 1, 0]) (x 1) := by
      simpa using ((hW.mul_const (Real.sin (x 2))).smul_const (![0, 1, 0] : Fin 3 → ℝ)).add_const
        (Real.cos (x 2) • (![0, 0, 1] : Fin 3 → ℝ))
    have h3θ : HasDerivAt (fun s => (W (x 1) * Real.sin s) • (![0, 1, 0] : Fin 3 → ℝ) +
        Real.cos s • (![0, 0, 1] : Fin 3 → ℝ))
        ((W (x 1) * Real.cos (x 2)) • ![0, 1, 0] - Real.sin (x 2) • ![0, 0, 1]) (x 2) := by
      have := (((Real.hasDerivAt_sin (x 2)).const_mul (W (x 1))).smul_const
        (![0, 1, 0] : Fin 3 → ℝ)).add ((Real.hasDerivAt_cos (x 2)).smul_const
        (![0, 0, 1] : Fin 3 → ℝ))
      convert this using 1
      rw [neg_smul, sub_eq_add_neg]
    have e2r : (fun s => (![W s, 0, 0] : Fin 3 → ℝ)) = fun s => W s • ![1, 0, 0] := by
      funext s; simp
    have e3r : (fun s => (![0, W s * Real.sin (x 2), Real.cos (x 2)] : Fin 3 → ℝ)) =
        fun s => (W s * Real.sin (x 2)) • ![0, 1, 0] + Real.cos (x 2) • ![0, 0, 1] := by
      funext s; simp
    have e3θ : (fun s => (![0, W (x 1) * Real.sin s, Real.cos s] : Fin 3 → ℝ)) =
        fun s => (W (x 1) * Real.sin s) • ![0, 1, 0] + Real.cos s • ![0, 0, 1] := by
      funext s; simp
    fin_cases μ <;> fin_cases ν <;>
      simp [coordPartialSU2, sphericalMagneticPotential, Function.update]
    · rw [e2r, h2r.deriv]; simp
    · rw [e3r, h3r.deriv]; simp
    · rw [e3θ, h3θ.deriv]; simp
  funext μ ν
  simp only [yangMillsFieldStrength, hP]
  fin_cases μ <;> fin_cases ν <;> funext i <;> fin_cases i <;>
    simp [sphericalMagneticPotential, cross_apply] <;> ring


/-- Static magnetic Yang–Mills stress of the spherical ansatz in the orthonormal frame of
`ds² = −α dt² + β dr² + r² (dθ² + sin²θ dφ²)`: the energy density, radial and tangential
pressures are the reduced formulas `ρ`, `p_r`, `p_T` with `W₁ = W′/√β`, the stress is diagonal,
and the Lagrangian density is `−ρ`. -/
theorem sphericalMagnetic_yangMills_stress (g α β : ℝ) (W : ℝ → ℝ) (W' : ℝ) (x : Fin 4 → ℝ)
    (hW : HasDerivAt W W' (x 1)) (hβ : 0 < β) (hr : x 1 ≠ 0)
    (hθ : Real.sin (x 2) ≠ 0) :
    let F := orthonormalComponents ![√α, √β, x 1, x 1 * Real.sin (x 2)]
      (yangMillsFieldStrength (sphericalMagneticPotential W) x)
    yangMillsStress g F 0 0 = CFT.EYM.rho g (W (x 1)) (W' / √β) (x 1) ∧
    yangMillsStress g F 1 1 = CFT.EYM.pr g (W (x 1)) (W' / √β) (x 1) ∧
    yangMillsStress g F 2 2 = CFT.EYM.pT g (W (x 1)) (W' / √β) (x 1) ∧
    yangMillsStress g F 3 3 = CFT.EYM.pT g (W (x 1)) (W' / √β) (x 1) ∧
    (∀ a b, a ≠ b → yangMillsStress g F a b = 0) ∧
    yangMillsLagrangian g F = -CFT.EYM.rho g (W (x 1)) (W' / √β) (x 1) := by
  intro F
  set a : ℝ := W' / (√β * x 1) with ha
  set b : ℝ := -(1 - W (x 1) ^ 2) / x 1 ^ 2 with hb
  have hF : F = ![![0, 0, 0, 0], ![0, 0, a • ![1, 0, 0], a • ![0, 1, 0]],
      ![0, -(a • ![1, 0, 0]), 0, b • ![0, 0, 1]],
      ![0, -(a • ![0, 1, 0]), -(b • ![0, 0, 1]), 0]] := by
    simp only [F, sphericalMagnetic_fieldStrength W W' x hW]
    funext i j
    fin_cases i <;> fin_cases j <;> funext k <;> fin_cases k <;> simp [orthonormalComponents, a, b] <;>
      field_simp
  have hRow : ∀ i j : Fin 4, ∑ c, frameMinkowski c * (F i c ⬝ᵥ F j c) =
      ![![0, 0, 0, 0], ![0, 2 * a ^ 2, 0, 0], ![0, 0, a ^ 2 + b ^ 2, 0],
        ![0, 0, 0, a ^ 2 + b ^ 2]] i j := by
    intro i j
    rw [hF]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, frameMinkowski, dotProduct, Fin.sum_univ_three] <;> ring
  have hSum : ∑ c, ∑ d, frameMinkowski c * frameMinkowski d * (F c d ⬝ᵥ F c d) =
      2 * (2 * a ^ 2 + b ^ 2) := by
    rw [hF]
    simp [Fin.sum_univ_four, frameMinkowski, dotProduct, Fin.sum_univ_three]
    ring
  have hW1 : W' / √β / x 1 = a := by rw [ha, div_div]
  have hW0 : ((1 - W (x 1) ^ 2) / x 1 ^ 2) ^ 2 = b ^ 2 := by rw [hb, neg_div, neg_sq]
  have hη0 : frameMinkowski 0 = -1 := by simp [frameMinkowski]
  have hη1 : frameMinkowski 1 = 1 := by simp [frameMinkowski]
  have hη2 : frameMinkowski 2 = 1 := by simp [frameMinkowski]
  have hη3 : frameMinkowski 3 = 1 := by simp [frameMinkowski]
  have hR0 : ∑ c, frameMinkowski c * (F 0 c ⬝ᵥ F 0 c) = 0 := by rw [hRow]; simp
  have hR1 : ∑ c, frameMinkowski c * (F 1 c ⬝ᵥ F 1 c) = 2 * a ^ 2 := by rw [hRow]; simp
  have hR2 : ∑ c, frameMinkowski c * (F 2 c ⬝ᵥ F 2 c) = a ^ 2 + b ^ 2 := by rw [hRow]; simp
  have hR3 : ∑ c, frameMinkowski c * (F 3 c ⬝ᵥ F 3 c) = a ^ 2 + b ^ 2 := by rw [hRow]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yangMillsStress, hR0, hSum, ite_eq_left rfl, hη0, CFT.EYM.rho, hW1, hW0]
    ring
  · rw [yangMillsStress, hR1, hSum, ite_eq_left rfl, hη1, CFT.EYM.pr, hW1, hW0]
    ring
  · rw [yangMillsStress, hR2, hSum, ite_eq_left rfl, hη2, CFT.EYM.pT, hW1, hW0]
    ring
  · rw [yangMillsStress, hR3, hSum, ite_eq_left rfl, hη3, CFT.EYM.pT, hW1, hW0]
    ring
  · intro i j hij
    rw [yangMillsStress, hRow, ite_eq_right hij]
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp
  · rw [yangMillsLagrangian, hSum, CFT.EYM.rho, hW1, hW0]
    ring

end ReducedStress

end Coelestis.GeneralRelativity
