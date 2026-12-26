import Mathlib
import Coelestis.Plasma.GradShafranovLocal

/-!
# Grad–Shafranov equation from the Cartesian axisymmetric field (PL-29)

**Theory.** An axisymmetric magnetostatic equilibrium `J × B = ∇p`, `μ J = ∇ × B`, with
`B = ∇ψ × ∇φ + F(ψ) ∇φ`, satisfies the Grad–Shafranov equation
`Δ*ψ + F F′ + μ R² p′ = 0` with `Δ*ψ = ψ_RR − ψ_R / R + ψ_ZZ`.

**Setting and assumptions.** Cartesian space `ℝ³` away from the axis (`R = √(x₀² + x₁²) > 0`).
The flux `ψ(R, Z)` is a C² function of the meridional coordinates (`hψ`); the toroidal function
`F` and the pressure profile `p` are differentiable with derivatives `F′`, `p′` (`hF`, `hp`); the
permeability is positive. The field is defined on Cartesian space from `ψ` and `F`
(`axisymField`): `B = (−ψ_Z/R) e_R + (F(ψ)/R) e_φ + (ψ_R/R) e_Z`. Its curl and the pressure
gradient are taken with classical Cartesian partial derivatives (`partialDeriv3`, `partialCurl3`),
computed here by the chain rule through `R = √(x₀² + x₁²)`; nothing about them is supplied.

**Derived here.**
* `partialCurl3_axisymField`: `∇ × B = F′ B_pol − (Δ*ψ / R) e_φ` in Cartesian components.
* `gradShafranov_cartesian_iff`: at a regular flux point (`∇ψ ≠ 0`) the three Cartesian components
  of `μ⁻¹ (∇ × B) × B = ∇(p ∘ ψ)` hold iff the Grad–Shafranov equation holds there. This removes
  PL-29's supplied cylindrical field and curl jets.

**Not covered.** Global flux surfaces, the axis `R = 0`, critical points of `ψ`, the existence of
`F` and `p` as flux functions (PL-39), and the boundary-value problem.

Catalogue id: PL-29. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Plasma

/-- Cylindrical radius `√(x₀² + x₁²)` of a Cartesian point. -/
noncomputable def cylRadius (x : Fin 3 → ℝ) : ℝ := √(x 0 ^ 2 + x 1 ^ 2)

/-- Radial derivative `ψ_R` of a flux function of `(R, Z)`. -/
noncomputable def fluxDerivR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q (1, 0)

/-- Vertical derivative `ψ_Z` of a flux function of `(R, Z)`. -/
noncomputable def fluxDerivZ (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q (0, 1)

/-- Classical partial derivative `∂ⱼ G (x)` along the `j`-th Cartesian axis. -/
noncomputable def partialDeriv3 (G : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  deriv (fun t => G (Function.update x j t)) (x j)

/-- Cartesian curl from classical partial derivatives. -/
noncomputable def partialCurl3 (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv3 (fun y => B y 2) x 1 - partialDeriv3 (fun y => B y 1) x 2,
    partialDeriv3 (fun y => B y 0) x 2 - partialDeriv3 (fun y => B y 2) x 0,
    partialDeriv3 (fun y => B y 1) x 0 - partialDeriv3 (fun y => B y 0) x 1]

/-- `x`-component `(−ψ_Z x₀ − F(ψ) x₁) / R²` of the axisymmetric field. -/
noncomputable def axisymFieldX (ψ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (-fluxDerivZ ψ (cylRadius y, y 2) * y 0 - F (ψ (cylRadius y, y 2)) * y 1) / cylRadius y ^ 2

/-- `y`-component `(−ψ_Z x₁ + F(ψ) x₀) / R²` of the axisymmetric field. -/
noncomputable def axisymFieldY (ψ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (-fluxDerivZ ψ (cylRadius y, y 2) * y 1 + F (ψ (cylRadius y, y 2)) * y 0) / cylRadius y ^ 2

/-- `z`-component `ψ_R / R` of the axisymmetric field. -/
noncomputable def axisymFieldZ (ψ : ℝ × ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  fluxDerivR ψ (cylRadius y, y 2) / cylRadius y

/-- The axisymmetric field `B = ∇ψ × ∇φ + F(ψ) ∇φ` in Cartesian components. -/
noncomputable def axisymField (ψ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![axisymFieldX ψ F y, axisymFieldY ψ F y, axisymFieldZ ψ y]

private lemma hasDerivAt_radial (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) {s : ℝ → ℝ}
    {s' t₀ : ℝ} (z : ℝ) (hs : HasDerivAt s s' t₀) (hpos : 0 < s t₀) :
    HasDerivAt (fun t => g (√(s t), z))
      (fderiv ℝ g (√(s t₀), z) (1, 0) * (s' / (2 * √(s t₀)))) t₀ := by
  have hsq : HasDerivAt (fun t => √(s t)) (s' / (2 * √(s t₀))) t₀ := hs.sqrt hpos.ne'
  have hp : HasDerivAt (fun t => (√(s t), z)) (s' / (2 * √(s t₀)), (0 : ℝ)) t₀ :=
    hsq.prodMk (hasDerivAt_const t₀ z)
  have hc := (hg (√(s t₀), z)).hasFDerivAt.comp_hasDerivAt t₀ hp
  have hv : ((s' / (2 * √(s t₀)), (0 : ℝ)) : ℝ × ℝ) =
      (s' / (2 * √(s t₀))) • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [hv, map_smul, smul_eq_mul, mul_comm] at hc
  exact hc

private lemma hasDerivAt_vertical (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (R z : ℝ) :
    HasDerivAt (fun t => g (R, t)) (fderiv ℝ g (R, z) (0, 1)) z := by
  have hp : HasDerivAt (fun t => (R, t)) ((0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z R).prodMk (hasDerivAt_id z)
  exact (hg (R, z)).hasFDerivAt.comp_hasDerivAt z hp

private lemma flux_differentiable (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    Differentiable ℝ ψ ∧ Differentiable ℝ (fluxDerivR ψ) ∧ Differentiable ℝ (fluxDerivZ ψ) := by
  have hdF : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine ⟨hψ.differentiable (by norm_num), fun q => ?_, fun q => ?_⟩
  · exact (hdF q).clm_apply (differentiableAt_const _)
  · exact (hdF q).clm_apply (differentiableAt_const _)

/-- The six Cartesian partial derivatives of the axisymmetric field entering its curl. -/
private lemma axisymField_partials (ψ : ℝ × ℝ → ℝ) (F F' : ℝ → ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ∀ s, HasDerivAt F (F' s) s) (hD : 0 < x 0 ^ 2 + x 1 ^ 2) :
    let R := √(x 0 ^ 2 + x 1 ^ 2)
    let q : ℝ × ℝ := (R, x 2)
    partialDeriv3 (fun y => axisymField ψ F y 2) x 1 =
        (fderiv ℝ (fluxDerivR ψ) q (1, 0) * (2 * x 1 / (2 * R)) * R -
          fluxDerivR ψ q * (2 * x 1 / (2 * R))) / R ^ 2 ∧
      partialDeriv3 (fun y => axisymField ψ F y 1) x 2 =
        (-fderiv ℝ (fluxDerivZ ψ) q (0, 1) * x 1 + F' (ψ q) * fluxDerivZ ψ q * x 0) /
          (x 0 ^ 2 + x 1 ^ 2) ∧
      partialDeriv3 (fun y => axisymField ψ F y 0) x 2 =
        (-fderiv ℝ (fluxDerivZ ψ) q (0, 1) * x 0 - F' (ψ q) * fluxDerivZ ψ q * x 1) /
          (x 0 ^ 2 + x 1 ^ 2) ∧
      partialDeriv3 (fun y => axisymField ψ F y 2) x 0 =
        (fderiv ℝ (fluxDerivR ψ) q (1, 0) * (2 * x 0 / (2 * R)) * R -
          fluxDerivR ψ q * (2 * x 0 / (2 * R))) / R ^ 2 ∧
      partialDeriv3 (fun y => axisymField ψ F y 1) x 0 =
        ((-(fderiv ℝ (fluxDerivZ ψ) q (1, 0) * (2 * x 0 / (2 * R))) * x 1 +
            (F' (ψ q) * (fluxDerivR ψ q * (2 * x 0 / (2 * R))) * x 0 + F (ψ q) * 1)) *
              (x 0 ^ 2 + x 1 ^ 2) -
            (-fluxDerivZ ψ q * x 1 + F (ψ q) * x 0) * (2 * x 0)) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 ∧
      partialDeriv3 (fun y => axisymField ψ F y 0) x 1 =
        ((-(fderiv ℝ (fluxDerivZ ψ) q (1, 0) * (2 * x 1 / (2 * R))) * x 0 -
            (F' (ψ q) * (fluxDerivR ψ q * (2 * x 1 / (2 * R))) * x 1 + F (ψ q) * 1)) *
              (x 0 ^ 2 + x 1 ^ 2) -
            (-fluxDerivZ ψ q * x 0 - F (ψ q) * x 1) * (2 * x 1)) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  intro R q
  obtain ⟨hd0, hdR, hdZ⟩ := flux_differentiable ψ hψ
  have hRpos : 0 < R := Real.sqrt_pos.2 hD
  have hu01 : ∀ t : ℝ, Function.update x 0 t 1 = x 1 := fun t =>
    Function.update_of_ne (by decide) _ _
  have hu02 : ∀ t : ℝ, Function.update x 0 t 2 = x 2 := fun t =>
    Function.update_of_ne (by decide) _ _
  have hu10 : ∀ t : ℝ, Function.update x 1 t 0 = x 0 := fun t =>
    Function.update_of_ne (by decide) _ _
  have hu12 : ∀ t : ℝ, Function.update x 1 t 2 = x 2 := fun t =>
    Function.update_of_ne (by decide) _ _
  have hu20 : ∀ t : ℝ, Function.update x 2 t 0 = x 0 := fun t =>
    Function.update_of_ne (by decide) _ _
  have hu21 : ∀ t : ℝ, Function.update x 2 t 1 = x 1 := fun t =>
    Function.update_of_ne (by decide) _ _
  have hs0 : HasDerivAt (fun t => t ^ 2 + x 1 ^ 2) (2 * x 0) (x 0) := by
    simpa using (hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)
  have hs1 : HasDerivAt (fun t => x 0 ^ 2 + t ^ 2) (2 * x 1) (x 1) := by
    simpa using (hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)
  -- radial pieces along the first two axes
  have r0ψ := hasDerivAt_radial ψ hd0 (x 2) hs0 hD
  have r0R := hasDerivAt_radial (fluxDerivR ψ) hdR (x 2) hs0 hD
  have r0Z := hasDerivAt_radial (fluxDerivZ ψ) hdZ (x 2) hs0 hD
  have r1ψ := hasDerivAt_radial ψ hd0 (x 2) hs1 hD
  have r1R := hasDerivAt_radial (fluxDerivR ψ) hdR (x 2) hs1 hD
  have r1Z := hasDerivAt_radial (fluxDerivZ ψ) hdZ (x 2) hs1 hD
  have sq0 : HasDerivAt (fun t => √(t ^ 2 + x 1 ^ 2)) (2 * x 0 / (2 * R)) (x 0) :=
    hs0.sqrt hD.ne'
  have sq1 : HasDerivAt (fun t => √(x 0 ^ 2 + t ^ 2)) (2 * x 1 / (2 * R)) (x 1) :=
    hs1.sqrt hD.ne'
  have vψ := hasDerivAt_vertical ψ hd0 R (x 2)
  have vZ := hasDerivAt_vertical (fluxDerivZ ψ) hdZ R (x 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ∂₁ B_z
    have e : (fun t => axisymField ψ F (Function.update x 1 t) 2) =
        fun t => fluxDerivR ψ (√(x 0 ^ 2 + t ^ 2), x 2) / √(x 0 ^ 2 + t ^ 2) := by
      funext t
      show axisymFieldZ ψ (Function.update x 1 t) = _
      simp only [axisymFieldZ, cylRadius, Function.update_self, hu10, hu12]
    have c : HasDerivAt (fun t => fluxDerivR ψ (√(x 0 ^ 2 + t ^ 2), x 2) / √(x 0 ^ 2 + t ^ 2))
        _ (x 1) := r1R.div sq1 hRpos.ne'
    rw [partialDeriv3, e, c.deriv]
  · -- ∂₂ B_y
    have e : (fun t => axisymField ψ F (Function.update x 2 t) 1) =
        fun t => (-fluxDerivZ ψ (R, t) * x 1 + F (ψ (R, t)) * x 0) / (x 0 ^ 2 + x 1 ^ 2) := by
      funext t
      show axisymFieldY ψ F (Function.update x 2 t) = _
      simp only [axisymFieldY, cylRadius, Function.update_self, hu20, hu21]
      rw [Real.sq_sqrt hD.le]
    have hFv : HasDerivAt (fun t => F (ψ (R, t))) _ (x 2) := (hF _).comp (x 2) vψ
    have c : HasDerivAt
        (fun t => (-fluxDerivZ ψ (R, t) * x 1 + F (ψ (R, t)) * x 0) / (x 0 ^ 2 + x 1 ^ 2))
        _ (x 2) := ((vZ.neg.mul_const (x 1)).add (hFv.mul_const (x 0))).div_const _
    rw [partialDeriv3, e, c.deriv]
    simp only [fluxDerivZ, q]
  · -- ∂₂ B_x
    have e : (fun t => axisymField ψ F (Function.update x 2 t) 0) =
        fun t => (-fluxDerivZ ψ (R, t) * x 0 - F (ψ (R, t)) * x 1) / (x 0 ^ 2 + x 1 ^ 2) := by
      funext t
      show axisymFieldX ψ F (Function.update x 2 t) = _
      simp only [axisymFieldX, cylRadius, Function.update_self, hu20, hu21]
      rw [Real.sq_sqrt hD.le]
    have hFv : HasDerivAt (fun t => F (ψ (R, t))) _ (x 2) := (hF _).comp (x 2) vψ
    have c : HasDerivAt
        (fun t => (-fluxDerivZ ψ (R, t) * x 0 - F (ψ (R, t)) * x 1) / (x 0 ^ 2 + x 1 ^ 2))
        _ (x 2) := ((vZ.neg.mul_const (x 0)).sub (hFv.mul_const (x 1))).div_const _
    rw [partialDeriv3, e, c.deriv]
    simp only [fluxDerivZ, q]
  · -- ∂₀ B_z
    have e : (fun t => axisymField ψ F (Function.update x 0 t) 2) =
        fun t => fluxDerivR ψ (√(t ^ 2 + x 1 ^ 2), x 2) / √(t ^ 2 + x 1 ^ 2) := by
      funext t
      show axisymFieldZ ψ (Function.update x 0 t) = _
      simp only [axisymFieldZ, cylRadius, Function.update_self, hu01, hu02]
    have c : HasDerivAt (fun t => fluxDerivR ψ (√(t ^ 2 + x 1 ^ 2), x 2) / √(t ^ 2 + x 1 ^ 2))
        _ (x 0) := r0R.div sq0 hRpos.ne'
    rw [partialDeriv3, e, c.deriv]
  · -- ∂₀ B_y
    have e : (fun t => axisymField ψ F (Function.update x 0 t) 1) =
        fun t => (-fluxDerivZ ψ (√(t ^ 2 + x 1 ^ 2), x 2) * x 1 +
          F (ψ (√(t ^ 2 + x 1 ^ 2), x 2)) * t) / (t ^ 2 + x 1 ^ 2) := by
      funext t
      show axisymFieldY ψ F (Function.update x 0 t) = _
      simp only [axisymFieldY, cylRadius, Function.update_self, hu01, hu02]
      rw [Real.sq_sqrt (by positivity)]
    have hFr : HasDerivAt (fun t => F (ψ (√(t ^ 2 + x 1 ^ 2), x 2))) _ (x 0) :=
      (hF _).comp (x 0) r0ψ
    have c : HasDerivAt
        (fun t => (-fluxDerivZ ψ (√(t ^ 2 + x 1 ^ 2), x 2) * x 1 +
          F (ψ (√(t ^ 2 + x 1 ^ 2), x 2)) * t) / (t ^ 2 + x 1 ^ 2)) _ (x 0) :=
      ((r0Z.neg.mul_const (x 1)).add (hFr.mul (hasDerivAt_id' (x 0)))).div hs0 hD.ne'
    rw [partialDeriv3, e, c.deriv]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, fluxDerivR, q, R]
  · -- ∂₁ B_x
    have e : (fun t => axisymField ψ F (Function.update x 1 t) 0) =
        fun t => (-fluxDerivZ ψ (√(x 0 ^ 2 + t ^ 2), x 2) * x 0 -
          F (ψ (√(x 0 ^ 2 + t ^ 2), x 2)) * t) / (x 0 ^ 2 + t ^ 2) := by
      funext t
      show axisymFieldX ψ F (Function.update x 1 t) = _
      simp only [axisymFieldX, cylRadius, Function.update_self, hu10, hu12]
      rw [Real.sq_sqrt (by positivity)]
    have hFr : HasDerivAt (fun t => F (ψ (√(x 0 ^ 2 + t ^ 2), x 2))) _ (x 1) :=
      (hF _).comp (x 1) r1ψ
    have c : HasDerivAt
        (fun t => (-fluxDerivZ ψ (√(x 0 ^ 2 + t ^ 2), x 2) * x 0 -
          F (ψ (√(x 0 ^ 2 + t ^ 2), x 2)) * t) / (x 0 ^ 2 + t ^ 2)) _ (x 1) :=
      ((r1Z.neg.mul_const (x 0)).sub (hFr.mul (hasDerivAt_id' (x 1)))).div hs1 hD.ne'
    rw [partialDeriv3, e, c.deriv]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, fluxDerivR, q, R]

/-- The three Cartesian partial derivatives of the pressure `p(ψ(R, Z))`. -/
private lemma pressure_partials (ψ : ℝ × ℝ → ℝ) (p p' : ℝ → ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hp : ∀ s, HasDerivAt p (p' s) s) (hD : 0 < x 0 ^ 2 + x 1 ^ 2) :
    let R := √(x 0 ^ 2 + x 1 ^ 2)
    let q : ℝ × ℝ := (R, x 2)
    partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 0 =
        p' (ψ q) * (fluxDerivR ψ q * (2 * x 0 / (2 * R))) ∧
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 1 =
        p' (ψ q) * (fluxDerivR ψ q * (2 * x 1 / (2 * R))) ∧
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 2 = p' (ψ q) * fluxDerivZ ψ q := by
  intro R q
  have hd0 := (flux_differentiable ψ hψ).1
  have hs0 : HasDerivAt (fun t => t ^ 2 + x 1 ^ 2) (2 * x 0) (x 0) := by
    simpa using (hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)
  have hs1 : HasDerivAt (fun t => x 0 ^ 2 + t ^ 2) (2 * x 1) (x 1) := by
    simpa using (hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun t => p (ψ (cylRadius (Function.update x 0 t), Function.update x 0 t 2))) =
        fun t => p (ψ (√(t ^ 2 + x 1 ^ 2), x 2)) := by
      funext t
      simp only [cylRadius, Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    have c : HasDerivAt (fun t => p (ψ (√(t ^ 2 + x 1 ^ 2), x 2))) _ (x 0) :=
      (hp _).comp (x 0) (hasDerivAt_radial ψ hd0 (x 2) hs0 hD)
    rw [partialDeriv3, e, c.deriv]
    simp only [fluxDerivR, q, R]
  · have e : (fun t => p (ψ (cylRadius (Function.update x 1 t), Function.update x 1 t 2))) =
        fun t => p (ψ (√(x 0 ^ 2 + t ^ 2), x 2)) := by
      funext t
      simp only [cylRadius, Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
    have c : HasDerivAt (fun t => p (ψ (√(x 0 ^ 2 + t ^ 2), x 2))) _ (x 1) :=
      (hp _).comp (x 1) (hasDerivAt_radial ψ hd0 (x 2) hs1 hD)
    rw [partialDeriv3, e, c.deriv]
    simp only [fluxDerivR, q, R]
  · have e : (fun t => p (ψ (cylRadius (Function.update x 2 t), Function.update x 2 t 2))) =
        fun t => p (ψ (R, t)) := by
      funext t
      simp only [cylRadius, Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), R]
    have c : HasDerivAt (fun t => p (ψ (R, t))) _ (x 2) :=
      (hp _).comp (x 2) (hasDerivAt_vertical ψ hd0 R (x 2))
    rw [partialDeriv3, e, c.deriv]
    simp only [fluxDerivZ, q]

/-- **Curl of the axisymmetric field.** Away from the axis,
`∇ × B = F′(ψ) B_pol − (Δ*ψ / R) e_φ`, written in Cartesian components. -/
theorem partialCurl3_axisymField (ψ : ℝ × ℝ → ℝ) (F F' : ℝ → ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ∀ s, HasDerivAt F (F' s) s) (hAxis : 0 < cylRadius x) :
    partialCurl3 (axisymField ψ F) x 0 =
        F' (ψ (cylRadius x, x 2)) * (-fluxDerivZ ψ (cylRadius x, x 2) * x 0 / cylRadius x ^ 2) +
          gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
            (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
            (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) * x 1 / cylRadius x ^ 2 ∧
      partialCurl3 (axisymField ψ F) x 1 =
        F' (ψ (cylRadius x, x 2)) * (-fluxDerivZ ψ (cylRadius x, x 2) * x 1 / cylRadius x ^ 2) -
          gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
            (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
            (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) * x 0 / cylRadius x ^ 2 ∧
      partialCurl3 (axisymField ψ F) x 2 =
        F' (ψ (cylRadius x, x 2)) * fluxDerivR ψ (cylRadius x, x 2) / cylRadius x := by
  have hD : 0 < x 0 ^ 2 + x 1 ^ 2 := Real.sqrt_pos.1 hAxis
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := axisymField_partials ψ F F' x hψ hF hD
  have hR : √(x 0 ^ 2 + x 1 ^ 2) = cylRadius x := rfl
  have hR2 : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hD.le
  have hRne : cylRadius x ≠ 0 := hAxis.ne'
  have hDne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hD.ne'
  simp only [hR] at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_⟩
  · show partialDeriv3 (fun y => axisymField ψ F y 2) x 1 -
      partialDeriv3 (fun y => axisymField ψ F y 1) x 2 = _
    rw [h1, h2, gradShafranovOperator, hR2]
    field_simp
    ring
  · show partialDeriv3 (fun y => axisymField ψ F y 0) x 2 -
      partialDeriv3 (fun y => axisymField ψ F y 2) x 0 = _
    rw [h3, h4, gradShafranovOperator, hR2]
    field_simp
    ring
  · show partialDeriv3 (fun y => axisymField ψ F y 1) x 0 -
      partialDeriv3 (fun y => axisymField ψ F y 0) x 1 = _
    rw [h5, h6]
    field_simp
    ring

/-- **Grad–Shafranov equation from Cartesian force balance.** Away from the axis and at a point
where `∇ψ ≠ 0`, the magnetostatic balance `μ⁻¹ (∇ × B) × B = ∇(p ∘ ψ)` of the axisymmetric field
holds in all three Cartesian components iff `Δ*ψ + F F′ + μ R² p′ = 0` there. -/
theorem gradShafranov_cartesian_iff (ψ : ℝ × ℝ → ℝ) (F F' p p' : ℝ → ℝ) (μ : ℝ)
    (x : Fin 3 → ℝ) (hψ : ContDiff ℝ 2 ψ) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hp : ∀ s, HasDerivAt p (p' s) s) (hμ : 0 < μ) (hAxis : 0 < cylRadius x)
    (hRegular : fluxDerivR ψ (cylRadius x, x 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius x, x 2) ≠ 0) :
    (∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) i =
        partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i) ↔
      gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
          (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
          (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) +
        F (ψ (cylRadius x, x 2)) * F' (ψ (cylRadius x, x 2)) +
        μ * cylRadius x ^ 2 * p' (ψ (cylRadius x, x 2)) = 0 := by
  have hD : 0 < x 0 ^ 2 + x 1 ^ 2 := Real.sqrt_pos.1 hAxis
  obtain ⟨hc0, hc1, hc2⟩ := partialCurl3_axisymField ψ F F' x hψ hF hAxis
  obtain ⟨hp0, hp1, hp2⟩ := pressure_partials ψ p p' x hψ hp hD
  have hR : √(x 0 ^ 2 + x 1 ^ 2) = cylRadius x := rfl
  simp only [hR] at hp0 hp1 hp2
  have hR2 : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hD.le
  have hRne : cylRadius x ≠ 0 := hAxis.ne'
  have hDne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hD.ne'
  have hμne : μ ≠ 0 := hμ.ne'
  set G := gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
      (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
      (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) +
    F (ψ (cylRadius x, x 2)) * F' (ψ (cylRadius x, x 2)) +
    μ * cylRadius x ^ 2 * p' (ψ (cylRadius x, x 2)) with hG
  set g0 := fluxDerivR ψ (cylRadius x, x 2) * (2 * x 0 / (2 * cylRadius x)) with hg0
  set g1 := fluxDerivR ψ (cylRadius x, x 2) * (2 * x 1 / (2 * cylRadius x)) with hg1
  set g2 := fluxDerivZ ψ (cylRadius x, x 2) with hg2
  have hd0 : crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) 0 -
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 0 = -(G / (μ * cylRadius x ^ 2)) * g0 := by
    show μ⁻¹ * partialCurl3 (axisymField ψ F) x 1 * axisymFieldZ ψ x -
      μ⁻¹ * partialCurl3 (axisymField ψ F) x 2 * axisymFieldY ψ F x -
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 0 = _
    rw [hc1, hc2, hp0, hG, hg0, axisymFieldZ, axisymFieldY, gradShafranovOperator, hR2]
    field_simp
    ring
  have hd1 : crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) 1 -
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 1 = -(G / (μ * cylRadius x ^ 2)) * g1 := by
    show μ⁻¹ * partialCurl3 (axisymField ψ F) x 2 * axisymFieldX ψ F x -
      μ⁻¹ * partialCurl3 (axisymField ψ F) x 0 * axisymFieldZ ψ x -
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 1 = _
    rw [hc2, hc0, hp1, hG, hg1, axisymFieldZ, axisymFieldX, gradShafranovOperator, hR2]
    field_simp
    ring
  have hd2 : crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) 2 -
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 2 = -(G / (μ * cylRadius x ^ 2)) * g2 := by
    show μ⁻¹ * partialCurl3 (axisymField ψ F) x 0 * axisymFieldY ψ F x -
      μ⁻¹ * partialCurl3 (axisymField ψ F) x 1 * axisymFieldX ψ F x -
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x 2 = _
    rw [hc0, hc1, hp2, hG, hg2, axisymFieldX, axisymFieldY, gradShafranovOperator, hR2]
    field_simp
    ring
  have hden : μ * cylRadius x ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have key : ∀ g : ℝ, g ≠ 0 → -(G / (μ * cylRadius x ^ 2)) * g = 0 → G = 0 := by
      intro g hg hzero
      have := (mul_eq_zero.1 hzero).resolve_right hg
      rw [neg_eq_zero, div_eq_zero_iff] at this
      exact this.resolve_right hden
    rcases hRegular with hRr | hZr
    · by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          intro hx1
          apply hDne
          rw [hx0, hx1]
          ring
        refine key g1 ?_ (by rw [← hd1, sub_eq_zero.2 (h 1)])
        exact mul_ne_zero hRr (div_ne_zero (mul_ne_zero two_ne_zero hx1)
          (mul_ne_zero two_ne_zero hRne))
      · refine key g0 ?_ (by rw [← hd0, sub_eq_zero.2 (h 0)])
        exact mul_ne_zero hRr (div_ne_zero (mul_ne_zero two_ne_zero hx0)
          (mul_ne_zero two_ne_zero hRne))
    · exact key g2 hZr (by rw [← hd2, sub_eq_zero.2 (h 2)])
  · intro hGz i
    have hzero : -(G / (μ * cylRadius x ^ 2)) = 0 := by rw [hGz]; simp
    fin_cases i
    · exact sub_eq_zero.1 (hd0.trans (by rw [hzero, zero_mul]))
    · exact sub_eq_zero.1 (hd1.trans (by rw [hzero, zero_mul]))
    · exact sub_eq_zero.1 (hd2.trans (by rw [hzero, zero_mul]))

end Coelestis.Plasma
