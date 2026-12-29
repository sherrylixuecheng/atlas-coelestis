import CoelestisStatements.Elasticity.EshelbyKelvinVolumeKernel

/-!
# EA-14 · Off-pole derivatives of the scalar Kelvin kernels

The first Newtonian and first three radius derivatives have their
explicit Cartesian formulas away from the pole.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The first derivative of the normalized Newtonian kernel away from the pole. -/
noncomputable def eshelbyKelvinNewtonFirst (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (-x i * kelvinInvRadius x ^ 3)

/-- The first derivative of the normalized radius kernel away from the pole. -/
noncomputable def eshelbyKelvinRadiusFirst (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ * (x i * kelvinInvRadius x)

/-- The second derivative of the normalized radius kernel away from the pole. -/
noncomputable def eshelbyKelvinRadiusSecond (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ * (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * kelvinInvRadius x -
    x i * x j * kelvinInvRadius x ^ 3)

/-- The third derivative of the normalized radius kernel away from the pole. -/
noncomputable def eshelbyKelvinRadiusThird (i j k : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  let d := fun a b : Fin 3 => ((Pi.single b (1 : ℝ) : Fin 3 → ℝ) a)
  let w := kelvinInvRadius x
  let C := -(8 * Real.pi)⁻¹
  C * (-(d i j * x k + d i k * x j + d j k * x i) * w ^ 3 +
    3 * x i * x j * x k * w ^ 5)

/-- The off-pole data for one Cartesian derivative of the actual normalized Newtonian kernel. -/
theorem eshelby_kelvin_newton_first_data (i : Fin 3) :
    ContinuousOn eshelbyKelvinNewtonKernel ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinNewtonFirst i) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      Function.Even eshelbyKelvinNewtonKernel ∧ Function.Odd (eshelbyKelvinNewtonFirst i) ∧
      ∀ x : Fin 3 → ℝ, x ≠ 0 →
        HasDerivAt (fun t : ℝ => eshelbyKelvinNewtonKernel (kelvinTranslate x i t))
          (eshelbyKelvinNewtonFirst i x) 0 := by
  sorry

/-- The first three off-pole derivatives of the actual radius kernel and their parity data. -/
theorem eshelby_kelvin_radius_third_data (i j k : Fin 3) :
    ContinuousOn eshelbyKelvinRadiusKernel ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinRadiusFirst i) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinRadiusSecond i j) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinRadiusThird i j k) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      Function.Even eshelbyKelvinRadiusKernel ∧ Function.Odd (eshelbyKelvinRadiusThird i j k) ∧
      ∀ x : Fin 3 → ℝ, x ≠ 0 →
        HasDerivAt (fun t : ℝ => eshelbyKelvinRadiusKernel (kelvinTranslate x i t))
          (eshelbyKelvinRadiusFirst i x) 0 ∧
        HasDerivAt (fun t : ℝ => eshelbyKelvinRadiusFirst i (kelvinTranslate x j t))
          (eshelbyKelvinRadiusSecond i j x) 0 ∧
        HasDerivAt (fun t : ℝ => eshelbyKelvinRadiusSecond i j (kelvinTranslate x k t))
          (eshelbyKelvinRadiusThird i j k x) 0 := by
  sorry

end Coelestis.Elasticity
