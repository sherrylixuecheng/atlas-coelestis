import Coelestis.SoftMatter.HelfrichClosedAtlas

/-!
# PS-20 · Moving-frame derivation of the Gaussian area density

In an oriented orthonormal frame e₁,e₂,n let X,Y be the components of the
two coordinate tangents, and let S = [[a,b],[b,c]] be the shape operator.
The normal components of the frame derivatives are the components of SX
and SY. Differentiate the two connection coefficients, cancel the common
mixed derivative, and obtain det(S) det(X,Y). The surface, frame and
Weingarten equations are geometric input; no curvature integral is assumed.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace
namespace Coelestis.SoftMatter

/-- Pointwise Gauss equation, with the two transverse derivatives expressed
as derivatives of vector-valued curves through the chart point. -/
theorem helfrich_frame_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e₁ e₂ n U : H) (h₂₁ : ⟪e₂, e₁⟫_ℝ = 0) (h₂n : ⟪e₂, n⟫_ℝ = 0)
    (hn₁ : ⟪n, e₁⟫_ℝ = 0) (hn : ‖n‖ = 1)
    (x y A B a b c X₁ X₂ Y₁ Y₂ : ℝ)
    (ex ey vx vy : ℝ → H)
    (hex : ex y = A • e₂ + (a * X₁ + b * X₂) • n)
    (hey : ey x = B • e₂ + (a * Y₁ + b * Y₂) • n)
    (hvx : vx x = e₂) (hvy : vy y = e₂)
    (hxy : HasDerivAt ex U y) (hyx : HasDerivAt ey U x)
    (hdx : HasDerivAt vx ((-A) • e₁ + (b * X₁ + c * X₂) • n) x)
    (hdy : HasDerivAt vy ((-B) • e₁ + (b * Y₁ + c * Y₂) • n) y) :
    deriv (fun t => ⟪ex t, vy t⟫_ℝ) y - deriv (fun t => ⟪ey t, vx t⟫_ℝ) x =
      (a*c - b^2) * (X₁*Y₂ - X₂*Y₁) := by
  have mixed (p q r s : ℝ) :
      ⟪p • e₂ + q • n, r • e₁ + s • n⟫_ℝ = q * s := by
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h₂₁, h₂n, hn₁, hn, mul_comm q s]
  have transverseY :
      deriv (fun t => ⟪ex t, vy t⟫_ℝ) y =
        (a * X₁ + b * X₂) * (b * Y₁ + c * Y₂) + ⟪U, e₂⟫_ℝ := by
    simpa only [hex, hvy, mixed] using (hxy.inner ℝ hdy).deriv
  have transverseX :
      deriv (fun t => ⟪ey t, vx t⟫_ℝ) x =
        (a * Y₁ + b * Y₂) * (b * X₁ + c * X₂) + ⟪U, e₂⟫_ℝ := by
    simpa only [hey, hvx, mixed] using (hyx.inner ℝ hdx).deriv
  rw [transverseY, transverseX]
  ring

/-- Signed Gaussian contribution summed over the chart interiors. The area
Jacobian is positive in oriented regular coordinates. -/
theorem helfrich_shape_operator_energy {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] [DecidableEq V]
    (p : F → HelfrichPatch) (vertex : F → Fin 4 → V) (side : (E × Fin 2) ≃ (F × Fin 4))
    (hp : ∀ f, (p f).Regular)
    (hv : ∀ v, (∑ f, ∑ j, if vertex f j = v then (p f).corner j else 0) = 2 * Real.pi)
    (hglue : ∀ e t,
      (p (side (e,1)).1).turn (side (e,1)).2 t =
        -(p (side (e,0)).1).turn (side (e,0)).2 (1-t))
    (a b c J : F → ℝ × ℝ → ℝ)
    (hGauss : ∀ f z, (p f).Ay z - (p f).Bx z =
      (a f z * c f z - b f z ^ 2) * J f z) (κ : ℝ) :
    (∑ f, ∫ z, κ * ((a f z * c f z - b f z ^ 2) * J f z)
      ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) =
      κ * (2 * Real.pi * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F)) := by
  have patch_integral (f : F) :
      (∫ z, κ * ((a f z * c f z - b f z ^ 2) * J f z)
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) =
        κ * (p f).total := by
    rw [integral_const_mul]
    exact congrArg (κ * ·) (integral_congr_ae (Filter.Eventually.of_forall
      (fun z => (hGauss f z).symm)))
  calc
    _ = ∑ f, κ * (p f).total := Finset.sum_congr rfl (fun f _ => patch_integral f)
    _ = _ := helfrich_closed_patch_energy p vertex side hp hv hglue κ

end Coelestis.SoftMatter
