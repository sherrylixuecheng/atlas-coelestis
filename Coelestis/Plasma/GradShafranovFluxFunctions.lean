import Mathlib

/-!
# Flux-function constancy along regular axisymmetric flux curves (PL-11)

At each point of a differentiable regular flux curve away from the symmetry
axis, the cylindrical magnetic and curl jets enter the three static
force-balance equations. Their toroidal component forces the gradient of
the toroidal flux to be parallel to the poloidal flux gradient. Dotting the
poloidal balance with the poloidal field gives the same condition for
pressure. Chain-rule derivatives along the given curve therefore vanish.
This does not construct flux curves or connect distinct components of a level set.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- Pressure and toroidal flux are constant along a parametrized regular flux curve. -/
theorem gradShafranov_constant_on_regular_curve
    (F p R ψR ψZ FR FZ pR pZ velocityR velocityZ Jφ : ℝ → ℝ)
    (hR : ∀ t, 0 < R t) (hRegular : ∀ t, ψR t ≠ 0 ∨ ψZ t ≠ 0)
    (hTangent : ∀ t, ψR t * velocityR t + ψZ t * velocityZ t = 0)
    (hF : ∀ t, HasDerivAt F (FR t * velocityR t + FZ t * velocityZ t) t)
    (hp : ∀ t, HasDerivAt p (pR t * velocityR t + pZ t * velocityZ t) t)
    (μ : ℝ) (hμ : 0 < μ)
    (hBalance : ∀ t,
      let BR := -ψZ t / R t
      let BZ := ψR t / R t
      let Bφ := F t / R t
      let JR := -FZ t / (μ * R t)
      let JZ := FR t / (μ * R t)
      Jφ t * BZ - JZ * Bφ = pR t ∧
        JR * Bφ - Jφ t * BR = pZ t ∧ JZ * BR - JR * BZ = 0) :
    ∀ t : ℝ, F t = F 0 ∧ p t = p 0 := by
  have dotZero (x y a b u v : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0)
      (ht : x * u + y * v = 0) (hdet : x * b - y * a = 0) :
      a * u + b * v = 0 := by
    rcases hxy with hx | hy
    · have he : x * (a * u + b * v) = 0 := by
        linear_combination a * ht + v * hdet
      exact (mul_eq_zero.mp he).resolve_left hx
    · have he : y * (a * u + b * v) = 0 := by
        linear_combination b * ht - u * hdet
      exact (mul_eq_zero.mp he).resolve_left hy
  have hDet (t : ℝ) :
      ψR t * FZ t - ψZ t * FR t = 0 ∧ ψR t * pZ t - ψZ t * pR t = 0 := by
    have h := hBalance t
    dsimp only at h
    obtain ⟨hr, hz, hφ⟩ := h
    have hr0 := (hR t).ne'
    have hm0 := hμ.ne'
    let D := μ * (R t) ^ 2
    have hFDet : ψR t * FZ t - ψZ t * FR t = 0 := by
      calc
        _ = D * (FR t / (μ * R t) * (-ψZ t / R t) -
            (-FZ t / (μ * R t)) * (ψR t / R t)) := by
          dsimp [D]
          field_simp [hr0, hm0] <;> ring
        _ = 0 := by rw [hφ, mul_zero]
    have hr' : Jφ t * ψR t * (μ * R t) - FR t * F t = D * pR t := by
      calc
        _ = D * (Jφ t * (ψR t / R t) -
            FR t / (μ * R t) * (F t / R t)) := by
          dsimp [D]
          field_simp [hr0, hm0] <;> ring
        _ = _ := by rw [hr]
    have hz' : -(FZ t * F t) + Jφ t * ψZ t * (μ * R t) = D * pZ t := by
      calc
        _ = D * ((-FZ t / (μ * R t)) * (F t / R t) -
            Jφ t * (-ψZ t / R t)) := by
          dsimp [D]
          field_simp [hr0, hm0] <;> ring
        _ = _ := by rw [hz]
    refine ⟨hFDet, ?_⟩
    have hPDet : D * (ψR t * pZ t - ψZ t * pR t) = 0 := by
      linear_combination -(ψR t) * hz' + ψZ t * hr' - F t * hFDet
    exact (mul_eq_zero.mp hPDet).resolve_left (by dsimp [D]; positivity)
  have constant (G : ℝ → ℝ) (hG : ∀ t, HasDerivAt G 0 t) (t : ℝ) : G t = G 0 := by
    have he : Set.EqOn G (fun _ : ℝ => G 0) Set.univ :=
      isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
        (fun x _ => (hG x).differentiableAt.differentiableWithinAt)
        (differentiableOn_const (G 0)) (fun x _ => by rw [(hG x).deriv, deriv_const])
        (Set.mem_univ 0) rfl
    exact he (Set.mem_univ t)
  intro t
  constructor
  · apply constant F (fun s => ?_) t
    have hz := dotZero _ _ _ _ _ _ (hRegular s) (hTangent s) (hDet s).1
    simpa only [hz] using hF s
  · apply constant p (fun s => ?_) t
    have hz := dotZero _ _ _ _ _ _ (hRegular s) (hTangent s) (hDet s).2
    simpa only [hz] using hp s

end Coelestis.Plasma
