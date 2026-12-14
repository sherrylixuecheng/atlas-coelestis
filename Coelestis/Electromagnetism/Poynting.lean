import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Physlib.SpaceAndTime.Space.Derivatives.Div
import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations

/-!
# EL-11 · Poynting theorem (electromagnetic energy conservation)

From Faraday's law and the Ampère–Maxwell law we prove the local energy balance
`∂ₜu + ∇ · S = −J · E` for the field energy density `u = (ε₀ |E|² + |B|² / μ₀) / 2` and the Poynting
vector `S = (1/μ₀) E × B`, and instantiate it for physlib's smooth Maxwell solutions. Statements,
setting and what is not covered: `CoelestisStatements/Electromagnetism/Poynting.lean`.

**Proof sketch.** (EL-11.1) Writing out the divergence and the curl in coordinates
(physlib `Space.div`, `Space.curl`, Mathlib `cross_apply`), each component of `E × B` is
`E_j B_k − E_k B_j`; the product rule (`fderiv_fun_mul`) gives the first derivatives of `E` and of
`B` on each side, and `ring` matches them. (EL-11.2) `HasFDerivAt.norm_sq`:
`d‖E‖² = 2 E · dE`. (EL-11.3) Pull the constant `1/μ₀` out of the divergence, substitute
EL-11.1, EL-11.2, Faraday and Ampère–Maxwell; the `E · ∂ₜE` and `B · ∂ₜB` terms cancel and
`−J · E` remains. (EL-11.4) physlib proves Faraday's law (`ThreeDimension.faradayLaw`) and the
Ampère–Maxwell law (`ThreeDimension.ampereLaw`) for an action extremum; differentiability of the
fields comes from physlib's smoothness of the field strength (`electricField_contDiff`,
`magneticFieldMatrix_differentiable`, `magneticField_eq_magneticFieldMatrix`).

Catalogue id EL-11 (propositions EL-11.1 – EL-11.4).
-/

namespace Coelestis.Electromagnetism

open Space Time Matrix
open scoped InnerProductSpace

/-- The energy density of the electromagnetic field, `u = (ε₀ |E|² + |B|² / μ₀) / 2`. -/
noncomputable def emEnergyDensity (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ε₀ * ‖E‖ ^ 2 + ‖B‖ ^ 2 / μ₀) / 2

/-- The Poynting vector (electromagnetic energy flux density) `S = (1/μ₀) E × B`. -/
noncomputable def emPoyntingVector (μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / μ₀) • WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp)

/-- EL-11.1 · The divergence of a cross product:
`∇ · (E × B) = B · (∇ × E) − E · (∇ × B)` at any point where both fields are differentiable. -/
theorem div_cross (E B : Space → EuclideanSpace ℝ (Fin 3)) {x : Space}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    (∇ ⬝ (fun y => WithLp.toLp 2 ((E y).ofLp ⨯₃ (B y).ofLp))) x =
      ⟪B x, (∇ ⨯ E) x⟫_ℝ - ⟪E x, (∇ ⨯ B) x⟫_ℝ := by
  simp only [div, curl, Space.deriv, Fin.sum_univ_three, PiLp.inner_apply, cross_apply]
  simp [Fin.isValue, cons_val]
  simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_mul, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- EL-11.2 · The rate of change of the field energy density:
`∂ₜu = ε₀ E · ∂ₜE + B · ∂ₜB / μ₀` at any instant where both fields are differentiable. -/
theorem deriv_emEnergyDensity (ε₀ μ₀ : ℝ) {E B : Time → EuclideanSpace ℝ (Fin 3)} {t : Time}
    (hE : DifferentiableAt ℝ E t) (hB : DifferentiableAt ℝ B t) :
    ∂ₜ (fun s => emEnergyDensity ε₀ μ₀ (E s) (B s)) t =
      ε₀ * ⟪E t, ∂ₜ E t⟫_ℝ + ⟪B t, ∂ₜ B t⟫_ℝ / μ₀ := by
  have h := ((hE.hasFDerivAt.norm_sq).const_mul (ε₀ / 2)).fun_add
    ((hB.hasFDerivAt.norm_sq).const_mul (1 / (2 * μ₀)))
  have hfun : (fun s => emEnergyDensity ε₀ μ₀ (E s) (B s)) =
      fun s => ε₀ / 2 * ‖E s‖ ^ 2 + 1 / (2 * μ₀) * ‖B s‖ ^ 2 := by
    funext s; unfold emEnergyDensity; ring
  rw [hfun, Time.deriv_eq, h.fderiv]
  simp [Time.deriv_eq]
  ring

/-- EL-11.3 · Poynting's theorem, pointwise: if `E` and `B` satisfy Faraday's law
`∇ × E = −∂ₜB` and the Ampère–Maxwell law `∇ × B = μ₀ J + μ₀ ε₀ ∂ₜE` at `(t, x)`, then
`∂ₜu + ∇ · S = −J · E` there. -/
theorem poynting_theorem {ε₀ μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (E B J : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space)
    (hEx : DifferentiableAt ℝ (E t) x) (hBx : DifferentiableAt ℝ (B t) x)
    (hEt : DifferentiableAt ℝ (fun s => E s x) t) (hBt : DifferentiableAt ℝ (fun s => B s x) t)
    (hFaraday : (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t)
    (hAmpere : (∇ ⨯ B t) x = μ₀ • J t x + μ₀ • ε₀ • ∂ₜ (fun s => E s x) t) :
    ∂ₜ (fun s => emEnergyDensity ε₀ μ₀ (E s x) (B s x)) t +
        (∇ ⬝ (fun y => emPoyntingVector μ₀ (E t y) (B t y))) x =
      -⟪J t x, E t x⟫_ℝ := by
  have hc (i : Fin 3) :
      DifferentiableAt ℝ (fun y => ((E t y).ofLp ⨯₃ (B t y).ofLp) i) x := by
    simp only [cross_apply]
    fin_cases i <;> simp <;> fun_prop
  have hdiv : (∇ ⬝ (fun y => emPoyntingVector μ₀ (E t y) (B t y))) x =
      (1 / μ₀) * (∇ ⬝ (fun y => WithLp.toLp 2 ((E t y).ofLp ⨯₃ (B t y).ofLp))) x := by
    simp only [div, Space.deriv, emPoyntingVector, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1; funext i
    rw [fderiv_const_mul (hc i)]
    rfl
  rw [deriv_emEnergyDensity ε₀ μ₀ hEt hBt, hdiv, div_cross (E t) (B t) hEx hBx, hFaraday, hAmpere]
  simp only [inner_add_right, inner_smul_right, inner_neg_right, real_inner_comm]
  field_simp
  ring

open _root_.Electromagnetism _root_.Electromagnetism.ElectromagneticPotential ContDiff in
/-- EL-11.4 · Poynting's theorem for Maxwell fields: for a smooth electromagnetic potential `V` in
vacuum `𝓕` that extremizes the Maxwell action with a smooth four-current `J₄` (physlib's
`IsExtrema`), its electric and magnetic fields satisfy `∂ₜu + ∇ · S = −J · E` everywhere. -/
theorem poynting_theorem_of_isExtrema (𝓕 : FreeSpace) (V : ElectromagneticPotential 3)
    (J₄ : LorentzCurrentDensity 3) (hExt : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J₄) (t : Time) (x : Space) :
    ∂ₜ (fun s => emEnergyDensity 𝓕.ε₀ 𝓕.μ₀ (V.electricField 𝓕.c s x)
          (V.magneticField 𝓕.c s x)) t +
        (∇ ⬝ (fun y => emPoyntingVector 𝓕.μ₀ (V.electricField 𝓕.c t y)
          (V.magneticField 𝓕.c t y))) x =
      -⟪J₄.currentDensity 𝓕.c t x, V.electricField 𝓕.c t x⟫_ℝ := by
  have hE : Differentiable ℝ ↿(V.electricField 𝓕.c) :=
    (electricField_contDiff (n := 1) (hV.of_le (by simp))).differentiable (by simp)
  have hB : Differentiable ℝ ↿(V.magneticField 𝓕.c) := by
    rw [magneticField_eq_magneticFieldMatrix V (hV.differentiable (by simp)),
      differentiable_euclidean]
    intro i
    exact (magneticFieldMatrix_differentiable V (hV.of_le (by simp)) (i + 1, i + 2)).neg
  refine poynting_theorem 𝓕.μ₀_pos.ne' _ _ _ t x ?_ ?_ ?_ ?_
    (ThreeDimension.faradayLaw V t x hV) (ThreeDimension.ampereLaw V J₄ t x hExt hV hJ)
  · exact (hE.comp ((differentiable_const t).prodMk differentiable_id)) x
  · exact (hB.comp ((differentiable_const t).prodMk differentiable_id)) x
  · exact (hE.comp (differentiable_id.prodMk (differentiable_const x))) t
  · exact (hB.comp (differentiable_id.prodMk (differentiable_const x))) t

end Coelestis.Electromagnetism
