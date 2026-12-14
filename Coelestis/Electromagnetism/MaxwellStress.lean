import Coelestis.Electromagnetism.Poynting

/-!
# EL-09 · Maxwell stress tensor and conservation of field momentum

From the four Maxwell equations we prove the local momentum balance
`∂ₜ g_i = Σ_j ∂_j T_ij − (ρ E + J × B)_i` for the field momentum density `g = ε₀ E × B` and the
Maxwell stress tensor `T_ij = ε₀ (E_i E_j − ½ δ_ij |E|²) + (B_i B_j − ½ δ_ij |B|²)/μ₀`, show that
`T` is symmetric with trace `−u`, and instantiate the balance for physlib's smooth Maxwell
solutions. Statements, setting and what is not covered:
`CoelestisStatements/Electromagnetism/MaxwellStress.lean`.

**Proof sketch.** (EL-09.1) `δ_ij` and the products are symmetric in `i, j`. (EL-09.2) Sum the
diagonal: `|E|² − 3|E|²/2 = −|E|²/2`, likewise for `B`; the energy density is EL-11's
`emEnergyDensity`. (EL-09.3) Write `|E|²` as `E₀² + E₁² + E₂²`, expand `Σ_j ∂_j T_ij` with the
product rule (`fderiv_fun_mul`) and physlib's coordinate `div`, `curl`, then `ring`, for each `i`.
(EL-09.4) Product rule for each component of `ε₀ E × B`, with a component of `∂ₜE` equal to `∂ₜ` of
the component. (EL-09.5) Substitute EL-09.3, EL-09.4, both Gauss laws, Faraday and Ampère–Maxwell;
`field_simp; ring` closes each component. (EL-09.6) physlib proves the four equations
(`ThreeDimension.gaussLawElectric`, `gaussLawMagnetic`, `faradayLaw`, `ampereLaw`) for an action
extremum; differentiability as in EL-11.4.

Catalogue id EL-09 (propositions EL-09.1 – EL-09.6).
-/

namespace Coelestis.Electromagnetism

open Space Time Matrix
open scoped InnerProductSpace

/-- The Maxwell stress tensor
`T_ij = ε₀ (E_i E_j − ½ δ_ij |E|²) + (B_i B_j − ½ δ_ij |B|²) / μ₀`. -/
noncomputable def maxwellStress (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    ε₀ * (E i * E j - (if i = j then ‖E‖ ^ 2 / 2 else 0)) +
      (B i * B j - (if i = j then ‖B‖ ^ 2 / 2 else 0)) / μ₀

/-- The momentum density of the electromagnetic field, `g = ε₀ E × B`. -/
noncomputable def emMomentumDensity (ε₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ε₀ • WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp)

/-- The Lorentz force density on charges and currents, `f = ρ E + J × B`. -/
noncomputable def lorentzForceDensity (ρ : ℝ) (E J B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ρ • E + WithLp.toLp 2 (J.ofLp ⨯₃ B.ofLp)

/-- EL-09.1 · The Maxwell stress tensor is symmetric: `Tᵀ = T`. -/
theorem maxwellStress_transpose (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    (maxwellStress ε₀ μ₀ E B)ᵀ = maxwellStress ε₀ μ₀ E B := by
  ext i j
  simp only [transpose_apply, maxwellStress, of_apply, eq_comm (a := i)]
  ring

/-- EL-09.2 · The trace of the Maxwell stress tensor is minus the field energy density:
`tr T = −(ε₀ |E|² + |B|²/μ₀)/2`. -/
theorem trace_maxwellStress (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    (maxwellStress ε₀ μ₀ E B).trace = -emEnergyDensity ε₀ μ₀ E B := by
  simp only [Matrix.trace, diag, maxwellStress, of_apply, ite_true, Fin.sum_univ_three,
    emEnergyDensity, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  ring

/-- Coordinate form of `T_ij`, with `|E|² = E₀² + E₁² + E₂²`. -/
private theorem maxwellStress_apply' (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    maxwellStress ε₀ μ₀ E B i j =
      ε₀ * (E i * E j) -
        ε₀ * (if i = j then 1 else 0) * (1 / 2) * (E 0 * E 0 + E 1 * E 1 + E 2 * E 2) +
      μ₀⁻¹ * (B i * B j) -
        μ₀⁻¹ * (if i = j then 1 else 0) * (1 / 2) * (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) := by
  simp only [maxwellStress, of_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three]
  split_ifs <;> ring

/-- EL-09.3 · The divergence of the Maxwell stress tensor, at any point where both fields are
differentiable: `Σ_j ∂_j T_ij = ε₀ ((∇·E) E − E × (∇×E))_i + ((∇·B) B − B × (∇×B))_i / μ₀`. -/
theorem sum_deriv_maxwellStress (ε₀ μ₀ : ℝ) (E B : Space → EuclideanSpace ℝ (Fin 3)) {x : Space}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) (i : Fin 3) :
    ∑ j, ∂[j] (fun y => maxwellStress ε₀ μ₀ (E y) (B y) i j) x =
      ε₀ * ((∇ ⬝ E) x * E x i - ((E x).ofLp ⨯₃ ((∇ ⨯ E) x).ofLp) i) +
        ((∇ ⬝ B) x * B x i - ((B x).ofLp ⨯₃ ((∇ ⨯ B) x).ofLp) i) / μ₀ := by
  simp only [maxwellStress_apply']
  simp only [div, curl, Space.deriv, Fin.sum_univ_three, cross_apply]
  simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul, fderiv_fun_const,
    Pi.zero_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply]
  fin_cases i <;> simp <;> ring

/-- A component of the time derivative is the time derivative of the component. -/
private theorem time_deriv_apply {f : Time → EuclideanSpace ℝ (Fin 3)} {t : Time}
    (hf : DifferentiableAt ℝ f t) (i : Fin 3) :
    ∂ₜ f t i = ∂ₜ (fun s => f s i) t := by
  rw [Time.deriv_eq, Time.deriv_eq]
  change _ = fderiv ℝ (EuclideanSpace.proj i ∘ f) t 1
  rw [fderiv_comp t (by fun_prop) hf]
  simp [-EuclideanSpace.coe_proj]

/-- EL-09.4 · The rate of change of the field momentum density:
`∂ₜ g = ε₀ (∂ₜE × B + E × ∂ₜB)` at any instant where both fields are differentiable. -/
theorem deriv_emMomentumDensity (ε₀ : ℝ) {E B : Time → EuclideanSpace ℝ (Fin 3)} {t : Time}
    (hE : DifferentiableAt ℝ E t) (hB : DifferentiableAt ℝ B t) :
    ∂ₜ (fun s => emMomentumDensity ε₀ (E s) (B s)) t =
      ε₀ • WithLp.toLp 2 ((∂ₜ E t).ofLp ⨯₃ (B t).ofLp + (E t).ofLp ⨯₃ (∂ₜ B t).ofLp) := by
  have hE' (j : Fin 3) : DifferentiableAt ℝ (fun s => E s j) t := by fun_prop
  have hB' (j : Fin 3) : DifferentiableAt ℝ (fun s => B s j) t := by fun_prop
  have hg : DifferentiableAt ℝ (fun s => emMomentumDensity ε₀ (E s) (B s)) t := by
    rw [differentiableAt_euclidean]
    intro i
    simp only [emMomentumDensity, PiLp.smul_apply, cross_apply, smul_eq_mul]
    fin_cases i <;> simp <;> fun_prop
  ext i
  rw [time_deriv_apply hg]
  simp only [emMomentumDensity, PiLp.smul_apply, cross_apply, smul_eq_mul,
    Pi.add_apply]
  have hEc (j : Fin 3) : (fderiv ℝ E t 1) j = fderiv ℝ (fun s => E s j) t 1 := by
    simpa [Time.deriv_eq] using time_deriv_apply hE j
  have hBc (j : Fin 3) : (fderiv ℝ B t 1) j = fderiv ℝ (fun s => B s j) t 1 := by
    simpa [Time.deriv_eq] using time_deriv_apply hB j
  fin_cases i <;>
  · simp [Time.deriv_eq, hEc, hBc]
    simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_mul,
      fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, _root_.sub_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul]
    ring

/-- EL-09.5 · Conservation of field momentum, pointwise: if `E` and `B` satisfy the four
Maxwell equations with charge density `ρ` and current density `J` at `(t, x)`, then
`∂ₜ g_i = Σ_j ∂_j T_ij − (ρ E + J × B)_i` there, for every component `i`. -/
theorem field_momentum_conservation {ε₀ μ₀ : ℝ} (hε₀ : ε₀ ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (E B J : Time → Space → EuclideanSpace ℝ (Fin 3)) (ρ : Time → Space → ℝ) (t : Time) (x : Space)
    (hEx : DifferentiableAt ℝ (E t) x) (hBx : DifferentiableAt ℝ (B t) x)
    (hEt : DifferentiableAt ℝ (fun s => E s x) t) (hBt : DifferentiableAt ℝ (fun s => B s x) t)
    (hGaussE : (∇ ⬝ E t) x = ρ t x / ε₀) (hGaussB : (∇ ⬝ B t) x = 0)
    (hFaraday : (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t)
    (hAmpere : (∇ ⨯ B t) x = μ₀ • J t x + μ₀ • ε₀ • ∂ₜ (fun s => E s x) t) (i : Fin 3) :
    ∂ₜ (fun s => emMomentumDensity ε₀ (E s x) (B s x)) t i =
      ∑ j, ∂[j] (fun y => maxwellStress ε₀ μ₀ (E t y) (B t y) i j) x -
        lorentzForceDensity (ρ t x) (E t x) (J t x) (B t x) i := by
  rw [deriv_emMomentumDensity ε₀ hEt hBt, sum_deriv_maxwellStress ε₀ μ₀ (E t) (B t) hEx hBx,
    hGaussE, hGaussB, hFaraday, hAmpere]
  simp only [lorentzForceDensity, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    cross_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg]
  fin_cases i <;>
  · simp
    field_simp
    ring

open _root_.Electromagnetism _root_.Electromagnetism.ElectromagneticPotential ContDiff in
/-- EL-09.6 · Conservation of field momentum for Maxwell fields: for a smooth electromagnetic
potential `V` in vacuum `𝓕` that extremizes the Maxwell action with a smooth four-current `J₄`
(physlib's `IsExtrema`), its fields satisfy `∂ₜ g_i = Σ_j ∂_j T_ij − (ρ E + J × B)_i` everywhere,
with `ρ`, `J` the charge and current densities of `J₄`. -/
theorem field_momentum_conservation_of_isExtrema (𝓕 : FreeSpace) (V : ElectromagneticPotential 3)
    (J₄ : LorentzCurrentDensity 3) (hExt : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J₄) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun s => emMomentumDensity 𝓕.ε₀ (V.electricField 𝓕.c s x)
          (V.magneticField 𝓕.c s x)) t i =
      ∑ j, ∂[j] (fun y => maxwellStress 𝓕.ε₀ 𝓕.μ₀ (V.electricField 𝓕.c t y)
          (V.magneticField 𝓕.c t y) i j) x -
        lorentzForceDensity (J₄.chargeDensity 𝓕.c t x) (V.electricField 𝓕.c t x)
          (J₄.currentDensity 𝓕.c t x) (V.magneticField 𝓕.c t x) i := by
  have hE : Differentiable ℝ ↿(V.electricField 𝓕.c) :=
    (electricField_contDiff (n := 1) (hV.of_le (by simp))).differentiable (by simp)
  have hB : Differentiable ℝ ↿(V.magneticField 𝓕.c) := by
    rw [magneticField_eq_magneticFieldMatrix V (hV.differentiable (by simp)),
      differentiable_euclidean]
    intro i
    exact (magneticFieldMatrix_differentiable V (hV.of_le (by simp)) (i + 1, i + 2)).neg
  refine field_momentum_conservation 𝓕.ε₀_pos.ne' 𝓕.μ₀_pos.ne' _ _ _ _ t x ?_ ?_ ?_ ?_
    (ThreeDimension.gaussLawElectric V J₄ t x hExt hV hJ)
    (ThreeDimension.gaussLawMagnetic V t x hV)
    (ThreeDimension.faradayLaw V t x hV) (ThreeDimension.ampereLaw V J₄ t x hExt hV hJ) i
  · exact (hE.comp ((differentiable_const t).prodMk differentiable_id)) x
  · exact (hB.comp ((differentiable_const t).prodMk differentiable_id)) x
  · exact (hE.comp (differentiable_id.prodMk (differentiable_const x))) t
  · exact (hB.comp (differentiable_id.prodMk (differentiable_const x))) t

end Coelestis.Electromagnetism
