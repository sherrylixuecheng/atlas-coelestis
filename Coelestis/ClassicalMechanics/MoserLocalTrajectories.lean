import Coelestis.ClassicalMechanics.MoserVelocityCancellation

/-!
# CM-25 · Local trajectories of the Moser velocity

For a C¹ time-dependent matrix and primitive, invert the matrix at
a nonsingular point by its polynomial adjugate and reciprocal determinant.
The velocity is C¹ there. Adjoin time as an extra coordinate with velocity
one and use Picard–Lindelöf to solve the resulting autonomous ODE.
Nearby initial points have trajectories on a common time interval.
Spatial smoothness of the resulting flow and continuation across a full
Moser homotopy require additional work.
-/

set_option autoImplicit false
open Set
open scoped Matrix ContDiff

namespace Coelestis.ClassicalMechanics

private theorem moser_contDiffAt_det {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : E → Matrix (Fin n) (Fin n) ℝ) (p : E)
    (hΩ : ∀ i j, ContDiffAt ℝ 1 (fun q => Ω q i j) p) :
    ContDiffAt ℝ 1 (fun q => (Ω q).det) p := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => hΩ (σ i) i

/-- The coordinate Moser velocity is C¹ where the determinant is nonzero. -/
theorem moser_velocity_contDiffAt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : E → Matrix (Fin n) (Fin n) ℝ) (α : E → Fin n → ℝ)
    (p : E) (hΩ : ∀ i j, ContDiffAt ℝ 1 (fun q => Ω q i j) p)
    (hα : ∀ i, ContDiffAt ℝ 1 (fun q => α q i) p) (hdet : (Ω p).det ≠ 0) :
    ContDiffAt ℝ 1 (fun q => moserVelocity (Ω q) (α q)) p := by
  have hInvDet := (moser_contDiffAt_det Ω p hΩ).inv hdet
  apply contDiffAt_pi.mpr
  intro j
  simp only [moserVelocity, Matrix.vecMul, dotProduct, Pi.neg_apply, Matrix.inv_def,
    Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ContDiffAt.sum fun i _ => (hα i).neg.mul (hInvDet.mul ?_)
  refine moser_contDiffAt_det (fun q => (Ω q).updateRow j (Pi.single i 1)) p ?_
  intro k l
  simp only [Matrix.updateRow_apply]
  split
  · exact contDiffAt_const
  · exact hΩ k l

/-- Local Moser trajectories on a common interval for nearby spatial initial data. -/
theorem moser_local_trajectories {n : ℕ}
    (Ω : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (hΩ : ∀ i j, ContDiffAt ℝ 1 (fun q => Ω q i j) (t₀, x₀))
    (hα : ∀ i, ContDiffAt ℝ 1 (fun q => α q i) (t₀, x₀))
    (hdet : (Ω (t₀, x₀)).det ≠ 0) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ r,
      ∃ φ : ℝ → Fin n → ℝ, φ t₀ = x ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt φ (moserVelocity (Ω (t, φ t)) (α (t, φ t))) t := by
  let V (q : ℝ × (Fin n → ℝ)) := ((1 : ℝ), moserVelocity (Ω q) (α q))
  have hV : ContDiffAt ℝ 1 V (t₀, x₀) :=
    contDiffAt_const.prodMk (moser_velocity_contDiffAt Ω α _ hΩ hα hdet)
  obtain ⟨r, hr, ε, hε, hLocal⟩ :=
    hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt t₀
  refine ⟨r, hr, ε, hε, fun x hx => ?_⟩
  have hx' : (t₀, x) ∈ Metric.closedBall (t₀, x₀) r := by
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨hr.le, hx⟩
  obtain ⟨γ, hInit, hγ⟩ := hLocal (t₀, x) hx'
  let φ := fun t => (γ t).2
  let S := Ioo (t₀ - ε) (t₀ + ε)
  have ht₀ : t₀ ∈ S := ⟨by linarith, by linarith⟩
  have hClock (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun s => (γ s).1 - s) 0 t := by
    have hFirst : HasDerivAt (fun s => (γ s).1) 1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t ht)
    simpa only [sub_self] using hFirst.fun_sub (hasDerivAt_id' t)
  have hTime (t : ℝ) (ht : t ∈ S) : (γ t).1 = t := by
    have he : (γ t).1 - t = (γ t₀).1 - t₀ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (hClock s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hClock s hs).deriv) ht ht₀
    exact sub_eq_zero.mp (by simpa [hInit] using he)
  refine ⟨φ, congrArg Prod.snd hInit, fun t ht => ?_⟩
  have hd : HasDerivAt φ (V (γ t)).2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t ht)
  have hPoint : γ t = (t, φ t) := Prod.ext (hTime t ht) rfl
  simpa only [V, hPoint] using hd

end Coelestis.ClassicalMechanics
