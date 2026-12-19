import Lightlike.Spacetime.KillingOrbitFLRW
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension


/-!
# AC-36.1 · A local chart on the translation section of the Killing orbit

Lightlike's local FLRW pullback uses time and all twelve Killing parameters. Restrict
the map by setting the rotation parameters to zero. In four ambient dimensions,
independence of the curve velocity and the three translation vectors yields an
invertible derivative. If the restricted map is locally C¹, the inverse function
theorem gives an open partial homeomorphism with a C¹ inverse at the base point.
The metric identities on the translation section come from the same orbit witness.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Astrophysics

open Lightlike Lightlike.SpaceForm Metric

/-- Include time and the three translation coefficients, setting all rotations to zero. -/
private def translationSection :
    (ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Idx → ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
    ((ContinuousLinearMap.pi fun i : Idx => i.elim
      (fun j => ContinuousLinearMap.proj j) (fun _ => 0)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))

/-- The two central derivative identities of `Lightlike.flrw_of_killing_algebra`
give a local chart after restriction to the translation section, with the stated
rank and regularity hypotheses. -/
private theorem killingOrbit_translationSection_localChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hDim : Module.finrank ℝ E = 4)
    {Φ : ℝ × (Idx → ℝ) → E} {t₀ T : ℝ} {v : E} {Y : Idx → E}
    (hT : T ≠ 0) (hΦ : DifferentiableAt ℝ Φ (t₀, 0))
    (hTime : fderiv ℝ Φ (t₀, 0) (1, 0) = v)
    (hOrbit : ∀ ζ, fderiv ℝ Φ (t₀, 0) (0, ζ) = T • ∑ i, ζ i • Y i)
    (hIndependent : LinearIndependent ℝ (Sum.elim (fun _ : Unit => v) (Y ∘ Sum.inl)))
    (hSmooth : ContDiffAt ℝ 1
      (fun p : ℝ × (Fin 3 → ℝ) => Φ (p.1, Sum.elim p.2 (fun _ => 0))) (t₀, 0)) :
    ∃ (D : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] E)
      (e : OpenPartialHomeomorph (ℝ × (Fin 3 → ℝ)) E),
      fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) => Φ (p.1, Sum.elim p.2 (fun _ => 0)))
        (t₀, 0) = D.toContinuousLinearMap ∧
      (t₀, 0) ∈ e.source ∧
      (e : (ℝ × (Fin 3 → ℝ)) → E) =
        (fun p => Φ (p.1, Sum.elim p.2 (fun _ => 0))) ∧
      ContDiffAt ℝ 1 (e.symm : E → (ℝ × (Fin 3 → ℝ))) (Φ (t₀, 0)) := by
  let F : (ℝ × (Fin 3 → ℝ)) → E := Φ ∘ translationSection
  have hSection (p : ℝ × (Fin 3 → ℝ)) :
      translationSection p = (p.1, Sum.elim p.2 (fun _ => 0)) := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  have hBase : translationSection (t₀, 0) = (t₀, 0) := by
    rw [hSection]
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  have hF : F = (fun p => Φ (p.1, Sum.elim p.2 (fun _ => 0))) :=
    funext fun p => congrArg Φ (hSection p)
  let L := (fderiv ℝ Φ (t₀, 0)).comp translationSection
  have hDeriv : HasFDerivAt F L (t₀, 0) :=
    (show HasFDerivAt Φ (fderiv ℝ Φ (t₀, 0)) (translationSection (t₀, 0)) by
      rw [hBase]
      exact hΦ.hasFDerivAt).comp (t₀, 0) translationSection.hasFDerivAt
  have hL (p : ℝ × (Fin 3 → ℝ)) : L p = p.1 • v + T • ∑ i, p.2 i • Y (.inl i) := by
    change fderiv ℝ Φ (t₀, 0) (translationSection p) = _
    rw [hSection]
    have hSplit :
        (p.1, Sum.elim p.2 (fun _ => 0)) =
          p.1 • ((1 : ℝ), (0 : Idx → ℝ)) + (0, Sum.elim p.2 (fun _ => 0)) := by
      ext i <;> simp
    rw [hSplit, map_add, map_smul, hTime, hOrbit]
    simp [Fintype.sum_sum_type]
  have hInjective : Function.Injective L.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    change L p = 0 at hp
    rw [hL] at hp
    let coeff : Unit ⊕ Fin 3 → ℝ := Sum.elim (fun _ => p.1) (fun i => T * p.2 i)
    have hZero :
        ∑ i, coeff i • Sum.elim (fun _ : Unit => v) (Y ∘ Sum.inl) i = 0 := by
      simpa [coeff, Fintype.sum_sum_type, Finset.smul_sum, mul_smul] using hp
    have hCoeff := (linearIndependent_iff'.mp hIndependent) Finset.univ coeff hZero
    refine Prod.ext (hCoeff (.inl ()) (Finset.mem_univ _)) (funext fun i => ?_)
    exact (mul_eq_zero.mp (hCoeff (.inr i) (Finset.mem_univ _))).resolve_left hT
  have hRank : Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) = Module.finrank ℝ E := by
    rw [hDim, Module.finrank_prod, Module.finrank_pi]
    simp
  let D := (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hInjective hRank).toContinuousLinearEquiv
  have hD : HasFDerivAt F D.toContinuousLinearMap (t₀, 0) := hDeriv
  rw [← hF] at hSmooth ⊢
  refine ⟨D, hSmooth.toOpenPartialHomeomorph F hD one_ne_zero, hD.fderiv,
    hSmooth.mem_toOpenPartialHomeomorph_source hD one_ne_zero, rfl, ?_⟩
  have hImage : F (t₀, 0) = Φ (t₀, 0) := congrArg Φ hBase
  rw [← hImage]
  exact hSmooth.to_localInverse hD one_ne_zero


/-- The FLRW pullback supplied by the Killing algebra restricts to time and the three
translation parameters and gives a local chart under local C¹ regularity. -/
theorem flrw_of_killing_algebra_translation_chart
    (k : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hDim : Module.finrank ℝ E = 4)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Y : Idx → E → E)
    (c c' : ℝ → E) (t₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hYc : ∀ i, ContDiffAt ℝ 1 (Y i) (c t₀))
    (hYd : ∀ i, ∀ y ∈ ball (c t₀) ρ, DifferentiableAt ℝ (Y i) y)
    (hGd : ∀ y ∈ ball (c t₀) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ i, ∀ y ∈ ball (c t₀) ρ, ∀ u w : E,
      fderiv ℝ G y (Y i y) u w + G y (fderiv ℝ (Y i) y u) w + G y u (fderiv ℝ (Y i) y w) = 0)
    (hS : ∀ i j, ∀ y ∈ ball (c t₀) ρ,
      VectorField.lieBracket ℝ (Y i) (Y j) y = ∑ e, S k i j e • Y e y)
    (hSym : ∀ y ∈ ball (c t₀) ρ, ∀ u w : E, G y u w = G y w u)
    (hc : ∀ t, HasDerivAt c (c' t) t)
    (hIso : ∀ t, ∀ a b : Fin 3, Y (.inr (a, b)) (c t) = 0)
    (hIndependent : LinearIndependent ℝ
      (Sum.elim (fun _ : Unit => c' t₀) (fun i : Fin 3 => Y (.inl i) (c t₀)))) :
    ∃ (ε : ℝ) (Φ : ℝ × (Idx → ℝ) → E) (o₂ : (Idx → ℝ) → (Fin 3 → ℝ)),
      let lift : (Fin 3 → ℝ) → (Idx → ℝ) := fun x => Sum.elim x (fun _ => 0)
      let F : ℝ × (Fin 3 → ℝ) → E := fun p => Φ (p.1, lift p.2)
      ε > 0 ∧ o₂ 0 = 0 ∧
      (∀ t ∈ ball t₀ ε, F (t, 0) = c t ∧
        ∀ x : Fin 3 → ℝ, lift x ∈ ball 0 ε →
          G (F (t, x)) (fderiv ℝ F (t, x) (1, 0)) (fderiv ℝ F (t, x) (1, 0)) =
            G (c t) (c' t) (c' t) ∧
          (∀ v, G (F (t, x)) (fderiv ℝ F (t, x) (1, 0)) (fderiv ℝ F (t, x) (0, v)) = 0) ∧
          ∀ v w, G (F (t, x)) (fderiv ℝ F (t, x) (0, v)) (fderiv ℝ F (t, x) (0, w)) =
            G (c t) (Y (.inl 0) (c t)) (Y (.inl 0) (c t)) *
              SpaceForm.metric k (o₂ (lift x)) (fderiv ℝ o₂ (lift x) (lift v))
                (fderiv ℝ o₂ (lift x) (lift w))) ∧
      (ContDiffAt ℝ 1 F (t₀, 0) →
        ∃ (D : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] E)
          (e : OpenPartialHomeomorph (ℝ × (Fin 3 → ℝ)) E),
          fderiv ℝ F (t₀, 0) = D.toContinuousLinearMap ∧
          (t₀, 0) ∈ e.source ∧ (e : (ℝ × (Fin 3 → ℝ)) → E) = F ∧
          ContDiffAt ℝ 1 (e.symm : E → (ℝ × (Fin 3 → ℝ))) (c t₀)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨T, ε, Φ, o₂, hT, hε, ho₂, _, hΦ⟩ :=
    Lightlike.flrw_of_killing_algebra k G Y c c' t₀ hρ hYc hYd hGd hK hS hSym hc hIso
  have hSection (p : ℝ × (Fin 3 → ℝ)) :
      translationSection p = (p.1, Sum.elim p.2 (fun _ => 0)) := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  have hLiftZero : Sum.elim (0 : Fin 3 → ℝ) (fun _ : Fin 3 × Fin 3 => (0 : ℝ)) = 0 := by
    funext i
    cases i <;> rfl
  refine ⟨ε, Φ, o₂, hε, ho₂, ?_, ?_⟩
  · intro t ht
    obtain ⟨hCenter, _, _, hMetric⟩ := hΦ t ht
    refine ⟨by simpa only [hLiftZero] using hCenter, ?_⟩
    intro x hx
    obtain ⟨hDifferentiable, _, hTime, hCross, hSpace⟩ := hMetric _ hx
    have hDeriv := (show HasFDerivAt Φ (fderiv ℝ Φ (t, Sum.elim x (fun _ => 0)))
        (translationSection (t, x)) by
          rw [hSection]
          exact hDifferentiable.hasFDerivAt).comp (t, x) translationSection.hasFDerivAt
    have hRest : Φ ∘ translationSection = (fun p => Φ (p.1, Sum.elim p.2 (fun _ => 0))) :=
      funext fun p => congrArg Φ (hSection p)
    rw [hRest] at hDeriv
    rw [hDeriv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hSection, hLiftZero]
    exact ⟨hTime, fun v => hCross _, fun v w => hSpace _ _⟩
  · intro hSmooth
    obtain ⟨hCenter, hTime, hOrbit, hAt⟩ := hΦ t₀ (mem_ball_self hε)
    obtain ⟨D, e, hD, hSource, he, hInverse⟩ :=
      killingOrbit_translationSection_localChart hDim hT.ne'
        (hAt 0 (mem_ball_self hε)).1 hTime hOrbit hIndependent hSmooth
    refine ⟨D, e, hD, hSource, he, ?_⟩
    rw [← hCenter]
    exact hInverse

end Coelestis.Astrophysics
