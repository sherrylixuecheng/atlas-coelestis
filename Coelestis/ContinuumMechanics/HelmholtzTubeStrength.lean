import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# FL-62 (part of FL-07) · Helmholtz's third vortex theorem

Tube strength is the same at every cross-section.

A vortex tube is described by a parametrization `Φ : [s₀, s₁] × [0, 1]² → ℝ³`,
`(s, u, v) ↦ Φ (s, u, v)`, of a solid tube: `s` runs along the tube and, for fixed `s`,
`(u, v) ↦ Φ (s, u, v)` is a cross-section. The strength of the tube at `s` is the vorticity
flux through that cross-section,
`F(s) = ∬_{[0,1]²} ω(Φ) · (∂_uΦ × ∂_vΦ) du dv`.
If `ω` is divergence-free on the tube and the lateral boundary is made of vortex surfaces
(the vorticity is tangent to the faces `u ∈ {0, 1}` and `v ∈ {0, 1}`), then `F(s₀) = F(s₁)`.

Setting and assumptions (all explicit hypotheses of `helmholtz_vortex_tube_strength_eq`):
* `Φ` is `C²` on an open set `U` containing the parameter box; it need not be injective, and
  no orientation or nondegeneracy of `DΦ` is assumed.
* `ω` is `C¹` on an open set `V` containing the image of the box.
* `div ω = 0` at every point of the image of the box.
* The lateral faces are vortex surfaces: `ω(Φ) · (∂_sΦ × ∂_vΦ) = 0` on `u ∈ {0, 1}` and
  `ω(Φ) · (∂_sΦ × ∂_uΦ) = 0` on `v ∈ {0, 1}`.
The flux balance between the two caps is not assumed: it is derived.

Version: the finite, parametrized-tube version on a box in parameter space, with the
cross-section integral taken as the Lebesgue integral over the unit square `[0, 1]²` in
`Fin 2 → ℝ`. Coordinate `0` of the parameter is `s`, coordinates `1` and `2` are `u` and `v`.

Proof sketch: put `G = (ω(Φ) · (∂_uΦ × ∂_vΦ), ω(Φ) · (∂_vΦ × ∂_sΦ), ω(Φ) · (∂_sΦ × ∂_uΦ))`
(the Piola transform of `ω`). Expanding the derivatives, the second-derivative terms cancel by
symmetry of the second derivative of `Φ`, and the first-derivative terms sum to
`(div ω)(Φ) · det DΦ` (Piola identity). Hence `div G = 0` on the box, and the box divergence
theorem in parameter space leaves only the two cap fluxes, the lateral faces contributing zero.

Not covered: tubes whose cross-sections are not images of a square (e.g. annular tubes, or a
tube described by its boundary surface rather than a parametrization of the solid), piecewise
`C²` or merely Lipschitz parametrizations, and the existence of a vortex-tube parametrization
for a given vortex line bundle. Helmholtz's first statement is FL-47; the second belongs to FL-07.

Catalogue id: FL-62 (part of FL-07). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Set Matrix

/-- The parameter box `[s₀, s₁] × [0, 1] × [0, 1]` of a vortex tube. Coordinate `0` is the
axial parameter `s`; coordinates `1` and `2` are the cross-section parameters `u` and `v`. -/
def vortexTubeBox (s₀ s₁ : ℝ) : Set (Fin 3 → ℝ) :=
  Icc ![s₀, 0, 0] ![s₁, 1, 1]

/-- The partial derivative `∂_i Φ` of the tube parametrization at the parameter point `p`. -/
noncomputable def tubePartial (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3) (p : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fderiv ℝ Φ p (Pi.single i 1)

/-- The divergence `∑ᵢ ∂ᵢ ωᵢ` of a vector field on `ℝ³` at `x`. -/
noncomputable def vectorFieldDivergence (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, fderiv ℝ ω x (Pi.single i 1) i

/-- The strength of the tube at axial parameter `s`: the flux of `ω` through the cross-section
`(u, v) ↦ Φ (s, u, v)` over the unit square, oriented by `∂_uΦ × ∂_vΦ`. -/
noncomputable def vortexTubeStrength (ω Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∫ y in Icc (0 : Fin 2 → ℝ) 1,
    ω (Φ (Fin.cons s y)) ⬝ᵥ
      (tubePartial Φ 1 (Fin.cons s y) ⨯₃ tubePartial Φ 2 (Fin.cons s y))

/-- Derivative of a scalar triple product of differentiable vector fields. -/
private lemma fderiv_triple_apply {A B C : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {A' B' C' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) (hC : HasFDerivAt C C' x) :
    DifferentiableAt ℝ (fun y => A y ⬝ᵥ (B y ⨯₃ C y)) x ∧
      ∀ h, fderiv ℝ (fun y => A y ⬝ᵥ (B y ⨯₃ C y)) x h =
        A' h ⬝ᵥ (B x ⨯₃ C x) + A x ⬝ᵥ (B' h ⨯₃ C x) + A x ⬝ᵥ (B x ⨯₃ C' h) := by
  have hA' := hasFDerivAt_pi'.1 hA
  have hB' := hasFDerivAt_pi'.1 hB
  have hC' := hasFDerivAt_pi'.1 hC
  have hfun : (fun y => A y ⬝ᵥ (B y ⨯₃ C y)) =
      (fun y => A y 0) * ((fun y => B y 1) * (fun y => C y 2) - (fun y => B y 2) * (fun y => C y 1))
      + (fun y => A y 1) * ((fun y => B y 2) * (fun y => C y 0) -
          (fun y => B y 0) * (fun y => C y 2))
      + (fun y => A y 2) * ((fun y => B y 0) * (fun y => C y 1) -
          (fun y => B y 1) * (fun y => C y 0)) := by
    funext y
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
  have hD := (((hA' 0).mul (((hB' 1).mul (hC' 2)).sub ((hB' 2).mul (hC' 1)))).add
    ((hA' 1).mul (((hB' 2).mul (hC' 0)).sub ((hB' 0).mul (hC' 2))))).add
    ((hA' 2).mul (((hB' 0).mul (hC' 1)).sub ((hB' 1).mul (hC' 0))))
  rw [← hfun] at hD
  refine ⟨hD.differentiableAt, fun h => ?_⟩
  rw [hD.fderiv]
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
    cross_apply, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Trace identity behind the Piola identity:
`(M a) · (b × c) + (M b) · (c × a) + (M c) · (a × b) = tr M · (a · (b × c))`. -/
private lemma trace_triple (M : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (a b c : Fin 3 → ℝ) :
    M a ⬝ᵥ (b ⨯₃ c) + M b ⬝ᵥ (c ⨯₃ a) + M c ⬝ᵥ (a ⨯₃ b) =
      (∑ k, M (Pi.single k 1) k) * (a ⬝ᵥ (b ⨯₃ c)) := by
  have hM : ∀ w : Fin 3 → ℝ, M w =
      w 0 • M (Pi.single 0 1) + w 1 • M (Pi.single 1 1) + w 2 • M (Pi.single 2 1) := by
    intro w
    have hw : w = w 0 • (Pi.single 0 1 : Fin 3 → ℝ) + w 1 • (Pi.single 1 1 : Fin 3 → ℝ) +
        w 2 • (Pi.single 2 1 : Fin 3 → ℝ) := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [hw]
    simp only [map_add, map_smul]
  rw [hM a, hM b, hM c]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cancellation of the second-derivative terms in the Piola identity. -/
private lemma second_order_cancel (w a b c p q r : Fin 3 → ℝ) :
    w ⬝ᵥ (p ⨯₃ c) + w ⬝ᵥ (b ⨯₃ q) + w ⬝ᵥ (r ⨯₃ a) + w ⬝ᵥ (c ⨯₃ p) +
      w ⬝ᵥ (q ⨯₃ b) + w ⬝ᵥ (a ⨯₃ r) = 0 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The Piola field of the tube: component `i` is `ω(Φ) · (∂_{i+1}Φ × ∂_{i+2}Φ)`. -/
private noncomputable def piolaField (ω Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3)
    (p : Fin 3 → ℝ) : ℝ :=
  ω (Φ p) ⬝ᵥ (tubePartial Φ (i + 1) p ⨯₃ tubePartial Φ (i + 2) p)

/-- Pointwise Piola identity: where `Φ` is `C²` and `ω` is differentiable at `Φ x`, every
component of the Piola field is differentiable and its divergence is
`(div ω)(Φ x) · (∂_sΦ · (∂_uΦ × ∂_vΦ))`. -/
private lemma piola_identity (ω Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hω : DifferentiableAt ℝ ω (Φ x)) :
    (∀ i, DifferentiableAt ℝ (piolaField ω Φ i) x) ∧
      ∑ i, fderiv ℝ (piolaField ω Φ i) x (Pi.single i 1) =
        vectorFieldDivergence ω (Φ x) *
          (tubePartial Φ 0 x ⬝ᵥ (tubePartial Φ 1 x ⨯₃ tubePartial Φ 2 x)) := by
  have hΦd : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have hΦ' : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ Φ x :=
    hΦ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hA : HasFDerivAt (fun y => ω (Φ y)) ((fderiv ℝ ω (Φ x)).comp (fderiv ℝ Φ x)) x :=
    hω.hasFDerivAt.comp x hΦd.hasFDerivAt
  have hB : ∀ j : Fin 3, HasFDerivAt (tubePartial Φ j)
      ((fderiv ℝ Φ x).comp (0 : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) +
        (fderiv ℝ (fderiv ℝ Φ) x).flip (Pi.single j 1)) x := fun j =>
    hΦ'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1 : Fin 3 → ℝ) x)
  have hT := fun i : Fin 3 => fderiv_triple_apply hA (hB (i + 1)) (hB (i + 2))
  refine ⟨fun i => (hT i).1, ?_⟩
  have hval : ∀ i : Fin 3, fderiv ℝ (piolaField ω Φ i) x (Pi.single i 1) = _ :=
    fun i => (hT i).2 (Pi.single i 1)
  simp only [Fin.sum_univ_three]
  rw [hval 0, hval 1, hval 2]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  have h01 := hsymm (Pi.single 1 1) (Pi.single 0 1)
  have h02 := hsymm (Pi.single 2 1) (Pi.single 0 1)
  have h12 := hsymm (Pi.single 2 1) (Pi.single 1 1)
  have e11 : (1 + 1 : Fin 3) = 2 := rfl
  have e12 : (1 + 2 : Fin 3) = 0 := rfl
  have e21 : (2 + 1 : Fin 3) = 0 := rfl
  have e22 : (2 + 2 : Fin 3) = 1 := rfl
  rw [e11, e12, e21, e22, h01, h02, h12]
  have hc : ∀ j : Fin 3, fderiv ℝ Φ x (Pi.single j 1) = tubePartial Φ j x := fun _ => rfl
  simp only [hc]
  have htr := trace_triple (fderiv ℝ ω (Φ x)) (tubePartial Φ 0 x) (tubePartial Φ 1 x)
    (tubePartial Φ 2 x)
  have hcan := second_order_cancel (ω (Φ x)) (tubePartial Φ 0 x) (tubePartial Φ 1 x)
    (tubePartial Φ 2 x) (fderiv ℝ (fderiv ℝ Φ) x (Pi.single 0 1) (Pi.single 1 1))
    (fderiv ℝ (fderiv ℝ Φ) x (Pi.single 0 1) (Pi.single 2 1))
    (fderiv ℝ (fderiv ℝ Φ) x (Pi.single 1 1) (Pi.single 2 1))
  rw [show vectorFieldDivergence ω (Φ x) = ∑ k, fderiv ℝ ω (Φ x) (Pi.single k 1) k from rfl]
  linarith

/-- **Helmholtz's third vortex theorem** (FL-62, part of FL-07). Let `Φ` be a `C²`
parametrization of a solid tube over the box `[s₀, s₁] × [0, 1]²` and `ω` a `C¹` vector
field, divergence-free on the tube, whose lateral faces `u ∈ {0, 1}` and `v ∈ {0, 1}` are
vortex surfaces. Then the vorticity flux through the cross-section `s = s₀` equals the flux
through `s = s₁`. -/
theorem helmholtz_vortex_tube_strength_eq
    (ω Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (s₀ s₁ : ℝ) (U V : Set (Fin 3 → ℝ))
    (hle : s₀ ≤ s₁) (hUopen : IsOpen U) (hBox : vortexTubeBox s₀ s₁ ⊆ U)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hVopen : IsOpen V)
    (hImage : MapsTo Φ (vortexTubeBox s₀ s₁) V) (hω : ContDiffOn ℝ 1 ω V)
    (hDivFree : ∀ p ∈ vortexTubeBox s₀ s₁, vectorFieldDivergence ω (Φ p) = 0)
    (hSideU : ∀ p ∈ vortexTubeBox s₀ s₁, (p 1 = 0 ∨ p 1 = 1) →
      ω (Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 2 p) = 0)
    (hSideV : ∀ p ∈ vortexTubeBox s₀ s₁, (p 2 = 0 ∨ p 2 = 1) →
      ω (Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 1 p) = 0) :
    vortexTubeStrength ω Φ s₀ = vortexTubeStrength ω Φ s₁ := by
  have hab : (![s₀, 0, 0] : Fin 3 → ℝ) ≤ ![s₁, 1, 1] := by
    intro k
    fin_cases k <;> simp [hle]
  -- The Piola identity and `div ω = 0` make the Piola field divergence-free on the box.
  have hpt : ∀ p ∈ vortexTubeBox s₀ s₁,
      (∀ i, DifferentiableAt ℝ (piolaField ω Φ i) p) ∧
        ∑ i, fderiv ℝ (piolaField ω Φ i) p (Pi.single i 1) = 0 := by
    intro p hp
    have hΦp : ContDiffAt ℝ 2 Φ p := hΦ.contDiffAt (hUopen.mem_nhds (hBox hp))
    have hωp : DifferentiableAt ℝ ω (Φ p) :=
      (hω.contDiffAt (hVopen.mem_nhds (hImage hp))).differentiableAt (by norm_num)
    obtain ⟨hd, hsum⟩ := piola_identity ω Φ p hΦp hωp
    exact ⟨hd, by rw [hsum, hDivFree p hp, zero_mul]⟩
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' ![s₀, 0, 0] ![s₁, 1, 1] hab
    (piolaField ω Φ) (fun i p => fderiv ℝ (piolaField ω Φ i) p) ∅ countable_empty
    (fun i p hp => ((hpt p hp).1 i).continuousAt.continuousWithinAt)
    (fun p hp i => ((hpt p ⟨fun k => (hp.1 k trivial).1.le,
      fun k => (hp.1 k trivial).2.le⟩).1 i).hasFDerivAt)
    (integrableOn_zero.congr_fun (fun p hp => ((hpt p hp).2).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
    (fun p hp => (hpt p hp).2), integral_zero] at hdiv
  -- The lateral faces carry no flux.
  have hface : ∀ (i : Fin 3) (t : ℝ), t ∈ Icc ((![s₀, 0, 0] : Fin 3 → ℝ) i) (![s₁, 1, 1] i) →
      (∀ p ∈ vortexTubeBox s₀ s₁, p i = t → piolaField ω Φ i p = 0) →
      (∫ y in Icc ((![s₀, 0, 0] : Fin 3 → ℝ) ∘ i.succAbove) (![s₁, 1, 1] ∘ i.succAbove),
        piolaField ω Φ i (i.insertNth t y)) = 0 := by
    intro i t ht hzero
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
      (fun y hy => hzero _ (Fin.insertNth_mem_Icc.2 ⟨ht, hy⟩)
        (Fin.insertNth_apply_same _ _ _))).trans ?_
    exact integral_zero _ _
  have hU1 : ∀ p ∈ vortexTubeBox s₀ s₁, (p 1 = 0 ∨ p 1 = 1) → piolaField ω Φ 1 p = 0 := by
    intro p hp h1
    have e11 : (1 + 1 : Fin 3) = 2 := rfl
    have e12 : (1 + 2 : Fin 3) = 0 := rfl
    simp only [piolaField, e11, e12]
    rw [← cross_anticomm, dotProduct_neg, hSideU p hp h1, neg_zero]
  have hcap : ∀ t : ℝ,
      (∫ y in Icc ((![s₀, 0, 0] : Fin 3 → ℝ) ∘ (0 : Fin 3).succAbove)
        (![s₁, 1, 1] ∘ (0 : Fin 3).succAbove),
        piolaField ω Φ 0 ((0 : Fin 3).insertNth t y)) = vortexTubeStrength ω Φ t := by
    intro t
    have h0 : (![s₀, 0, 0] : Fin 3 → ℝ) ∘ (0 : Fin 3).succAbove = 0 := by
      funext j
      fin_cases j <;> rfl
    have h1 : (![s₁, 1, 1] : Fin 3 → ℝ) ∘ (0 : Fin 3).succAbove = 1 := by
      funext j
      fin_cases j <;> rfl
    rw [h0, h1]
    simp only [Fin.insertNth_zero']
    rfl
  have hdiv' : (0 : ℝ) = ∑ i : Fin 3,
      ((∫ y in Icc ((![s₀, 0, 0] : Fin 3 → ℝ) ∘ i.succAbove) (![s₁, 1, 1] ∘ i.succAbove),
          piolaField ω Φ i (i.insertNth ((![s₁, 1, 1] : Fin 3 → ℝ) i) y)) -
        ∫ y in Icc ((![s₀, 0, 0] : Fin 3 → ℝ) ∘ i.succAbove) (![s₁, 1, 1] ∘ i.succAbove),
          piolaField ω Φ i (i.insertNth ((![s₀, 0, 0] : Fin 3 → ℝ) i) y)) := hdiv
  rw [Fin.sum_univ_three, hcap, hcap,
    hface 1 _ ⟨hab 1, le_rfl⟩ (fun p hp h => hU1 p hp (Or.inr (by simpa using h))),
    hface 1 _ ⟨le_rfl, hab 1⟩ (fun p hp h => hU1 p hp (Or.inl (by simpa using h))),
    hface 2 _ ⟨hab 2, le_rfl⟩ (fun p hp h => hSideV p hp (Or.inr (by simpa using h))),
    hface 2 _ ⟨le_rfl, hab 2⟩ (fun p hp h => hSideV p hp (Or.inl (by simpa using h)))] at hdiv'
  have hs₀ : (![s₀, 0, 0] : Fin 3 → ℝ) 0 = s₀ := rfl
  have hs₁ : (![s₁, 1, 1] : Fin 3 → ℝ) 0 = s₁ := rfl
  rw [hs₀, hs₁] at hdiv'
  linarith

end Coelestis.ContinuumMechanics
