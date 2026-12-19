-- `import Mathlib` rather than a targeted list, and the reason is measured, not stylistic:
-- `SeminormedAddCommGroup (E →L[ℝ] ℂ)` -- needed for the operator-norm step in
-- `hasTemperateGrowth_cexp_comp_clm` -- is NOT synthesizable from
-- `Mathlib.Analysis.Normed.Operator.Basic` (nor from `.NormedSpace`, `.Bilinear`, `.Compact`,
-- `.BoundedLinearMaps`, `Mathlib.Analysis.RCLike.Basic`, `Mathlib.Analysis.Complex.Basic`,
-- `Mathlib.Analysis.InnerProductSpace.Basic`, ... ), while the same synthesis at codomain `ℝ`
-- succeeds from `Operator.Basic` alone.  Only the full import makes the `ℂ` case resolve.
import Mathlib
import AnalysisBase.HarmonicAnalysis.GaussProfile

/-!
# The source-normalized velocity transform as an equivalence, and its four transport laws

`CylinderFourier.srcFtCLM` (`SourceNormalized/EtaDeriv.lean`) is the source's unnormalized velocity
transform `g ↦ ∫ e^{-i⟪v,·⟫} g v`, built as a continuous linear **map** on `𝓢`. This file upgrades
it to a continuous linear **equivalence** and records the four laws a transport bundle needs.

## What is here

* `CylinderFourier.srcFtCLE` — the equivalence, with `srcFtCLE_toCLM` certifying that its underlying
  map is `srcFtCLM` **definitionally**. It is a composition, not a construction: Mathlib supplies
  the Fourier equivalence on `𝓢` (`FourierTransform.fourierCLE`) and the frequency dilation
  `η ↦ (2π)⁻¹ η` is invertible because `2π ≠ 0` (`dilCLE`).
* `CylinderFourier.velMulCLM` / `CylinderFourier.etaDerivMulti` and **`srcFtCLM_velMul`** — the
  multi-index form of the `∂_η ↔ v·` duality:
  `srcFt (v^γ g) = i^{|γ|} · ∂_η^γ (srcFt g)`, with the source's clean constant and **no `2π`**.
* `CylinderFourier.chirpMulCLM` and **`srcFtCLM_chirpMul`** — multiplication by the unimodular
  chirp `v ↦ e^{i⟪c,v⟫}` transforms into **translation** of the frequency variable by `c`. This is
  the Fourier-side content behind `GaussProfile.translate`.
* **`srcFtCLM_lineDeriv`** — the mirror law `srcFt (∂_{e_j} g) η = i η_j · srcFt g η`.
* `CylinderFourier.conjCLM` and **`srcFtCLM_conj`** — the conjugation law
  `srcFt (conj ∘ g) η = conj (srcFt g (-η))`. It is the law that lets a *velocity*-side realness
  statement be read off a *frequency*-side conjugate symmetry, which conjugate symmetry of the
  symbols alone does not give: the transform has to be crossed.
* `GaussProfile.toVel` — the velocity function whose source transform is a prescribed Gaussian
  profile, i.e. the profile read on the *velocity* side rather than the frequency side.

## Two deliberate choices, recorded so a later reader does not "simplify" them

**`srcFtCLM_velMul` peels one coordinate at a time and never realizes the multi-index as a word.**
`etaDerivWord_srcFtCLM` (`SourceNormalized/EtaDeriv.lean`) proves the same duality per *word*, and
it is tempting to obtain the multi-index form by exhibiting a word whose letter multiplicities are
`γ`. That realization is a known open item in the consumer repository's deferral register
(`MATH-P07-wordindex`), and this file is written so that it is not needed: `coordMulIter` and
`etaDerivIter` iterate a *single* coordinate, `listMulCLM`/`listDerivCLM` fold over
`List.finRange n`, and `Fin.prod_univ_def` / `Fin.sum_univ_def` connect the fold to the `Finset`
product and sum. Nothing here inspects an ordering of letters.

**`velMonomial` is spelled out rather than imported.** Its body `∏ j, (v j : ℂ)^{γ j}` is
*syntactically identical* to `LandauDamping.Nonlinear.velocityMonomial`, so a consumer's rewrite is
`rfl`; it is restated here only because this library may not depend on that one.

## The chirp's temperate growth

`hasTemperateGrowth_cexp_comp_clm` is the only analytic ingredient this file adds: if `L` is a
continuous **real**-linear map into `ℂ` with purely imaginary values, then `exp ∘ L` has temperate
growth. Every iterated derivative of `exp ∘ L` is bounded by `‖L‖^m` — *uniformly in the point*,
because `‖exp (L x)‖ = 1` — so the temperate bound holds at polynomial degree `0`. The induction is
`‖D^{m+1} f‖ = ‖D^m (fderiv f)‖ = ‖D^m (T ∘ f)‖ ≤ ‖T‖·‖D^m f‖` with `T z = z • L`, using
`norm_iteratedFDeriv_fderiv` and `ContinuousLinearMap.norm_iteratedFDeriv_comp_left`.
-/

open scoped SchwartzMap FourierTransform LineDeriv ComplexConjugate

namespace CylinderFourier

open MeasureTheory

variable {n : ℕ}

/-! ## The equivalence -/

/-- Composition with the frequency dilation `η ↦ (2π)⁻¹ η`, as an equivalence on `𝓢`. -/
noncomputable def dilCLE (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE n))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE n).symm)
    (fun f => by
      ext x
      change f ((twoPiInvCLE n) ((twoPiInvCLE n).symm x)) = f x
      rw [ContinuousLinearEquiv.apply_symm_apply])
    (fun f => by
      ext x
      change f ((twoPiInvCLE n).symm ((twoPiInvCLE n) x)) = f x
      rw [ContinuousLinearEquiv.symm_apply_apply])

/-- **The source's velocity transform as a continuous linear equivalence on `𝓢`.**

Mathlib's Fourier equivalence followed by the `(2π)⁻¹` frequency dilation, so that the underlying
map is `srcFtCLM` on the nose (`srcFtCLE_toCLM`, `rfl`). -/
noncomputable def srcFtCLE (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).trans (dilCLE n)

/-- The equivalence's underlying continuous linear map **is** `srcFtCLM`. -/
theorem srcFtCLE_toCLM (n : ℕ) :
    ((srcFtCLE n : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] _) :
      𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      = srcFtCLM n := rfl

@[simp] theorem srcFtCLE_apply (n : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLE n g = srcFtCLM n g := rfl

/-- The inverse really inverts `srcFtCLM`. -/
theorem srcFtCLM_symm_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLM n ((srcFtCLE n).symm g) = g := by
  rw [← srcFtCLE_apply]
  exact (srcFtCLE n).apply_symm_apply g

/-! ## Velocity monomials and the multi-index `∂_η ↔ v·` duality -/

/-- The velocity monomial `v^γ = ∏_j v_j^{γ_j}`, complex-valued.

Body-identical to `LandauDamping.Nonlinear.velocityMonomial`, so a consumer's identification is
`rfl`; restated here only because this library may not depend on that one. -/
noncomputable def velMonomial (γ : Fin n → ℕ) (v : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∏ j, ((v j : ℝ) : ℂ) ^ γ j

/-- Multiplication by `v_i^m`, as an iterate of `coordMulCLM i`. -/
noncomputable def coordMulIter (i : Fin n) :
    ℕ → (𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  | 0 => ContinuousLinearMap.id ℂ _
  | m + 1 => (coordMulCLM i).comp (coordMulIter i m)

/-- The `m`-fold `η`-derivative along the `i`-th coordinate. -/
noncomputable def etaDerivIter (i : Fin n) :
    ℕ → (𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  | 0 => ContinuousLinearMap.id ℂ _
  | m + 1 => (LineDeriv.lineDerivOpCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (EuclideanSpace.single i (1 : ℝ))).comp (etaDerivIter i m)

@[simp] theorem coordMulIter_apply (i : Fin n) (m : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    coordMulIter i m g v = ((v i : ℝ) : ℂ) ^ m * g v := by
  induction m generalizing g with
  | zero => simp [coordMulIter]
  | succ m ih =>
      rw [coordMulIter, ContinuousLinearMap.comp_apply, coordMulCLM_apply, ih, pow_succ]
      ring

theorem etaDerivIter_smul (i : Fin n) (m : ℕ) (c : ℂ) (x : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    etaDerivIter i m (c • x) = c • etaDerivIter i m x := by
  simp

/-- The first-order duality, solved for the multiplication side: the `(-i)` of
`lineDerivOp_srcFtCLM` inverts to `i`. -/
theorem srcFtCLM_coordMul (i : Fin n) (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLM n (coordMulCLM i h)
      = Complex.I • ∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))}
          (srcFtCLM n h) := by
  rw [lineDerivOp_srcFtCLM, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The single-coordinate duality at order `m`: `srcFt (v_i^m g) = i^m · ∂_{η_i}^m (srcFt g)`. -/
theorem srcFtCLM_coordMulIter (i : Fin n) (m : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLM n (coordMulIter i m g)
      = (Complex.I ^ m) • etaDerivIter i m (srcFtCLM n g) := by
  induction m generalizing g with
  | zero => simp [coordMulIter, etaDerivIter]
  | succ m ih =>
      rw [coordMulIter, ContinuousLinearMap.comp_apply, srcFtCLM_coordMul, ih, etaDerivIter,
        ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply,
        LineDeriv.lineDerivOp_smul, smul_smul, pow_succ]
      congr 1
      ring

/-- Multiplication by `∏_{i ∈ l} v_i^{γ_i}`, folded over a list of coordinates. -/
noncomputable def listMulCLM (γ : Fin n → ℕ) :
    List (Fin n) → (𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  | [] => ContinuousLinearMap.id ℂ _
  | i :: l => (coordMulIter i (γ i)).comp (listMulCLM γ l)

/-- The matching fold of `η`-derivatives. -/
noncomputable def listDerivCLM (γ : Fin n → ℕ) :
    List (Fin n) → (𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  | [] => ContinuousLinearMap.id ℂ _
  | i :: l => (etaDerivIter i (γ i)).comp (listDerivCLM γ l)

theorem listMulCLM_apply (γ : Fin n → ℕ) (l : List (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : EuclideanSpace ℝ (Fin n)) :
    listMulCLM γ l g v = (l.map fun i => ((v i : ℝ) : ℂ) ^ γ i).prod * g v := by
  induction l generalizing g with
  | nil => simp [listMulCLM]
  | cons i l ih =>
      rw [listMulCLM, ContinuousLinearMap.comp_apply, coordMulIter_apply, ih]
      simp only [List.map_cons, List.prod_cons]
      ring

theorem srcFtCLM_listMul (γ : Fin n → ℕ) (l : List (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLM n (listMulCLM γ l g)
      = (Complex.I ^ (l.map γ).sum) • listDerivCLM γ l (srcFtCLM n g) := by
  induction l generalizing g with
  | nil => simp [listMulCLM, listDerivCLM]
  | cons i l ih =>
      rw [listMulCLM, ContinuousLinearMap.comp_apply, srcFtCLM_coordMulIter, ih,
        etaDerivIter_smul, listDerivCLM, ContinuousLinearMap.comp_apply, smul_smul]
      simp only [List.map_cons, List.sum_cons, pow_add]

/-- **Multiplication by the velocity monomial `v^γ`**, as a continuous linear operator on `𝓢`. -/
noncomputable def velMulCLM (γ : Fin n → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  listMulCLM γ (List.finRange n)

/-- **The multi-index `η`-derivative `∂_η^γ`**, obtained by peeling one coordinate at a time. -/
noncomputable def etaDerivMulti (γ : Fin n → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  listDerivCLM γ (List.finRange n)

@[simp] theorem velMulCLM_apply (γ : Fin n → ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    velMulCLM γ g v = velMonomial γ v * g v := by
  rw [velMulCLM, listMulCLM_apply, velMonomial, Fin.prod_univ_def]

/-- **The multi-index `∂_η ↔ v·` duality**: `srcFt (v^γ g) = i^{|γ|} · ∂_η^γ (srcFt g)`.

The constant is the source's clean `i^{|γ|}`, with **no `2π`** — the `(2π)`s of the dilation and of
Mathlib's Fourier derivative law cancel exactly, as in `lineDerivOp_srcFtCLM`.

The multi-index is never realized as a word; see the module docstring. -/
theorem srcFtCLM_velMul (γ : Fin n → ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLM n (velMulCLM γ g)
      = (Complex.I ^ (∑ j, γ j)) • etaDerivMulti γ (srcFtCLM n g) := by
  rw [velMulCLM, srcFtCLM_listMul, etaDerivMulti, Fin.sum_univ_def]

/-! ## The chirp, and its transform -/

/-- **A unimodular character has temperate growth.** If `L : E →L[ℝ] ℂ` takes purely imaginary
values then `x ↦ exp (L x)` is smooth with *uniformly bounded* iterated derivatives, hence
temperate at polynomial degree `0`. -/
theorem hasTemperateGrowth_cexp_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (hL : ∀ x, (L x).re = 0) :
    Function.HasTemperateGrowth (fun x => Complex.exp (L x)) := by
  have hnorm1 : ∀ x, ‖Complex.exp (L x)‖ = 1 := by
    intro x
    rw [Complex.norm_exp, hL x, Real.exp_zero]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => Complex.exp (L x)) := L.contDiff.cexp
  set T : ℂ →L[ℝ] (E →L[ℝ] ℂ) := (ContinuousLinearMap.id ℝ ℂ).smulRight L with hT
  have hTnorm : ‖T‖ ≤ ‖L‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun z => ?_
    have hz : T z = z • L := rfl
    rw [hz, norm_smul, mul_comm]
  have hfd : fderiv ℝ (fun y => Complex.exp (L y)) = fun y => T (Complex.exp (L y)) := by
    funext x
    have h : HasFDerivAt (fun y => Complex.exp (L y)) (Complex.exp (L x) • L) x :=
      (L.hasFDerivAt (x := x)).cexp
    exact h.fderiv
  have key : ∀ (m : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (fun y => Complex.exp (L y)) x‖ ≤ ‖L‖ ^ m := by
    intro m
    induction m with
    | zero => intro x; rw [norm_iteratedFDeriv_zero, hnorm1 x]; simp
    | succ m ih =>
        intro x
        rw [← norm_iteratedFDeriv_fderiv, hfd]
        calc ‖iteratedFDeriv ℝ m (fun y => T (Complex.exp (L y))) x‖
            ≤ ‖T‖ * ‖iteratedFDeriv ℝ m (fun y => Complex.exp (L y)) x‖ :=
              T.norm_iteratedFDeriv_comp_left (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hcd.contDiffAt
                (by exact_mod_cast le_top)
          _ ≤ ‖L‖ * ‖L‖ ^ m := mul_le_mul hTnorm (ih x) (norm_nonneg _) (norm_nonneg _)
          _ = ‖L‖ ^ (m + 1) := by ring
  exact ⟨hcd, fun m => ⟨0, ‖L‖ ^ m, fun x => by simpa using key m x⟩⟩

/-- The transport chirp `v ↦ exp (i⟪c, v⟫)`. -/
noncomputable def chirp (c : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ c v : ℝ) : ℂ))

theorem hasTemperateGrowth_chirp (c : EuclideanSpace ℝ (Fin n)) :
    Function.HasTemperateGrowth (chirp c) := by
  have hL : ∀ v : EuclideanSpace ℝ (Fin n),
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ c)) v).re = 0 := by
    intro v; simp
  exact hasTemperateGrowth_cexp_comp_clm (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ c))) hL

/-- **Multiplication by the transport chirp**, as a continuous linear operator on `𝓢`. -/
noncomputable def chirpMulCLM (c : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (chirp c)

@[simp] theorem chirpMulCLM_apply (c : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : EuclideanSpace ℝ (Fin n)) :
    chirpMulCLM c g v = chirp c v * g v := by
  rw [chirpMulCLM, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirp c), smul_eq_mul]

/-- **The chirp law**: multiplying by `e^{i⟪c,v⟫}` on the velocity side translates the
source-normalized transform by `c` on the frequency side.

`srcFt (e^{i⟪c,·⟫} g) η = srcFt g (η - c)`, with **no constant and no `2π`**. This is the Fourier
side of `GaussProfile.translate`, and it is what makes a transport chirp affordable: the profile
class is closed under the translation, at the cost of halving the Gaussian width. -/
theorem srcFtCLM_chirpMul (c : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (η : EuclideanSpace ℝ (Fin n)) :
    srcFtCLM n (chirpMulCLM c g) η = srcFtCLM n g (η - c) := by
  rw [srcFtCLM_apply, srcFtCLM_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hexp : Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
      * Complex.exp (Complex.I * ((inner ℝ c v : ℝ) : ℂ))
      = Complex.exp (-(Complex.I * ((inner ℝ v (η - c) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    have h1 : (inner ℝ v (η - c) : ℝ) = (inner ℝ v η : ℝ) - (inner ℝ c v : ℝ) := by
      rw [inner_sub_right, real_inner_comm c v]
    rw [h1]
    push_cast
    ring
  simp only [chirpMulCLM_apply, chirp]
  rw [← mul_assoc, hexp]

/-! ## The derivative law -/

/-- **The mirror duality**: `srcFt (∂_{e_j} g) η = i η_j · srcFt g η`.

A two-step composition of Mathlib's `SchwartzMap.fourier_lineDerivOp_eq` through the `(2π)⁻¹`
dilation: Mathlib contributes `2πi⟪ξ, e_j⟫` at `ξ = (2π)⁻¹η`, and the dilation contributes the
`(2π)⁻¹`, so the `2π`s cancel and the constant is the clean `i`. -/
theorem srcFtCLM_lineDeriv (j : Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (η : EuclideanSpace ℝ (Fin n)) :
    srcFtCLM n (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))} g) η
      = Complex.I * ((η j : ℝ) : ℂ) * srcFtCLM n g η := by
  have hm : (fun x : EuclideanSpace ℝ (Fin n) =>
      (inner ℝ x (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin n)) : ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip _).hasTemperateGrowth
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : srcFtCLM n (∂_{(EuclideanSpace.single j (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))} g) η
      = (𝓕 (∂_{(EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin n))} g)) ((2 * Real.pi)⁻¹ • η) := by
    rw [srcFtCLM_eq_comp]; rfl
  rw [h1, SchwartzMap.fourier_lineDerivOp_eq]
  rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hm]
  have h2 : (inner ℝ ((2 * Real.pi)⁻¹ • η)
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) : ℝ)
      = (2 * Real.pi)⁻¹ * η j := by
    rw [real_inner_smul_left, inner_single_eq_apply]
  have h3 : (𝓕 g) ((2 * Real.pi)⁻¹ • η) = srcFtCLM n g η := by
    rw [srcFtCLM_eq_comp]; rfl
  have hpiC : (Real.pi : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    positivity
  rw [h2, h3]
  have e1 : (((2 * Real.pi)⁻¹ * η j : ℝ)) • (srcFtCLM n g η)
      = ((((2 * Real.pi)⁻¹ * η j : ℝ)) : ℂ) * srcFtCLM n g η := Complex.real_smul
  have e2 : (2 * (Real.pi : ℂ) * Complex.I)
        • ((((2 * Real.pi)⁻¹ * η j : ℝ)) • (srcFtCLM n g η))
      = Complex.I * ((η j : ℝ) : ℂ) * srcFtCLM n g η := by
    rw [e1, smul_eq_mul]
    push_cast
    field_simp
  exact e2

/-! ## The conjugation law -/

/-- **Complex conjugation of a Schwartz map**, as a continuous linear operator.

It is `ℝ`-linear and **not** `ℂ`-linear — `conj` is conjugate-linear over `ℂ`, so `ℝ` is the largest
scalar field for which `SchwartzMap.postcompCLM` applies. Every other operator in this file is a
`𝓢 →L[ℂ] 𝓢`; this one is the exception, deliberately, and a consumer that wants `ℂ`-linearity here
wants something false. -/
noncomputable def conjCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem conjCLM_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    conjCLM n g v = conj (g v) := rfl

/-- `conjCLM` really is `g ↦ conj ∘ g`, on the nose. -/
theorem conjCLM_coe (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ⇑(conjCLM n g) = conj ∘ ⇑g := rfl

/-- **The conjugation law**: conjugating on the velocity side conjugates *and reflects* the
source-normalized transform.

`srcFt (conj ∘ g) η = conj (srcFt g (-η))`, with **no constant and no `2π`** — it is `srcFtCLM`'s
own normalization `srcFt g η = ∫ e^{-i⟪v,η⟫} g v` that makes the two sides match term by term, under
`integral_conj`, `Complex.exp_conj` and `inner_neg_right`.

This is the law that crosses the transform. A family of frequency-side symbols with the conjugate
symmetry `Φ_{-k}(η) = conj (Φ_k(-η))` says nothing on its own about the realness of the *velocity*
functions the symbols denote; pairing a mode with its negative in a sum needs exactly this law, and
without it the conjugate symmetry of the symbols and the realness of the object are separate facts.
Commissioned by the Landau-damping repository's P08 nonvacuity witness, whose packet realness clause
blocks on it. -/
theorem srcFtCLM_conj (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (η : EuclideanSpace ℝ (Fin n)) :
    srcFtCLM n (conjCLM n g) η = conj (srcFtCLM n g (-η)) := by
  have hconj : ∫ v : EuclideanSpace ℝ (Fin n),
        conj (Complex.exp (-(Complex.I * ((inner ℝ v (-η) : ℝ) : ℂ))) * g v)
      = conj (∫ v : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(Complex.I * ((inner ℝ v (-η) : ℝ) : ℂ))) * g v) := integral_conj
  rw [srcFtCLM_apply, srcFtCLM_apply, ← hconj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hinner : (inner ℝ v (-η) : ℝ) = -(inner ℝ v η : ℝ) := by
    simp
  have hexp : conj (Complex.exp (-(Complex.I * ((inner ℝ v (-η) : ℝ) : ℂ))))
      = Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj, hinner]
    congr 1
    push_cast
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  simp only [conjCLM_apply, map_mul, hexp]

/-! ## Reading a Gaussian profile on the velocity side -/

/-- The velocity function whose source-normalized transform is the Gaussian profile `P`. -/
noncomputable def GaussProfile.toVel {τ : ℝ} (hτ : 0 < τ) (P : GaussProfile n τ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (srcFtCLE n).symm (P.toSchwartz hτ)

@[simp] theorem GaussProfile.srcFtCLM_toVel {τ : ℝ} (hτ : 0 < τ) (P : GaussProfile n τ) :
    srcFtCLM n (P.toVel hτ) = P.toSchwartz hτ :=
  srcFtCLM_symm_apply _

end CylinderFourier
