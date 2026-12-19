import Mathlib

/-!
# PL-12 · Helicity invariance on the periodic unit cube

**Theory.** Woltjer's theorem: in ideal magnetohydrodynamics the magnetic helicity
`H = ∫ A · B`, with `B = curl A`, is invariant in time.

**Setting.** Fields are maps `(Fin 3 → ℝ) → Fin 3 → ℝ` that are `1`-periodic in each Cartesian
coordinate (`TorusPeriodic`), so they are fields on the flat three-torus. Integrals are taken with
Lebesgue measure over the unit cube `[0,1]³` (`torusIntegral`). Coordinate derivatives are
Fréchet derivatives along the basis vectors (`torusPartial`), from which gradient, divergence and
curl are built.

**Results.**
* Integration by parts with no boundary terms: the cube integral of the divergence of a periodic
  `C¹` field vanishes (from Mathlib's divergence theorem on boxes, the opposite faces cancelling
  by periodicity); hence `∫ ∂ᵢ f = 0`, `∫ curl A · C = ∫ A · curl C` and
  `∫ ∇φ · B = −∫ φ div B`.
* `div curl A = 0` for `C²` fields, so a periodic gradient is orthogonal to every periodic curl.
* Gauge invariance: replacing `A` by `A + ∇χ` with `χ` periodic and `C²` leaves `H` unchanged.
* Helicity conservation: suppose `A(t, x)` is jointly `C²` in `(t, x)` and periodic in `x`, and
  `∂ₜA = v × curl A − ∇φ` (the ideal induction equation in uncurled form) with `φ(t, ·)` periodic
  and `C¹`. Then `dH/dt = 0` and `H(t) = H(0)`. No regularity of `v` is needed beyond what the
  equation itself implies.

**Proof sketch.** Differentiate under the integral sign with a uniform bound on a compact
time–space set. Mixed time–space derivatives commute (Schwarz), so `∂ₜ curl A = curl ∂ₜA`, and
curl symmetry gives `dH/dt = 2 ∫ ∂ₜA · B`. Pointwise `(v × B) · B = 0`, and `∫ ∇φ · B = 0` because
`div B = 0`.

**Not covered.** Bounded domains with boundary conditions (`B · n = 0`, gauge terms on the
boundary), multiply connected domains, weak or non-smooth solutions, existence of solutions of
the ideal MHD system, and Taylor relaxation (the minimum-energy linear force-free states).
The velocity and momentum equations play no role here: only the induction equation is assumed.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix

/-- Unit periodicity in each Cartesian coordinate: a field on the flat three-torus. -/
def TorusPeriodic {E : Type*} (f : (Fin 3 → ℝ) → E) : Prop :=
  ∀ (i : Fin 3) (x : Fin 3 → ℝ), f (x + Pi.single i 1) = f x

/-- Integral over the unit cube `[0,1]³`, one period cell. -/
noncomputable def torusIntegral (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x in Icc (0 : Fin 3 → ℝ) 1, f x

/-- Coordinate partial derivative `∂ᵢ f`, the Fréchet derivative along the `i`-th basis vector. -/
noncomputable def torusPartial (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Divergence `∑ᵢ ∂ᵢ Fᵢ`. -/
noncomputable def torusDiv (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, torusPartial i (fun y => F y i) x

private lemma torus_insertNth_one_eq (i : Fin 3) (y : Fin 2 → ℝ) :
    (Fin.insertNth i (1 : ℝ) y : Fin 3 → ℝ) = Fin.insertNth i (0 : ℝ) y + Pi.single i 1 := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

/-- **Periodic divergence theorem.** The cube integral of the divergence of a periodic `C¹`
field vanishes. -/
theorem torusIntegral_div_eq_zero (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hSmooth : ContDiff ℝ 1 F) (hPer : TorusPeriodic F) :
    torusIntegral (torusDiv F) = 0 := by
  have hComp (i : Fin 3) : ContDiff ℝ 1 (fun y => F y i) := contDiff_pi.1 hSmooth i
  have hDiv := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) 0 1 zero_le_one
    (fun i y => F y i) (fun i y => fderiv ℝ (fun y => F y i) y) ∅ countable_empty
    (fun i => (hComp i).continuous.continuousOn)
    (fun x _ i => ((hComp i).differentiable one_ne_zero x).hasFDerivAt)
    (by
      apply Continuous.integrableOn_Icc
      exact continuous_finsetSum _ fun i _ =>
        ((hComp i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  unfold torusIntegral torusDiv torusPartial
  rw [hDiv]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_zero]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [torus_insertNth_one_eq, hPer]


/-- Gradient `(∂₀φ, ∂₁φ, ∂₂φ)`. -/
noncomputable def torusGrad (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => torusPartial i φ x

/-- Cartesian curl. -/
noncomputable def torusCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![torusPartial 1 (fun y => A y 2) x - torusPartial 2 (fun y => A y 1) x,
    torusPartial 2 (fun y => A y 0) x - torusPartial 0 (fun y => A y 2) x,
    torusPartial 0 (fun y => A y 1) x - torusPartial 1 (fun y => A y 0) x]

/-- Magnetic helicity `∫ A · curl A` over one period cell. -/
noncomputable def torusHelicity (A : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  torusIntegral (fun x => A x ⬝ᵥ torusCurl A x)

private lemma torusPartial_mul (i : Fin 3) {f g : (Fin 3 → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Fin 3 → ℝ) :
    torusPartial i (fun y => f y * g y) x = torusPartial i f x * g x + f x * torusPartial i g x := by
  unfold torusPartial
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma torusPartial_sub (i : Fin 3) {f g : (Fin 3 → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Fin 3 → ℝ) :
    torusPartial i (fun y => f y - g y) x = torusPartial i f x - torusPartial i g x := by
  unfold torusPartial
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

private lemma torusPartial_add (i : Fin 3) {f g : (Fin 3 → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Fin 3 → ℝ) :
    torusPartial i (fun y => f y + g y) x = torusPartial i f x + torusPartial i g x := by
  unfold torusPartial
  rw [fderiv_fun_add (hf x) (hg x)]
  rfl

lemma continuous_torusPartial (i : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (torusPartial i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma contDiff_torusPartial (i : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (torusPartial i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_torusCurl {A : (Fin 3 → ℝ) → Fin 3 → ℝ} (hA : ContDiff ℝ 1 A) :
    Continuous (torusCurl A) := by
  have h (i j : Fin 3) : Continuous (torusPartial i (fun y => A y j)) :=
    continuous_torusPartial i (contDiff_pi.1 hA j)
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp [torusCurl] <;> fun_prop

lemma torusIntegral_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    torusIntegral (fun x => f x - g x) = torusIntegral f - torusIntegral g :=
  integral_sub (hf.integrableOn_Icc) (hg.integrableOn_Icc)

/-- Pointwise divergence of a cross product. -/
lemma torusDiv_cross {A C : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hA : Differentiable ℝ A) (hC : Differentiable ℝ C) (x : Fin 3 → ℝ) :
    torusDiv (fun y => A y ⨯₃ C y) x = torusCurl A x ⬝ᵥ C x - A x ⬝ᵥ torusCurl C x := by
  have hAi (j : Fin 3) : Differentiable ℝ (fun y => A y j) := differentiable_pi.1 hA j
  have hCi (j : Fin 3) : Differentiable ℝ (fun y => C y j) := differentiable_pi.1 hC j
  simp only [torusDiv, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [torusPartial_sub (f := fun y => A y 1 * C y 2) (g := fun y => A y 2 * C y 1) _
      ((hAi 1).mul (hCi 2)) ((hAi 2).mul (hCi 1)),
    torusPartial_sub (f := fun y => A y 2 * C y 0) (g := fun y => A y 0 * C y 2) _
      ((hAi 2).mul (hCi 0)) ((hAi 0).mul (hCi 2)),
    torusPartial_sub (f := fun y => A y 0 * C y 1) (g := fun y => A y 1 * C y 0) _
      ((hAi 0).mul (hCi 1)) ((hAi 1).mul (hCi 0))]
  simp only [torusPartial_mul _ (hAi _) (hCi _)]
  simp only [torusCurl, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring


private lemma torusPeriodic_component {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (hPer : TorusPeriodic F) (j : Fin 3) :
    TorusPeriodic (fun y => F y j) := fun i x => by simp only [hPer i x]

/-- Curl is symmetric for the integrated pairing of periodic `C¹` fields. -/
theorem torusIntegral_curl_dot_eq (A C : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hA : ContDiff ℝ 1 A) (hC : ContDiff ℝ 1 C)
    (hAPer : TorusPeriodic A) (hCPer : TorusPeriodic C) :
    torusIntegral (fun x => torusCurl A x ⬝ᵥ C x) =
      torusIntegral (fun x => A x ⬝ᵥ torusCurl C x) := by
  have hAi (j : Fin 3) : ContDiff ℝ 1 (fun y => A y j) := contDiff_pi.1 hA j
  have hCi (j : Fin 3) : ContDiff ℝ 1 (fun y => C y j) := contDiff_pi.1 hC j
  have hCross : ContDiff ℝ 1 (fun y => A y ⨯₃ C y) := by
    refine contDiff_pi.2 fun j => ?_
    have h1 := hAi 0; have h2 := hAi 1; have h3 := hAi 2
    have h4 := hCi 0; have h5 := hCi 1; have h6 := hCi 2
    fin_cases j <;> simp [cross_apply] <;> fun_prop
  have hPer : TorusPeriodic (fun y => A y ⨯₃ C y) := fun i x => by simp only [hAPer i x, hCPer i x]
  have hZero := torusIntegral_div_eq_zero _ hCross hPer
  have hEq : torusDiv (fun y => A y ⨯₃ C y) =
      fun x => torusCurl A x ⬝ᵥ C x - A x ⬝ᵥ torusCurl C x :=
    funext (torusDiv_cross (hA.differentiable one_ne_zero) (hC.differentiable one_ne_zero))
  rw [hEq, torusIntegral_sub] at hZero
  · linarith
  · exact (continuous_torusCurl hA).dotProduct hC.continuous
  · exact hA.continuous.dotProduct (continuous_torusCurl hC)

/-- Pointwise divergence of a scalar multiple. -/
lemma torusDiv_smul {φ : (Fin 3 → ℝ) → ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hφ : Differentiable ℝ φ) (hB : Differentiable ℝ B) (x : Fin 3 → ℝ) :
    torusDiv (fun y => φ y • B y) x = torusGrad φ x ⬝ᵥ B x + φ x * torusDiv B x := by
  have hBi (j : Fin 3) : Differentiable ℝ (fun y => B y j) := differentiable_pi.1 hB j
  simp only [torusDiv, torusGrad, dotProduct, Pi.smul_apply, smul_eq_mul,
    torusPartial_mul _ hφ (hBi _), Finset.mul_sum, Finset.sum_add_distrib]

/-- Integration by parts for the gradient on the periodic cube. -/
theorem torusIntegral_grad_dot_eq (φ : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hB : ContDiff ℝ 1 B)
    (hφPer : TorusPeriodic φ) (hBPer : TorusPeriodic B) :
    torusIntegral (fun x => torusGrad φ x ⬝ᵥ B x) =
      -torusIntegral (fun x => φ x * torusDiv B x) := by
  have hSmul : ContDiff ℝ 1 (fun y => φ y • B y) := hφ.smul hB
  have hPer : TorusPeriodic (fun y => φ y • B y) := fun i x => by simp only [hφPer i x, hBPer i x]
  have hZero := torusIntegral_div_eq_zero _ hSmul hPer
  have hEq : torusDiv (fun y => φ y • B y) =
      fun x => torusGrad φ x ⬝ᵥ B x - (-(φ x * torusDiv B x)) := by
    funext x
    rw [torusDiv_smul (hφ.differentiable one_ne_zero) (hB.differentiable one_ne_zero)]
    ring
  have hGrad : Continuous (torusGrad φ) := continuous_pi fun i => continuous_torusPartial i hφ
  have hDivB : Continuous (torusDiv B) :=
    continuous_finsetSum _ fun i _ => continuous_torusPartial i (contDiff_pi.1 hB i)
  rw [hEq, torusIntegral_sub (hGrad.dotProduct hB.continuous) (show Continuous (fun x => -(φ x * torusDiv B x)) from
    (hφ.continuous.mul hDivB).neg)]
    at hZero
  have hNeg : torusIntegral (fun x => -(φ x * torusDiv B x)) =
      -torusIntegral (fun x => φ x * torusDiv B x) := integral_neg _
  linarith


/-- The integral of a coordinate derivative of a periodic `C¹` function vanishes. -/
theorem torusIntegral_partial_eq_zero (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hPer : TorusPeriodic f) :
    torusIntegral (torusPartial i f) = 0 := by
  have hSingle : ContDiff ℝ 1 (fun y => (Pi.single i (f y) : Fin 3 → ℝ)) :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) i).contDiff.comp hf
  have hP : TorusPeriodic (fun y => (Pi.single i (f y) : Fin 3 → ℝ)) :=
    fun k x => by simp only [hPer k x]
  have hEq : torusDiv (fun y => (Pi.single i (f y) : Fin 3 → ℝ)) = torusPartial i f := by
    funext x
    unfold torusDiv
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hzero : (fun y => (Pi.single i (f y) : Fin 3 → ℝ) j) = fun _ => 0 := by
        funext y; simp [hji]
      rw [hzero]
      simp [torusPartial]
    · simp
  rw [← hEq]
  exact torusIntegral_div_eq_zero _ hSingle hP

lemma torusPeriodic_torusPartial (i : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (hPer : TorusPeriodic f) :
    TorusPeriodic (torusPartial i f) := by
  intro k x
  unfold torusPartial
  have hshift : (fun y => f (y + Pi.single k 1)) = f := funext fun y => hPer k y
  rw [← fderiv_comp_add_right, hshift]

lemma torusPeriodic_torusCurl {A : (Fin 3 → ℝ) → Fin 3 → ℝ} (hPer : TorusPeriodic A) :
    TorusPeriodic (torusCurl A) := by
  intro k x
  have h (i j : Fin 3) := torusPeriodic_torusPartial i (torusPeriodic_component hPer j) k x
  simp only [torusCurl, h]

lemma contDiff_torusCurl {A : (Fin 3 → ℝ) → Fin 3 → ℝ} (hA : ContDiff ℝ 2 A) :
    ContDiff ℝ 1 (torusCurl A) := by
  have h (i j : Fin 3) : ContDiff ℝ 1 (torusPartial i (fun y => A y j)) :=
    contDiff_torusPartial i (contDiff_pi.1 hA j)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k <;> simp only [torusCurl] <;> simp <;> fun_prop

/-- Mixed coordinate derivatives of a `C²` function commute. -/
lemma torusPartial_comm (i j : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin 3 → ℝ) :
    torusPartial i (torusPartial j f) x = torusPartial j (torusPartial i f) x := by
  unfold torusPartial
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _),
    fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The divergence of the curl of a `C²` field vanishes. -/
theorem torusDiv_torusCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (hA : ContDiff ℝ 2 A)
    (x : Fin 3 → ℝ) : torusDiv (torusCurl A) x = 0 := by
  have hAi (j : Fin 3) : ContDiff ℝ 2 (fun y => A y j) := contDiff_pi.1 hA j
  have hD (i j : Fin 3) : Differentiable ℝ (torusPartial i (fun y => A y j)) :=
    (contDiff_torusPartial i (hAi j)).differentiable one_ne_zero
  simp only [torusDiv, torusCurl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [torusPartial_sub _ (hD 1 2) (hD 2 1), torusPartial_sub _ (hD 2 0) (hD 0 2),
    torusPartial_sub _ (hD 0 1) (hD 1 0),
    torusPartial_comm 0 1 (hAi 2), torusPartial_comm 0 2 (hAi 1),
    torusPartial_comm 1 2 (hAi 0)]
  ring

/-- A periodic gradient is orthogonal to the curl of a periodic `C²` potential. -/
theorem torusIntegral_grad_dot_curl_eq_zero (φ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 2 A)
    (hφPer : TorusPeriodic φ) (hAPer : TorusPeriodic A) :
    torusIntegral (fun x => torusGrad φ x ⬝ᵥ torusCurl A x) = 0 := by
  rw [torusIntegral_grad_dot_eq φ _ hφ (contDiff_torusCurl hA) hφPer (torusPeriodic_torusCurl hAPer)]
  simp [torusDiv_torusCurl A hA, torusIntegral]


/-- The curl of a `C²` gradient vanishes. -/
lemma torusCurl_torusGrad {χ : (Fin 3 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 3 → ℝ) :
    torusCurl (torusGrad χ) x = 0 := by
  ext k
  fin_cases k <;> simp only [torusCurl, torusGrad] <;> simp [torusPartial_comm _ _ hχ]

/-- **Gauge invariance.** Adding a periodic gradient to a periodic `C¹` potential leaves the
helicity unchanged. -/
theorem torusHelicity_gauge (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (χ : (Fin 3 → ℝ) → ℝ)
    (hA : ContDiff ℝ 1 A) (hχ : ContDiff ℝ 2 χ)
    (hAPer : TorusPeriodic A) (hχPer : TorusPeriodic χ) :
    torusHelicity (fun x => A x + torusGrad χ x) = torusHelicity A := by
  have hGrad : ContDiff ℝ 1 (torusGrad χ) :=
    contDiff_pi.2 fun i => contDiff_torusPartial i hχ
  have hGradPer : TorusPeriodic (torusGrad χ) := fun k x => by
    funext i; exact torusPeriodic_torusPartial i hχPer k x
  have hCurl : torusCurl (fun x => A x + torusGrad χ x) = torusCurl A := by
    funext x
    have hAi (j : Fin 3) : Differentiable ℝ (fun y => A y j) :=
      (contDiff_pi.1 hA j).differentiable one_ne_zero
    have hGi (j : Fin 3) : Differentiable ℝ (fun y => torusGrad χ y j) :=
      (contDiff_pi.1 hGrad j).differentiable one_ne_zero
    have hAdd (i j : Fin 3) : torusPartial i (fun y => (A y + torusGrad χ y) j) x =
        torusPartial i (fun y => A y j) x + torusPartial i (fun y => torusGrad χ y j) x :=
      torusPartial_add i (hAi j) (hGi j) x
    have hZero := torusCurl_torusGrad hχ x
    ext k
    have hZk := congrFun hZero k
    fin_cases k <;> simp only [torusCurl] at hZk ⊢ <;> simp only [hAdd] <;> simp at hZk ⊢ <;>
      linarith
  have hSym := torusIntegral_curl_dot_eq (torusGrad χ) A hGrad hA hGradPer hAPer
  have hLeft : torusIntegral (fun x => torusCurl (torusGrad χ) x ⬝ᵥ A x) = 0 := by
    simp [torusCurl_torusGrad hχ, torusIntegral]
  unfold torusHelicity
  rw [hCurl]
  have hSplit : (fun x => (A x + torusGrad χ x) ⬝ᵥ torusCurl A x) =
      fun x => A x ⬝ᵥ torusCurl A x + torusGrad χ x ⬝ᵥ torusCurl A x := by
    funext x; exact add_dotProduct _ _ _
  rw [hSplit]
  unfold torusIntegral
  rw [integral_add (hA.continuous.dotProduct (continuous_torusCurl hA)).integrableOn_Icc
    (hGrad.continuous.dotProduct (continuous_torusCurl hA)).integrableOn_Icc]
  unfold torusIntegral at hSym hLeft
  rw [← hSym, hLeft, add_zero]


section TimeDependent

variable {g : ℝ × (Fin 3 → ℝ) → ℝ}

/-- A spatial partial derivative is the joint derivative in a spatial direction. -/
private lemma torusPartial_slice (hg : Differentiable ℝ g) (j : Fin 3) (s : ℝ) (x : Fin 3 → ℝ) :
    torusPartial j (fun y => g (s, y)) x = fderiv ℝ g (s, x) (0, Pi.single j 1) := by
  have hIn : HasFDerivAt (fun y : Fin 3 → ℝ => (s, y))
      ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  unfold torusPartial
  have hComp : HasFDerivAt (fun y => g (s, y))
      ((fderiv ℝ g (s, x)).comp
        ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))) x :=
    (hg (s, x)).hasFDerivAt.comp x hIn
  rw [hComp.fderiv]
  rfl

/-- The time derivative of a slice is the joint derivative in the time direction. -/
private lemma torus_hasDerivAt_slice (hg : Differentiable ℝ g) (s : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t => g (t, x)) (fderiv ℝ g (s, x) (1, 0)) s := by
  have hIn : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : Fin 3 → ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact (hg (s, x)).hasFDerivAt.comp_hasDerivAt s hIn

/-- Symmetry of joint second derivatives of a `C²` function. -/
private lemma torus_fderiv_fderiv_apply_comm (hg : ContDiff ℝ 2 g) (p v w : ℝ × (Fin 3 → ℝ)) :
    fderiv ℝ (fun q => fderiv ℝ g q v) p w = fderiv ℝ (fun q => fderiv ℝ g q w) p v := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [fderiv_clm_apply (hd p) (differentiableAt_const _),
    fderiv_clm_apply (hd p) (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma torus_contDiff_fderiv_apply (hg : ContDiff ℝ 2 g) (v : ℝ × (Fin 3 → ℝ)) :
    ContDiff ℝ 1 (fun q => fderiv ℝ g q v) :=
  (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Time and space derivatives commute on a `C²` slice family. -/
private lemma hasDerivAt_torusPartial_slice (hg : ContDiff ℝ 2 g) (j : Fin 3) (s : ℝ)
    (x : Fin 3 → ℝ) :
    HasDerivAt (fun t => torusPartial j (fun y => g (t, y)) x)
      (torusPartial j (fun y => fderiv ℝ g (s, y) (1, 0)) x) s := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hEq : (fun t => torusPartial j (fun y => g (t, y)) x) =
      fun t => fderiv ℝ g (t, x) (0, Pi.single j 1) :=
    funext fun t => torusPartial_slice hg1 j t x
  rw [hEq, torusPartial_slice ((torus_contDiff_fderiv_apply hg _).differentiable one_ne_zero),
    ← torus_fderiv_fderiv_apply_comm hg]
  exact torus_hasDerivAt_slice ((torus_contDiff_fderiv_apply hg _).differentiable one_ne_zero) s x

end TimeDependent

/-- **Woltjer helicity balance.** Under the ideal induction equation in uncurled form
`∂ₜA = v × curl A − ∇φ`, the helicity of a jointly `C²`, spatially periodic potential has zero
time derivative. -/
theorem torusHelicity_hasDerivAt_zero (A v : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (hSmooth : ContDiff ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) => A p.1 p.2))
    (hAPer : ∀ t, TorusPeriodic (A t))
    (hφ : ∀ t, ContDiff ℝ 1 (φ t)) (hφPer : ∀ t, TorusPeriodic (φ t))
    (hInduction : ∀ t x, HasDerivAt (fun s => A s x)
      (v t x ⨯₃ torusCurl (A t) x - torusGrad (φ t) x) t)
    (t : ℝ) :
    HasDerivAt (fun s => torusHelicity (A s)) 0 t := by
  let Φ : Fin 3 → ℝ × (Fin 3 → ℝ) → ℝ := fun k p => A p.1 p.2 k
  have hΦ (k : Fin 3) : ContDiff ℝ 2 (Φ k) := contDiff_pi.1 hSmooth k
  have hΦ1 (k : Fin 3) : Differentiable ℝ (Φ k) := (hΦ k).differentiable (by norm_num)
  let Ad : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun s y k => fderiv ℝ (Φ k) (s, y) (1, 0)
  have hAd (s : ℝ) (y : Fin 3 → ℝ) (k : Fin 3) :
      HasDerivAt (fun s' => A s' y k) (Ad s y k) s :=
    torus_hasDerivAt_slice (hΦ1 k) s y
  have hP (j k : Fin 3) (s : ℝ) (x : Fin 3 → ℝ) :
      HasDerivAt (fun s' => torusPartial j (fun y => A s' y k) x)
        (torusPartial j (fun y => Ad s y k) x) s :=
    hasDerivAt_torusPartial_slice (hΦ k) j s x
  have hCurlD (s : ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
      HasDerivAt (fun s' => torusCurl (A s') x k) (torusCurl (Ad s) x k) s := by
    fin_cases k <;> simp only [torusCurl] <;> simp <;> exact (hP _ _ s x).sub (hP _ _ s x)
  let F : ℝ → (Fin 3 → ℝ) → ℝ := fun s x => A s x ⬝ᵥ torusCurl (A s) x
  let F' : ℝ → (Fin 3 → ℝ) → ℝ := fun s x =>
    Ad s x ⬝ᵥ torusCurl (A s) x + A s x ⬝ᵥ torusCurl (Ad s) x
  have hFd (s : ℝ) (x : Fin 3 → ℝ) : HasDerivAt (fun s' => F s' x) (F' s x) s := by
    have h0 := (hAd s x 0).mul (hCurlD s x 0)
    have h1 := (hAd s x 1).mul (hCurlD s x 1)
    have h2 := (hAd s x 2).mul (hCurlD s x 2)
    convert (h0.add h1).add h2 using 1
    · funext s'
      simp [F, dotProduct, Fin.sum_univ_three]
    · simp only [F', dotProduct, Fin.sum_univ_three]
      ring
  -- joint continuity
  have hcA : Continuous (fun p : ℝ × (Fin 3 → ℝ) => A p.1 p.2) := hSmooth.continuous
  have hcAd : Continuous (fun p : ℝ × (Fin 3 → ℝ) => Ad p.1 p.2) :=
    continuous_pi fun k => (torus_contDiff_fderiv_apply (hΦ k) (1, 0)).continuous
  have hcPA (j k : Fin 3) :
      Continuous (fun p : ℝ × (Fin 3 → ℝ) => torusPartial j (fun y => A p.1 y k) p.2) := by
    have hEq : (fun p : ℝ × (Fin 3 → ℝ) => torusPartial j (fun y => A p.1 y k) p.2) =
        fun p => fderiv ℝ (Φ k) p (0, Pi.single j 1) :=
      funext fun p => torusPartial_slice (hΦ1 k) j p.1 p.2
    rw [hEq]
    exact (torus_contDiff_fderiv_apply (hΦ k) _).continuous
  have hcPAd (j k : Fin 3) :
      Continuous (fun p : ℝ × (Fin 3 → ℝ) => torusPartial j (fun y => Ad p.1 y k) p.2) := by
    have hG := torus_contDiff_fderiv_apply (hΦ k) (1, 0)
    have hEq : (fun p : ℝ × (Fin 3 → ℝ) => torusPartial j (fun y => Ad p.1 y k) p.2) =
        fun p => fderiv ℝ (fun q => fderiv ℝ (Φ k) q (1, 0)) p (0, Pi.single j 1) :=
      funext fun p => torusPartial_slice (hG.differentiable one_ne_zero) j p.1 p.2
    rw [hEq]
    exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcCurlA : Continuous (fun p : ℝ × (Fin 3 → ℝ) => torusCurl (A p.1) p.2) :=
    continuous_pi fun k => by
      fin_cases k <;> simp only [torusCurl] <;> simp <;> exact (hcPA _ _).sub (hcPA _ _)
  have hcCurlAd : Continuous (fun p : ℝ × (Fin 3 → ℝ) => torusCurl (Ad p.1) p.2) :=
    continuous_pi fun k => by
      fin_cases k <;> simp only [torusCurl] <;> simp <;> exact (hcPAd _ _).sub (hcPAd _ _)
  have hcF : Continuous (fun p : ℝ × (Fin 3 → ℝ) => F p.1 p.2) := hcA.dotProduct hcCurlA
  have hcF' : Continuous (fun p : ℝ × (Fin 3 → ℝ) => F' p.1 p.2) :=
    (hcAd.dotProduct hcCurlA).add (hcA.dotProduct hcCurlAd)
  have hSlice {G : ℝ → (Fin 3 → ℝ) → ℝ}
      (hG : Continuous (fun p : ℝ × (Fin 3 → ℝ) => G p.1 p.2)) (s : ℝ) :
      Continuous (G s) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have hSliceV {G : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
      (hG : Continuous (fun p : ℝ × (Fin 3 → ℝ) => G p.1 p.2)) (s : ℝ) :
      Continuous (G s) :=
    hG.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun p : ℝ × (Fin 3 → ℝ) => F' p.1 p.2) (s := Metric.closedBall t 1 ×ˢ Icc 0 1)
    hcF'.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (0 : Fin 3 → ℝ) 1)) (F := F) (F' := F') (x₀ := t)
    (bound := fun _ => C) (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hSlice hcF s).aestronglyMeasurable)
    ((hSlice hcF t).integrableOn_Icc) ((hSlice hcF' t).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx s hs =>
      hC (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩)
    continuous_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun x s _ => hFd s x)
  -- the derivative vanishes
  have hAt : ContDiff ℝ 2 (A t) :=
    hSmooth.comp (contDiff_const.prodMk contDiff_id)
  have hAdC : ContDiff ℝ 1 (Ad t) :=
    contDiff_pi.2 fun k => (torus_contDiff_fderiv_apply (hΦ k) (1, 0)).comp
      (contDiff_const.prodMk contDiff_id)
  have hAdPer : TorusPeriodic (Ad t) := by
    intro i y
    funext k
    have hfun : (fun s' => A s' (y + Pi.single i 1) k) = fun s' => A s' y k :=
      funext fun s' => by rw [hAPer s' i y]
    have h := hAd t (y + Pi.single i 1) k
    rw [hfun] at h
    exact h.unique (hAd t y k)
  have hAdEq : Ad t = fun x => v t x ⨯₃ torusCurl (A t) x - torusGrad (φ t) x := by
    funext x k
    exact (hAd t x k).unique (hasDerivAt_pi.1 (hInduction t x) k)
  have hSym := torusIntegral_curl_dot_eq (A t) (Ad t) (hAt.of_le (by norm_num)) hAdC
    (hAPer t) hAdPer
  have hGradZero := torusIntegral_grad_dot_curl_eq_zero (φ t) (A t) (hφ t) hAt (hφPer t) (hAPer t)
  have hFirst : torusIntegral (fun x => Ad t x ⬝ᵥ torusCurl (A t) x) = 0 := by
    have hPt : (fun x => Ad t x ⬝ᵥ torusCurl (A t) x) =
        fun x => -(torusGrad (φ t) x ⬝ᵥ torusCurl (A t) x) := by
      funext x
      rw [hAdEq, sub_dotProduct, dotProduct_comm (v t x ⨯₃ _), dot_cross_self]
      ring
    rw [hPt]
    unfold torusIntegral at hGradZero ⊢
    rw [integral_neg, hGradZero, neg_zero]
  have hZero : ∫ x in Icc (0 : Fin 3 → ℝ) 1, F' t x = 0 := by
    simp only [F']
    have hc1 : Continuous (fun x => Ad t x ⬝ᵥ torusCurl (A t) x) :=
      (hSliceV (G := Ad) hcAd t).dotProduct
        (hSliceV (G := fun s x => torusCurl (A s) x) hcCurlA t)
    have hc2 : Continuous (fun x => A t x ⬝ᵥ torusCurl (Ad t) x) :=
      (hSliceV (G := A) hcA t).dotProduct
        (hSliceV (G := fun s x => torusCurl (Ad s) x) hcCurlAd t)
    rw [integral_add hc1.integrableOn_Icc hc2.integrableOn_Icc]
    have hSecond : ∫ x in Icc (0 : Fin 3 → ℝ) 1, A t x ⬝ᵥ torusCurl (Ad t) x =
        ∫ x in Icc (0 : Fin 3 → ℝ) 1, Ad t x ⬝ᵥ torusCurl (A t) x := by
      unfold torusIntegral at hSym
      rw [← hSym]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => dotProduct_comm _ _)
    unfold torusIntegral at hFirst
    rw [hSecond, hFirst, add_zero]
  have hD := key.2
  rw [hZero] at hD
  exact hD

/-- **Woltjer's theorem (helicity invariance), periodic-cube version.** -/
theorem torusHelicity_conserved (A v : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (hSmooth : ContDiff ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) => A p.1 p.2))
    (hAPer : ∀ t, TorusPeriodic (A t))
    (hφ : ∀ t, ContDiff ℝ 1 (φ t)) (hφPer : ∀ t, TorusPeriodic (φ t))
    (hInduction : ∀ t x, HasDerivAt (fun s => A s x)
      (v t x ⨯₃ torusCurl (A t) x - torusGrad (φ t) x) t)
    (t : ℝ) :
    torusHelicity (A t) = torusHelicity (A 0) := by
  have hD := torusHelicity_hasDerivAt_zero A v φ hSmooth hAPer hφ hφPer hInduction
  exact is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0

end Coelestis.Plasma
