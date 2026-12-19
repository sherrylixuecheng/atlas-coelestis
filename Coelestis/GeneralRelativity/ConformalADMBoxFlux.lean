import Mathlib

/-!
# GR-16 · Conformally Euclidean ADM integrand and superharmonic box flux

For a general Cartesian conformal factor u(x), with no radial restriction,
the metric u⁴δ has exact ADM boundary integrand −8u³∂ᵢu. Applying the
Cartesian divergence theorem to −∇u gives a nonnegative linearized mass flux
on every box for a superharmonic conformal factor. Along expanding cubes
this flux converges to the normalized integral of −Δu. Control of the
u³ factor at infinity, the scalar curvature formula in geometric
definitions, and general asymptotically flat metrics remain separate.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.GeneralRelativity

/-- Cartesian derivatives in coordinate directions. -/
noncomputable def conformalPartial (u : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- Ordinary Euclidean Laplacian of the conformal factor. -/
noncomputable def conformalLaplacian (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, conformalPartial (conformalPartial u i) i x

/-- Coordinate component of the conformally Euclidean metric in dimension three. -/
def conformalMetricComponent (u : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = j then (u x)^4 else 0

/-- The actual first-order ADM flux vector for the nonspherical conformal metric. -/
theorem conformal_adm_integrand (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    (∑ j, conformalPartial (conformalMetricComponent u i j) j x) -
      ∑ j, conformalPartial (conformalMetricComponent u j j) i x =
        -8 * (u x)^3 * conformalPartial u i x := by
  have hPow (j : Fin 3) : conformalPartial (fun y => (u y)^4) j x =
      4 * (u x)^3 * conformalPartial u j x := by
    simp [conformalPartial, fderiv_fun_pow, hu, smul_eq_mul, nsmul_eq_mul, mul_assoc]
  have hTerm (j : Fin 3) : conformalPartial (conformalMetricComponent u i j) j x =
      if i = j then 4 * (u x)^3 * conformalPartial u j x else 0 := by
    by_cases hij : i = j
    · subst j
      simpa only [if_true] using (show conformalPartial (conformalMetricComponent u i i) i x =
        4 * (u x)^3 * conformalPartial u i x by
        rw [show conformalMetricComponent u i i = (fun y => (u y)^4) from
          funext fun y => if_pos rfl]
        exact hPow i)
    · rw [if_neg hij, show conformalMetricComponent u i j = (fun _ => 0) from
        funext fun y => if_neg hij]
      simp [conformalPartial]
  have hDiag (j : Fin 3) : conformalPartial (conformalMetricComponent u j j) i x =
      4 * (u x)^3 * conformalPartial u i x := by
    rw [show conformalMetricComponent u j j = (fun y => (u y)^4) from
      funext fun y => if_pos rfl]
    exact hPow i
  simp only [hTerm, hDiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [Finset.sum_ite_eq, nsmul_eq_mul] <;> ring

/-- Signed flux of coordinate components through the faces of a Cartesian box. -/
noncomputable def conformalBoxFlux (F : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) y)) -
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) y)))

/-- The flux of the gradient equals the Laplacian integral without any radial assumption. -/
theorem conformal_box_gradient_flux (u : (Fin 3 → ℝ) → ℝ) (a b : Fin 3 → ℝ)
    (hab : a ≤ b) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : IntegrableOn (conformalLaplacian u) (Icc a b)) :
    conformalBoxFlux (conformalPartial u) a b = ∫ x in Icc a b, conformalLaplacian u x := by
  symm
  exact integral_divergence_of_hasFDerivAt_off_countable' (n := 2) a b hab
    (conformalPartial u) (fun i x => fderiv ℝ (conformalPartial u i) x) ∅ countable_empty
    (fun i => (hDiff i).continuous.continuousOn)
    (fun x _ i => (hDiff i x).hasFDerivAt) hInt

/-- The linearized ADM flux on expanding Cartesian cubes tends to the total
superharmonic source mass, and this mass is nonnegative. -/
theorem conformal_linearized_mass_limit (u : (Fin 3 → ℝ) → ℝ)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) ∧
    Tendsto (fun n : ℕ =>
      -conformalBoxFlux (conformalPartial u) (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) /
        (2 * Real.pi)) atTop (𝓝 (-(∫ x, conformalLaplacian u x) / (2 * Real.pi))) := by
  refine ⟨div_nonneg (neg_nonneg.mpr (integral_nonpos hSuperharmonic)) (by positivity), ?_⟩
  let cube (n : ℕ) : Set (Fin 3 → ℝ) :=
    Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ))
  have hCover : (⋃ n, cube n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ j : Fin 3, |x j|)
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change (fun _ => -(n : ℝ)) ≤ x ∧ x ≤ fun _ => (n : ℝ)
    constructor <;> intro i
    · have h := (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
        (Finset.mem_univ i)).trans hn
      exact (abs_le.mp h).1
    · have h := (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
        (Finset.mem_univ i)).trans hn
      exact (abs_le.mp h).2
  have hMono : Monotone cube := by
    intro n m hnm
    have hn : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact Icc_subset_Icc (fun _ => neg_le_neg hn) (fun _ => hn)
  have hLim := tendsto_setIntegral_of_monotone (s := cube) (fun _ => measurableSet_Icc) hMono
    (show IntegrableOn (conformalLaplacian u) (⋃ n, cube n) from hInt.integrableOn)
  rw [hCover, Measure.restrict_univ] at hLim
  refine (hLim.neg.div_const (2 * Real.pi)).congr fun n => ?_
  have hOrder : (fun _ : Fin 3 => -(n : ℝ)) ≤ (fun _ => (n : ℝ)) :=
    fun _ => (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
  rw [conformal_box_gradient_flux u _ _ hOrder hDiff hInt.integrableOn]

end Coelestis.GeneralRelativity
