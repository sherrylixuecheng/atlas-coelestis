import Coelestis.SoftMatter.FrankEnergyAssembly

/-!
# PS-15 · Frank energy for a signed-periodic director on a rectangular cell

A periodic nonpolar line field may be represented on Cartesian space by a unit director
whose sign reverses under one or more cell translations. This version takes a vector
representative with a fixed sign on each axis translation. Its derivative transforms with
that sign. The saddle-splay current is bilinear in the director and its gradient, so the
sign cancels in the current and opposite cell faces have equal unoriented fluxes. In any
pointwise aligned orthogonal frame, the integrated invariant quadratic energy therefore
contains only the three bulk Frank terms.

The vector representative and its Cartesian jets are supplied, with differentiability,
commutation of mixed partials and integrability as in the box energy theorem. The result
does not construct lifts of line fields or treat defects.
Catalogue id PS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- If a translation multiplies a director by a constant, it multiplies its gradient by that constant. -/
theorem frank_gradient_signed_periodic
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (shift : Fin 3 → ℝ) (s : ℝ) (hSigned : ∀ x i, n (x + shift) i = s * n x i)
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    A (x + shift) i j = s * A x i j := by
  have hTranslate : HasFDerivAt (fun y => y + shift) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const shift
  have hShift : HasFDerivAt (fun y => n (y + shift) i) (Dn (x + shift) i) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hn (x + shift) i).comp x hTranslate
  have hSame : (fun y => n (y + shift) i) = (fun y => s * n y i) :=
    funext fun y => hSigned y i
  rw [hSame] at hShift
  have hDerivative : Dn (x + shift) i = s • Dn x i :=
    hShift.unique ((hn x i).const_mul s)
  rw [← hgrad (x + shift) i j, hDerivative, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hgrad x i j]

private theorem frank_signed_periodic_face_current
    (a b : Fin 3 → ℝ)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (σ : Fin 3 → ℝ) (hSign : ∀ j, σ j * σ j = 1)
    (hSigned : ∀ (j : Fin 3) x i,
      n (x + (b j - a j) • Pi.single j 1) i = σ j * n x i)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (j : Fin 3) (x : Fin 2 → ℝ) :
    frankSaddleSplayCurrent (n (j.insertNth (b j) x)) (A (j.insertNth (b j) x)) j =
      frankSaddleSplayCurrent (n (j.insertNth (a j) x)) (A (j.insertNth (a j) x)) j := by
  have hTranslate : j.insertNth (b j) x =
      j.insertNth (a j) x + (b j - a j) • Pi.single j (1 : ℝ) := by
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · simp
    · simp [j.succAbove_ne k]
  have hGradient := frank_gradient_signed_periodic n A Dn hn hgrad _ (σ j) (hSigned j)
  have hProduct (u v : ℝ) : (σ j * u) * (σ j * v) = u * v := by
    calc
      _ = (σ j * σ j) * (u * v) := by ring
      _ = _ := by rw [hSign j, one_mul]
  rw [hTranslate]
  simp only [frankSaddleSplayCurrent, hSigned j, hGradient, ← Finset.mul_sum, hProduct]

/-- Saddle-splay integrates to zero when a vector lift is periodic up to fixed axis signs. -/
theorem frank_saddleSplay_signed_periodic_box
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (σ : Fin 3 → ℝ) (hSign : ∀ j, σ j * σ j = 1)
    (hSigned : ∀ (j : Fin 3) x i,
      n (x + (b j - a j) • Pi.single j 1) i = σ j * n x i)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (hSaddleInt : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b)) :
    (∫ x in Icc a b, frankSaddleDensity (A x)) = 0 := by
  rw [frank_saddleSplay_box_flux a b hab n A Dn DA hn hA hgrad hmixed hSaddleInt]
  simp [frank_signed_periodic_face_current a b n A Dn σ hSign hSigned hn hgrad]

/-- The invariant aligned quadratic energy on a signed-periodic cell has three bulk terms. -/
theorem frank_energy_signed_periodic_box
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q)
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (σ : Fin 3 → ℝ) (hSign : ∀ j, σ j * σ j = 1)
    (hSigned : ∀ (j : Fin 3) x i,
      n (x + (b j - a j) • Pi.single j 1) i = σ j * n x i)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (hSaddleInt : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b))
    (hBulkInt : IntegrableOn (fun x => (q.ss + q.xx) * (A x).trace ^ 2 +
      (q.tt + q.xx) * frankTwistSq (n x) (A x) + q.ee * frankBendSq (n x) (A x)) (Icc a b))
    (R : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hFrame : ∀ x ∈ Icc a b, R x * (R x)ᵀ = 1 ∧ R x *ᵥ Pi.single 2 1 = n x) :
    (∫ x in Icc a b, frankAlignedDensity q ((R x)ᵀ * A x * R x)) =
      ∫ x in Icc a b, (q.ss + q.xx) * (A x).trace ^ 2 +
        (q.tt + q.xx) * frankTwistSq (n x) (A x) + q.ee * frankBendSq (n x) (A x) := by
  calc
    (∫ x in Icc a b, frankAlignedDensity q ((R x)ᵀ * A x * R x)) =
        ∫ x in Icc a b, frankEnergyDensity q (n x) (A x) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      obtain ⟨hOrthogonal, hDirector⟩ := hFrame x hx
      have hTangent := frank_unit_director_tangent n A Dn hn hgrad hUnit x
      have hClass := frank_orthogonal_classification q hInvariant (n x) (A x) (hUnit x) hTangent
      exact (hClass.2.1 (R x) hOrthogonal hDirector).trans hClass.2.2.symm
    _ = _ := by
      rw [frank_energy_box q hInvariant a b hab n A Dn DA hUnit hn hA hgrad hmixed
        hSaddleInt hBulkInt]
      simp [frank_signed_periodic_face_current a b n A Dn σ hSign hSigned hn hgrad]

end Coelestis.SoftMatter
