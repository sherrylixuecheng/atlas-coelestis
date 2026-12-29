import Coelestis.SoftMatter.FrankSignedPeriodicBox
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# PS-15 · Frank energy of a periodic line field with a differentiable lift

On a preconnected domain, two continuous representatives of the same director line
have one common relative sign: their scalar product is continuous and takes only the
values ±1. Apply this to a unit lift and each of its cell translates to obtain the fixed
axis signs from pointwise line periodicity. The signed-periodic box theorem then
reduces the energy in any aligned orthogonal frame to the three bulk terms.

For two differentiable lifts of the same line, their gradients inherit their common
sign. The local classification makes the energy density invariant under simultaneous
sign reversal of the director and gradient, giving equal energies on any region.
These results take the lifts as given and do not address their existence or defects.
Catalogue id PS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- A continuous line representative on a preconnected space differs from a unit
representative of the same line by one global sign. -/
theorem frank_same_line_global_sign {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (n m : X → Fin 3 → ℝ) (hn : Continuous n) (hm : Continuous m)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1) (hLine : ∀ x, m x = n x ∨ m x = -n x) :
    m = n ∨ m = -n := by
  let d := fun x => m x ⬝ᵥ n x
  have hd : Continuous d := hm.dotProduct hn
  by_cases hPlus : ∃ x, m x = n x
  · obtain ⟨y, hy⟩ := hPlus
    left
    funext x
    rcases hLine x with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) hd
        ⟨x, by simp [d, h, hUnit x]⟩ ⟨y, by simp [d, hy, hUnit y]⟩
      rcases hLine z with hPos | hNeg
      · simp [d, hPos, hUnit z] at hz
      · simp [d, hNeg, hUnit z] at hz
  · right
    funext x
    rcases hLine x with h | h
    · exact (hPlus ⟨x, h⟩).elim
    · exact h

/-- Pointwise line periodicity suffices for the three-term Frank energy on a rectangular cell. -/
theorem frank_energy_line_periodic_box
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q)
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hLine : ∀ (j : Fin 3) x,
      n (x + (b j - a j) • Pi.single j 1) = n x ∨
        n (x + (b j - a j) • Pi.single j 1) = -n x)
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
  have hc : Continuous n := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun x => (hn x i).continuousAt
  have hAxis (j : Fin 3) : ∃ s : ℝ, s * s = 1 ∧ ∀ x i,
      n (x + (b j - a j) • Pi.single j 1) i = s * n x i := by
    let shift : Fin 3 → ℝ := (b j - a j) • Pi.single j 1
    have hTranslate : Continuous (fun x => n (x + shift)) :=
      hc.comp (continuous_id.add continuous_const)
    rcases frank_same_line_global_sign n (fun x => n (x + shift)) hc hTranslate hUnit
      (hLine j) with h | h
    · refine ⟨1, by norm_num, ?_⟩
      intro x i
      simpa [shift] using congrFun (congrFun h x) i
    · refine ⟨-1, by norm_num, ?_⟩
      intro x i
      simpa [shift] using congrFun (congrFun h x) i
  choose σ hSign hSigned using hAxis
  exact frank_energy_signed_periodic_box q hInvariant a b hab n A Dn DA σ hSign hSigned
    hUnit hn hA hgrad hmixed hSaddleInt hBulkInt R hFrame

/-- Two global differentiable representatives of one unit director line have equal
Frank energies on every integration region. -/
theorem frank_energy_same_line
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q)
    (n m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn Dm : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1) (hLine : ∀ x, m x = n x ∨ m x = -n x)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hm : ∀ x i, HasFDerivAt (fun y => m y i) (Dm x i) x)
    (hgradN : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hgradM : ∀ x i j, Dm x i (Pi.single j 1) = B x i j)
    (Ω : Set (Fin 3 → ℝ)) :
    (∫ x in Ω, frankEnergyDensity q (m x) (B x)) =
      ∫ x in Ω, frankEnergyDensity q (n x) (A x) := by
  have hcn : Continuous n := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun x => (hn x i).continuousAt
  have hcm : Continuous m := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun x => (hm x i).continuousAt
  have hUnitM (x : Fin 3 → ℝ) : m x ⬝ᵥ m x = 1 := by
    rcases hLine x with h | h <;> simp [h, hUnit x]
  rcases frank_same_line_global_sign n m hcn hcm hUnit hLine with hSame | hOpp
  · subst m
    have hBA : B = A := by
      funext x
      ext i j
      rw [← hgradM, ← hgradN, (hm x i).unique (hn x i)]
    rw [hBA]
  · have hBA (x : Fin 3 → ℝ) : B x = -A x := by
      ext i j
      have hDeriv : HasFDerivAt (fun y => m y i) (-Dn x i) x := by
        simpa [hOpp] using (hn x i).fun_neg
      have hEq := (hm x i).unique hDeriv
      rw [← hgradM, hEq]
      change -(Dn x i (Pi.single j 1)) = -(A x i j)
      rw [hgradN]
    have hDensity (x : Fin 3 → ℝ) :
        frankEnergyDensity q (m x) (B x) = frankEnergyDensity q (n x) (A x) := by
      have hN := (frank_orthogonal_classification q hInvariant (n x) (A x) (hUnit x)
        (frank_unit_director_tangent n A Dn hn hgradN hUnit x)).2.2
      have hM := (frank_orthogonal_classification q hInvariant (m x) (B x) (hUnitM x)
        (frank_unit_director_tangent m B Dm hm hgradM hUnitM x)).2.2
      rw [hM, hN, hOpp, hBA x]
      simp [frankTwistSq, frankBendSq, frankSaddleDensity, Matrix.neg_mulVec_neg]
    simp_rw [hDensity]

end Coelestis.SoftMatter
