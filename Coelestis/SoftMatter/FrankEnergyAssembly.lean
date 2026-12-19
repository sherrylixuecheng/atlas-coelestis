import Coelestis.SoftMatter.FrankOrthogonalClassification
import Coelestis.SoftMatter.FrankFrameBoundary

/-!
# PS-15 · Frank elastic free energy: frame-free classification and the box energy

Setting: a nematic director field n : ℝ³ → ℝ³ with |n| ≡ 1, differentiable
with Cartesian gradient A(x) (A i j = ∂ⱼ nᵢ), and a homogeneous quadratic density
`frankAlignedDensity q` in the tangent-gradient coordinates of a director-aligned
frame, invariant under the transverse orthogonal group
(`FrankAlignedOrthogonalInvariant q`). This is the invariant-theory version of
PS-15 used by the drafts (finite-dimensional space of gradients, n and −n
equivalent through the transverse reflections).

What this module proves:
* `frank_director_frame_exists`: for a unit vector n there is an orthogonal R
  (R Rᵀ = 1) with R e₃ = n. The frame is obtained by extending {n} to an
  orthonormal basis of `EuclideanSpace ℝ (Fin 3)`.
* `frank_unit_director_tangent`: if |n(x)|² = 1 for every x and n is
  differentiable with gradient A, then nᵀ∇n = 0, i.e. `n x ᵥ* A x = 0`.
* `frankEnergyDensity`: the aligned density evaluated in a director frame
  chosen by `frank_director_frame_exists`; `frank_orthogonal_classification`
  shows that for a unit n and a tangent gradient A every such frame gives the
  same value, namely the Frank form
  K₁ (tr A)² + K₂ (twist)² + K₃ (bend)² − 2 K₂₄ (saddle-splay density)
  with K₁ = q.ss + q.xx, K₂ = q.tt + q.xx, K₃ = q.ee and K₂₄ = q.xx. This removes
  the "in frame" hypotheses of `frank_orthogonal_classification_in_frame`.
* `frank_energy_box` (headline): for a unit director field on a closed
  rectangular box [a, b] ⊂ ℝ³, with the differentiability, commuting mixed
  partials and integrability hypotheses of `frank_saddleSplay_box_flux` plus
  integrability of the bulk density, the integrated Frank energy equals the
  integral of the K₁/K₂/K₃ bulk terms minus 2K₂₄ times the oriented face flux
  of the saddle-splay current nⱼ tr A − (A n)ⱼ through the six box faces.

Assumptions: |n| ≡ 1 everywhere; n differentiable everywhere with derivative
`Dn` whose coordinate values are A; A differentiable with symmetric second
partials; the saddle-splay density and the bulk density integrable on the box;
transverse orthogonal invariance of the quadratic density.

Proof sketch: (i) Gram–Schmidt extension in Mathlib and R Rᵀ = 1 from Rᵀ R = 1.
(ii) Differentiate y ↦ n(y) ⬝ n(y) = 1; uniqueness of the Fréchet derivative
gives 2 Σᵢ nᵢ ∂ⱼ nᵢ = 0. Then the draft classification applies pointwise in any
frame, and integrating the pointwise identity with the draft divergence-theorem
flux formula for the saddle-splay density gives the box energy.

Not covered: general domains / general surface integral (the surface term is
box-only); the saddle-splay as a bulk term; chiral nematics (q₀ term); defects.
Catalogue id: PS-15.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Matrix MeasureTheory Set

/-- Every unit vector of ℝ³ is the image of the third axis under an orthogonal matrix. -/
theorem frank_director_frame_exists (n : Fin 3 → ℝ) (hUnit : n ⬝ᵥ n = 1) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R *ᵥ Pi.single 2 1 = n := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 n
  have hnorm : ‖WithLp.toLp 2 n‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [dotProduct, sq] using hUnit
  have hv : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict v) :=
    ⟨fun _ => hnorm, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => b j i
  have hRR : Rᵀ * R = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, R, Matrix.of_apply]
    rw [← h]
    simp [dotProduct, mul_comm]
  refine ⟨R, mul_eq_one_comm.mp hRR, ?_⟩
  funext i
  have h2 := hb 2 rfl
  simp [R, Matrix.mulVec, dotProduct, Pi.single_apply, h2, v]

/-- A differentiable unit director field has a tangent gradient: nᵀ∇n = 0. -/
theorem frank_unit_director_tangent
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1) (x : Fin 3 → ℝ) :
    n x ᵥ* A x = 0 := by
  have hSum : HasFDerivAt (fun y => ∑ i, n y i * n y i)
      (∑ i, (n x i • Dn x i + n x i • Dn x i)) x :=
    HasFDerivAt.fun_sum fun i _ => (hn x i).mul (hn x i)
  have hConst : (fun y => ∑ i, n y i * n y i) = fun _ => (1 : ℝ) := by
    funext y
    simpa [dotProduct] using hUnit y
  rw [hConst] at hSum
  have hZero := (hasFDerivAt_const (1 : ℝ) x).unique hSum
  funext j
  have hj := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hZero
  simp only [zero_apply, sum_apply, add_apply, smul_apply, hgrad, smul_eq_mul] at hj
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have h2 : (2 : ℝ) * ∑ i, n x i * A x i j = 0 := by
    rw [Finset.mul_sum]
    rw [hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simpa using h2

/-- A director frame: an orthogonal matrix sending the third axis to `n` when `n` is a
unit vector (the identity otherwise). -/
noncomputable def frankDirectorFrame (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := by
  classical
  exact if hUnit : n ⬝ᵥ n = 1 then Classical.choose (frank_director_frame_exists n hUnit)
    else 1

/-- The Frank density of a director and its gradient, evaluated in the chosen director frame. -/
noncomputable def frankEnergyDensity (q : FrankQuadraticCoefficients) (n : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frankAlignedDensity q ((frankDirectorFrame n)ᵀ * A * frankDirectorFrame n)

/-- For a unit vector the chosen director frame is orthogonal and sends the third axis to it. -/
theorem frankDirectorFrame_spec (n : Fin 3 → ℝ) (hUnit : n ⬝ᵥ n = 1) :
    frankDirectorFrame n * (frankDirectorFrame n)ᵀ = 1 ∧
      frankDirectorFrame n *ᵥ Pi.single 2 1 = n := by
  unfold frankDirectorFrame
  rw [dite_eq_left_of_eq_true (eq_true hUnit)]
  exact Classical.choose_spec (frank_director_frame_exists n hUnit)

/-- Frame-free classification: for a unit director and a tangent gradient, every
director frame gives the Frank form, and so does the chosen frame. -/
theorem frank_orthogonal_classification (q : FrankQuadraticCoefficients)
    (hInvariant : FrankAlignedOrthogonalInvariant q)
    (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hUnit : n ⬝ᵥ n = 1) (hTangent : n ᵥ* A = 0) :
    (∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R *ᵥ Pi.single 2 1 = n) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R *ᵥ Pi.single 2 1 = n →
      frankAlignedDensity q (Rᵀ * A * R) =
        (q.ss + q.xx) * A.trace ^ 2 + (q.tt + q.xx) * frankTwistSq n A +
          q.ee * frankBendSq n A - 2 * q.xx * frankSaddleDensity A) ∧
    frankEnergyDensity q n A =
      (q.ss + q.xx) * A.trace ^ 2 + (q.tt + q.xx) * frankTwistSq n A +
        q.ee * frankBendSq n A - 2 * q.xx * frankSaddleDensity A := by
  have hAll (R : Matrix (Fin 3) (Fin 3) ℝ) (hOrthogonal : R * Rᵀ = 1)
      (hDirector : R *ᵥ Pi.single 2 1 = n) :=
    frank_orthogonal_classification_in_frame R A n hOrthogonal hDirector hTangent q hInvariant
  obtain ⟨hFrameOrth, hFrameDir⟩ := frankDirectorFrame_spec n hUnit
  exact ⟨frank_director_frame_exists n hUnit, hAll,
    hAll (frankDirectorFrame n) hFrameOrth hFrameDir⟩

/-- PS-15 headline. On a closed box, the integrated Frank energy of a differentiable unit
director field equals the K₁/K₂/K₃ bulk energy minus 2K₂₄ times the oriented saddle-splay
flux through the six faces (K₁ = q.ss + q.xx, K₂ = q.tt + q.xx, K₃ = q.ee, K₂₄ = q.xx). -/
theorem frank_energy_box
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q)
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (hSaddleInt : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b))
    (hBulkInt : IntegrableOn (fun x => (q.ss + q.xx) * (A x).trace ^ 2 +
      (q.tt + q.xx) * frankTwistSq (n x) (A x) + q.ee * frankBendSq (n x) (A x)) (Icc a b)) :
    (∫ x in Icc a b, frankEnergyDensity q (n x) (A x)) =
      (∫ x in Icc a b, (q.ss + q.xx) * (A x).trace ^ 2 +
        (q.tt + q.xx) * frankTwistSq (n x) (A x) + q.ee * frankBendSq (n x) (A x)) -
      2 * q.xx * ∑ j : Fin 3,
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (b j) x)) (A (j.insertNth (b j) x)) j) -
        (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (a j) x)) (A (j.insertNth (a j) x)) j)) := by
  have hPoint (x : Fin 3 → ℝ) : frankEnergyDensity q (n x) (A x) =
      ((q.ss + q.xx) * (A x).trace ^ 2 + (q.tt + q.xx) * frankTwistSq (n x) (A x) +
        q.ee * frankBendSq (n x) (A x)) - 2 * q.xx * frankSaddleDensity (A x) :=
    (frank_orthogonal_classification q hInvariant (n x) (A x) (hUnit x)
      (frank_unit_director_tangent n A Dn hn hgrad hUnit x)).2.2
  simp_rw [hPoint]
  rw [integral_sub hBulkInt (hSaddleInt.const_mul (2 * q.xx)), integral_const_mul,
    frank_saddleSplay_box_flux a b hab n A Dn DA hn hA hgrad hmixed hSaddleInt]

end Coelestis.SoftMatter
