import Coelestis.SoftMatter.FrankInvariantReduction
import Coelestis.SoftMatter.FrankSaddleSplayDivergence
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# PS-54 · Arbitrary director frames and the saddle-splay face flux (part of PS-15)

Conjugate the director gradient by an orthogonal frame sending the third
axis to the director. The intrinsic squared distortions are unchanged:
the trace is splay, the image of the director gives bend, and the
remaining part of the squared antisymmetric gradient gives twist.
The aligned classification then holds in Cartesian coordinates.
For differentiable Cartesian jets with commuting mixed partials, the
saddle-splay term integrates to the current flux over a rectangular box.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- Squared bend for a unit director and its tangent gradient. -/
def frankBendSq (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A *ᵥ n) ⬝ᵥ (A *ᵥ n)

/-- Squared twist, using the squared curl minus squared bend. -/
def frankTwistSq (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (Aᵀ * A).trace - (A * A).trace - frankBendSq n A

/-- The saddle-splay density in Cartesian components. -/
def frankSaddleDensity (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A.trace ^ 2 - (A * A).trace

private theorem frank_trace_conjugation (R A : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) :
    (Rᵀ * A * R).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hR, one_mul]

/-- Express the aligned quadratic density in frame-independent distortions. -/
theorem frank_director_frame_reduction
    (R A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hR : R * Rᵀ = 1)
    (hn : R *ᵥ Pi.single 2 1 = n) (htan : n ᵥ* A = 0)
    (q : FrankQuadraticCoefficients)
    (quarter : ∀ s t x y e f, frankQuadratic q s t (-x) (-y) (-f) e =
      frankQuadratic q s t x y e f)
    (mirror : ∀ s t x y e f, frankQuadratic q s (-t) x (-y) e (-f) =
      frankQuadratic q s t x y e f)
    (eighth : ∀ s t x y, frankQuadratic q s t (-y) x 0 0 =
      frankQuadratic q s t x y 0 0) :
    let B := Rᵀ * A * R
    frankQuadratic q (B 0 0 + B 1 1) (B 1 0 - B 0 1) (B 0 0 - B 1 1)
        (B 0 1 + B 1 0) (B 0 2) (B 1 2) =
      (q.ss + q.xx) * A.trace ^ 2 + (q.tt + q.xx) * frankTwistSq n A +
        q.ee * frankBendSq n A - 2 * q.xx * frankSaddleDensity A := by
  let B := Rᵀ * A * R
  let e : Fin 3 → ℝ := Pi.single 2 1
  have hz (j : Fin 3) : B 2 j = 0 := by
    have h : e ᵥ* B = 0 := by
      change e ᵥ* ((Rᵀ * A) * R) = 0
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, hn,
        htan, Matrix.zero_vecMul]
    have hj := congrFun h j
    simpa [e, Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using hj
  have hs : B.trace = A.trace := frank_trace_conjugation R A hR
  have hsq : (B * B).trace = (A * A).trace := by
    have hh : B * B = Rᵀ * (A * A) * R := by
      dsimp only [B]
      calc
        _ = Rᵀ * (A * ((R * Rᵀ) * (A * R))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hR, one_mul]; simp only [Matrix.mul_assoc]
    rw [hh, frank_trace_conjugation R _ hR]
  have hfrob : (Bᵀ * B).trace = (Aᵀ * A).trace := by
    have hh : Bᵀ * B = Rᵀ * (Aᵀ * A) * R := by
      dsimp only [B]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        _ = Rᵀ * (Aᵀ * ((R * Rᵀ) * (A * R))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hR, one_mul]; simp only [Matrix.mul_assoc]
    rw [hh, frank_trace_conjugation R _ hR]
  have hb : frankBendSq e B = frankBendSq n A := by
    have hBn : B *ᵥ e = Rᵀ *ᵥ (A *ᵥ n) := by
      dsimp only [B]
      simp only [← Matrix.mulVec_mulVec, e, hn]
    unfold frankBendSq
    rw [hBn, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hR,
      Matrix.one_mulVec]
  have hb' : frankBendSq e B = B 0 2 ^ 2 + B 1 2 ^ 2 := by
    simp [frankBendSq, e, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_three, hz]
    <;> ring
  have ht' : frankTwistSq e B = (B 1 0 - B 0 1) ^ 2 := by
    rw [frankTwistSq, hb']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, hz, zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hs' : B.trace = B 0 0 + B 1 1 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hz]
  have hsd : frankSaddleDensity B = 2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    simpa [frankSaddleDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      mul_comm] using frank_saddleSplay_transverse B hz
  change frankQuadratic q (B 0 0 + B 1 1) (B 1 0 - B 0 1) (B 0 0 - B 1 1)
    (B 0 1 + B 1 0) (B 0 2) (B 1 2) = _
  have ht : frankTwistSq e B = frankTwistSq n A := by
    unfold frankTwistSq
    rw [hfrob, hsq, hb]
  have hm : frankSaddleDensity B = frankSaddleDensity A := by
    unfold frankSaddleDensity
    rw [hs, hsq]
  rw [frank_quadratic_reduction q quarter mirror eighth, ← hs', ← ht', ← hb',
    hs, ht, hb, ← hm, hsd]
  ring

/-- The saddle-splay density integrates to a sum of oriented face fluxes. -/
theorem frank_saddleSplay_box_flux
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (hint : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b)) :
    (∫ x in Icc a b, frankSaddleDensity (A x)) =
      ∑ j : Fin 3,
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (b j) x)) (A (j.insertNth (b j) x)) j) -
        (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (a j) x)) (A (j.insertNth (a j) x)) j)) := by
  let F := fun j x => frankSaddleSplayCurrent (n x) (A x) j
  let G := fun j x => fderiv ℝ (F j) x
  have hDiff (j : Fin 3) (x : Fin 3 → ℝ) : DifferentiableAt ℝ (F j) x := by
    unfold F frankSaddleSplayCurrent
    exact ((hn x j).differentiableAt.mul (DifferentiableAt.fun_sum
      (fun i _ => (hA x i i).differentiableAt))).sub
      (DifferentiableAt.fun_sum
        (fun i _ => (hn x i).differentiableAt.mul (hA x j i).differentiableAt))
  have hDiv (x : Fin 3 → ℝ) :
      (∑ j, G j x (Pi.single j 1)) = frankSaddleDensity (A x) := by
    let path := fun j (t : ℝ) => x + t • Pi.single j 1
    have hpath0 (j) : path j 0 = x := by simp [path]
    have hpath (j) : HasDerivAt (path j) (Pi.single j 1) 0 := by
      simpa only [one_smul, id_eq, path] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x)
    have hn' (i j) : HasDerivAt (fun t => n (path j t) i) (A x i j) 0 := by
      rw [← hgrad x i j]
      exact (hn x i).comp_hasDerivAt_of_eq 0 (hpath j) (hpath0 j).symm
    have hA' (i j k) : HasDerivAt (fun t => A (path k t) i j)
        (DA x i j (Pi.single k 1)) 0 :=
      (hA x i j).comp_hasDerivAt_of_eq 0 (hpath k) (hpath0 k).symm
    have hF' (j) : HasDerivAt (fun t => F j (path j t)) (G j x (Pi.single j 1)) 0 :=
      (hDiff j x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hpath j) (hpath0 j).symm
    have h := frank_saddleSplay_divergence (n x) (A x)
      (fun i j k => DA x i j (Pi.single k 1))
      (fun j i t => n (path j t) i) (fun k i j t => A (path k t) i j)
      (by simp [hpath0]) (by simp [hpath0]) hn' hA' (hmixed x)
    change (∑ j, deriv (fun t => F j (path j t)) 0) = _ at h
    simp_rw [(hF' _).deriv] at h
    simpa only [frankSaddleDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      mul_comm] using h
  have h := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab F G ∅ Set.countable_empty
    (fun j x _ => (hDiff j x).continuousAt.continuousWithinAt)
    (fun x _ j => (hDiff j x).hasFDerivAt)
    (by simpa only [hDiv] using hint)
  simpa only [hDiv, F] using h

end Coelestis.SoftMatter
