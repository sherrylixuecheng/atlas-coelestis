import TrineBound.Certificate

namespace TrineBound

open OrderedRingWithSqrt3
open Certificate

/-- A positive `R`-linear functional on a `∗`-algebra `A` (e.g. `X ↦ Re Tr(ρ X)` for `ρ ≥ 0`). -/
structure PositiveFunctional (R : Type u) (A : Type v) [OrderedRingWithSqrt3 R] [StarAlgebra R A] where
  toFun : A → R
  map_zero : toFun StarAlgebra.zero = zero
  map_add : ∀ x y, toFun (StarAlgebra.add x y) = add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (StarAlgebra.smul r x) = mul r (toFun x)
  map_star_mul_nonneg : ∀ x, le zero (toFun (StarAlgebra.mul (StarAlgebra.star x) x))

namespace PositiveFunctional

variable {R : Type u} {A : Type v} [OrderedRingWithSqrt3 R] [StarAlgebra R A]

theorem map_neg (φ : PositiveFunctional R A) (x : A) :
    φ.toFun (StarAlgebra.neg x) = neg (φ.toFun x) := by
  rw [← StarAlgebra.neg_one_smul, φ.map_smul, neg_mul, one_mul]

/-- A single weighted square `c · x* x` with `c ≥ 0` has nonnegative expectation under `φ`. -/
theorem map_pos_square_nonneg (φ : PositiveFunctional R A) {c : R} (hc : le zero c) (x : A) :
    le zero (φ.toFun (StarAlgebra.smul c (StarAlgebra.mul (StarAlgebra.star x) x))) := by
  rw [φ.map_smul]
  exact mul_nonneg hc (φ.map_star_mul_nonneg x)

end PositiveFunctional

section AlgebraicEval

variable {R : Type u} {A : Type v} [OrderedRingWithSqrt3 R] [StarAlgebra R A]

/-- Evaluation of a 4-term linear combination `∑_{i=0}^3 r_i · x_i`. -/
def linComb4 (r : Fin 4 → Z3) (x : Fin 4 → A) : A :=
  StarAlgebra.add
    (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (r 0)) (x 0))
                     (StarAlgebra.smul (Z3.toRing (R := R) (r 1)) (x 1)))
    (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (r 2)) (x 2))
                     (StarAlgebra.smul (Z3.toRing (R := R) (r 3)) (x 3)))

/-- Evaluation of a 3-term linear combination `∑_{i=0}^2 r_i · x_i`. -/
def linComb3 (r : Fin 3 → Z3) (x : Fin 3 → A) : A :=
  StarAlgebra.add
    (StarAlgebra.smul (Z3.toRing (R := R) (r 0)) (x 0))
    (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (r 1)) (x 1))
                     (StarAlgebra.smul (Z3.toRing (R := R) (r 2)) (x 2)))

/-- Evaluation of the 4×4 quadratic form `∑_{i,j} G(i,j) · x(i)* · x(j)`. -/
def evalQuadRow4 (G : Fin 4 → Fin 4 → Z3) (x : Fin 4 → A) (i : Fin 4) : A :=
  StarAlgebra.add
    (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (G i 0)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 0)))
                     (StarAlgebra.smul (Z3.toRing (R := R) (G i 1)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 1))))
    (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (G i 2)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 2)))
                     (StarAlgebra.smul (Z3.toRing (R := R) (G i 3)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 3))))

def evalQuad4 (G : Fin 4 → Fin 4 → Z3) (x : Fin 4 → A) : A :=
  StarAlgebra.add
    (StarAlgebra.add (evalQuadRow4 (R := R) G x 0) (evalQuadRow4 (R := R) G x 1))
    (StarAlgebra.add (evalQuadRow4 (R := R) G x 2) (evalQuadRow4 (R := R) G x 3))

/-- Evaluation of the 3×3 quadratic form `∑_{i,j} G(i,j) · x(i)* · x(j)`. -/
def evalQuadRow3 (G : Fin 3 → Fin 3 → Z3) (x : Fin 3 → A) (i : Fin 3) : A :=
  StarAlgebra.add
    (StarAlgebra.smul (Z3.toRing (R := R) (G i 0)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 0)))
    (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (G i 1)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 1)))
                     (StarAlgebra.smul (Z3.toRing (R := R) (G i 2)) (StarAlgebra.mul (StarAlgebra.star (x i)) (x 2))))

def evalQuad3 (G : Fin 3 → Fin 3 → Z3) (x : Fin 3 → A) : A :=
  StarAlgebra.add
    (evalQuadRow3 (R := R) G x 0)
    (StarAlgebra.add (evalQuadRow3 (R := R) G x 1) (evalQuadRow3 (R := R) G x 2))

theorem eval_canonAdd (T : InvolutionTriple R A) (p q : Poly) :
    Poly.eval T (canonAdd p q) = StarAlgebra.add (Poly.eval T p) (Poly.eval T q) := by
  rw [canonAdd, Poly.eval_canon, Poly.eval_add]

theorem eval_quadRow4C (T : InvolutionTriple R A) (G : Fin 4 → Fin 4 → Z3) (u : Fin 4 → Poly) (i : Fin 4) :
    Poly.eval T (quadRow4C G u i) = evalQuadRow4 (R := R) G (fun k => Poly.eval T (u k)) i := by
  simp only [quadRow4C, evalQuadRow4, eval_canonAdd, Poly.eval_canon, Poly.eval_smul, Poly.eval_mul, Poly.eval_star]

theorem eval_quadPoly4C (T : InvolutionTriple R A) (G : Fin 4 → Fin 4 → Z3) (u : Fin 4 → Poly) :
    Poly.eval T (quadPoly4C G u) = evalQuad4 (R := R) G (fun k => Poly.eval T (u k)) := by
  simp only [quadPoly4C, evalQuad4, eval_canonAdd, eval_quadRow4C]

theorem eval_quadRow3C (T : InvolutionTriple R A) (G : Fin 3 → Fin 3 → Z3) (u : Fin 3 → Poly) (i : Fin 3) :
    Poly.eval T (quadRow3C G u i) = evalQuadRow3 (R := R) G (fun k => Poly.eval T (u k)) i := by
  simp only [quadRow3C, evalQuadRow3, eval_canonAdd, Poly.eval_canon, Poly.eval_smul, Poly.eval_mul, Poly.eval_star]

theorem eval_quadPoly3C (T : InvolutionTriple R A) (G : Fin 3 → Fin 3 → Z3) (u : Fin 3 → Poly) :
    Poly.eval T (quadPoly3C G u) = evalQuad3 (R := R) G (fun k => Poly.eval T (u k)) := by
  simp only [quadPoly3C, evalQuad3, eval_canonAdd, eval_quadRow3C]

/-- Expanding `(∑_{i=0}^3 r_i x_i)* (∑_{j=0}^3 r_j x_j)` gives the rank-1 quadratic form `r_i r_j x_i* x_j`. -/
theorem rank1_quad4 (c : Z3) (r : Fin 4 → Z3) (x : Fin 4 → A) :
    StarAlgebra.smul (Z3.toRing (R := R) c)
      (StarAlgebra.mul (StarAlgebra.star (linComb4 (R := R) r x)) (linComb4 (R := R) r x)) =
    evalQuad4 (R := R) (fun i j => c * r i * r j) x := by
  have hsmul_comm : ∀ (s t : R) (v : A), StarAlgebra.smul s (StarAlgebra.smul t v) =
      StarAlgebra.smul t (StarAlgebra.smul s v) := by
    intro s t v
    rw [← StarAlgebra.mul_smul, OrderedRingWithSqrt3.mul_comm, StarAlgebra.mul_smul]
  have hrow : ∀ i : Fin 4,
      StarAlgebra.smul (Z3.toRing (R := R) c)
        (StarAlgebra.mul (StarAlgebra.smul (Z3.toRing (R := R) (r i)) (StarAlgebra.star (x i)))
          (linComb4 (R := R) r x)) =
      evalQuadRow4 (R := R) (fun a b => c * r a * r b) x i := by
    intro i
    simp only [linComb4, evalQuadRow4, StarAlgebra.left_distrib, StarAlgebra.smul_add,
               StarAlgebra.smul_mul_left, StarAlgebra.smul_mul_right, StarAlgebra.mul_smul,
               Z3.toRing_mul]
    rw [hsmul_comm (Z3.toRing (R := R) (r 0)), hsmul_comm (Z3.toRing (R := R) (r 1)),
        hsmul_comm (Z3.toRing (R := R) (r 2)), hsmul_comm (Z3.toRing (R := R) (r 3))]
  have hstar : StarAlgebra.star (linComb4 (R := R) r x) =
      StarAlgebra.add
        (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (r 0)) (StarAlgebra.star (x 0)))
                         (StarAlgebra.smul (Z3.toRing (R := R) (r 1)) (StarAlgebra.star (x 1))))
        (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (r 2)) (StarAlgebra.star (x 2)))
                         (StarAlgebra.smul (Z3.toRing (R := R) (r 3)) (StarAlgebra.star (x 3)))) := by
    simp only [linComb4, StarAlgebra.star_add, StarAlgebra.star_smul]
  rw [hstar]
  simp only [StarAlgebra.right_distrib, StarAlgebra.smul_add, hrow, evalQuad4]

/-- Expanding `(∑_{i=0}^2 r_i x_i)* (∑_{j=0}^2 r_j x_j)` gives the rank-1 quadratic form `r_i r_j x_i* x_j`. -/
theorem rank1_quad3 (c : Z3) (r : Fin 3 → Z3) (x : Fin 3 → A) :
    StarAlgebra.smul (Z3.toRing (R := R) c)
      (StarAlgebra.mul (StarAlgebra.star (linComb3 (R := R) r x)) (linComb3 (R := R) r x)) =
    evalQuad3 (R := R) (fun i j => c * r i * r j) x := by
  have hsmul_comm : ∀ (s t : R) (v : A), StarAlgebra.smul s (StarAlgebra.smul t v) =
      StarAlgebra.smul t (StarAlgebra.smul s v) := by
    intro s t v
    rw [← StarAlgebra.mul_smul, OrderedRingWithSqrt3.mul_comm, StarAlgebra.mul_smul]
  have hrow : ∀ i : Fin 3,
      StarAlgebra.smul (Z3.toRing (R := R) c)
        (StarAlgebra.mul (StarAlgebra.smul (Z3.toRing (R := R) (r i)) (StarAlgebra.star (x i)))
          (linComb3 (R := R) r x)) =
      evalQuadRow3 (R := R) (fun a b => c * r a * r b) x i := by
    intro i
    simp only [linComb3, evalQuadRow3, StarAlgebra.left_distrib, StarAlgebra.smul_add,
               StarAlgebra.smul_mul_left, StarAlgebra.smul_mul_right, StarAlgebra.mul_smul,
               Z3.toRing_mul]
    rw [hsmul_comm (Z3.toRing (R := R) (r 0)), hsmul_comm (Z3.toRing (R := R) (r 1)),
        hsmul_comm (Z3.toRing (R := R) (r 2))]
  have hstar : StarAlgebra.star (linComb3 (R := R) r x) =
      StarAlgebra.add
        (StarAlgebra.smul (Z3.toRing (R := R) (r 0)) (StarAlgebra.star (x 0)))
        (StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) (r 1)) (StarAlgebra.star (x 1)))
                         (StarAlgebra.smul (Z3.toRing (R := R) (r 2)) (StarAlgebra.star (x 2)))) := by
    simp only [linComb3, StarAlgebra.star_add, StarAlgebra.star_smul]
  rw [hstar]
  simp only [StarAlgebra.right_distrib, StarAlgebra.smul_add, hrow, evalQuad3]

theorem alg_add4_swap (a b c d : A) :
    StarAlgebra.add (StarAlgebra.add a b) (StarAlgebra.add c d) =
    StarAlgebra.add (StarAlgebra.add a c) (StarAlgebra.add b d) := by
  rw [StarAlgebra.add_assoc a b, ← StarAlgebra.add_assoc b c d, StarAlgebra.add_comm b c,
      StarAlgebra.add_assoc c b d, ← StarAlgebra.add_assoc a c]

/-- Additivity of `evalQuad4` in the matrix argument. -/
theorem evalQuad4_add (G H : Fin 4 → Fin 4 → Z3) (x : Fin 4 → A) :
    evalQuad4 (R := R) (fun i j => G i j + H i j) x =
    StarAlgebra.add (evalQuad4 (R := R) G x) (evalQuad4 (R := R) H x) := by
  have hrow : ∀ i : Fin 4,
      evalQuadRow4 (R := R) (fun a b => G a b + H a b) x i =
      StarAlgebra.add (evalQuadRow4 (R := R) G x i) (evalQuadRow4 (R := R) H x i) := by
    intro i
    simp only [evalQuadRow4, Z3.toRing_add, StarAlgebra.add_smul]
    rw [alg_add4_swap (StarAlgebra.smul (Z3.toRing (R := R) (G i 0)) _),
        alg_add4_swap (StarAlgebra.smul (Z3.toRing (R := R) (G i 2)) _),
        alg_add4_swap]
  simp only [evalQuad4, hrow]
  rw [alg_add4_swap (evalQuadRow4 (R := R) G x 0),
      alg_add4_swap (evalQuadRow4 (R := R) G x 2),
      alg_add4_swap]

/-- Additivity of `evalQuad3` in the matrix argument. -/
theorem evalQuad3_add (G H : Fin 3 → Fin 3 → Z3) (x : Fin 3 → A) :
    evalQuad3 (R := R) (fun i j => G i j + H i j) x =
    StarAlgebra.add (evalQuad3 (R := R) G x) (evalQuad3 (R := R) H x) := by
  have hrow : ∀ i : Fin 3,
      evalQuadRow3 (R := R) (fun a b => G a b + H a b) x i =
      StarAlgebra.add (evalQuadRow3 (R := R) G x i) (evalQuadRow3 (R := R) H x i) := by
    intro i
    simp only [evalQuadRow3, Z3.toRing_add, StarAlgebra.add_smul]
    rw [alg_add4_swap (StarAlgebra.smul (Z3.toRing (R := R) (G i 1)) _),
        alg_add4_swap]
  simp only [evalQuad3, hrow]
  rw [alg_add4_swap (evalQuadRow3 (R := R) G x 1), alg_add4_swap]

/-- Scalar multiplication of `evalQuad4` in the matrix argument. -/
theorem evalQuad4_smul (s : Z3) (G : Fin 4 → Fin 4 → Z3) (x : Fin 4 → A) :
    evalQuad4 (R := R) (fun i j => s * G i j) x =
    StarAlgebra.smul (Z3.toRing (R := R) s) (evalQuad4 (R := R) G x) := by
  simp only [evalQuad4, evalQuadRow4, Z3.toRing_mul, StarAlgebra.mul_smul, StarAlgebra.smul_add]

/-- Positivity of any 4×4 quadratic form possessing a positive-scaled Bareiss `ℤ[√3]` SOS certificate. -/
theorem evalQuad4_nonneg_of_sos (φ : PositiveFunctional R A)
    {s : Z3} {G : Fin 4 → Fin 4 → Z3} {coeffs : Fin 4 → Z3} {rows : Fin 4 → Fin 4 → Z3}
    (hs : s.isPos = true)
    (hc : ∀ r : Fin 4, (coeffs r).isPos = true)
    (heq : ∀ i j : Fin 4, s * G i j = sosSum4 coeffs rows i j)
    (x : Fin 4 → A) :
    le zero (φ.toFun (evalQuad4 (R := R) G x)) := by
  have hG : (fun i j => s * G i j) =
      (fun i j => ((coeffs 0 * rows 0 i * rows 0 j + coeffs 1 * rows 1 i * rows 1 j) +
                   coeffs 2 * rows 2 i * rows 2 j) + coeffs 3 * rows 3 i * rows 3 j) := by
    funext i j; exact heq i j
  have hscaled : StarAlgebra.smul (Z3.toRing (R := R) s) (evalQuad4 (R := R) G x) =
      StarAlgebra.add
        (StarAlgebra.add
          (StarAlgebra.add
            (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 0))
              (StarAlgebra.mul (StarAlgebra.star (linComb4 (R := R) (rows 0) x)) (linComb4 (R := R) (rows 0) x)))
            (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 1))
              (StarAlgebra.mul (StarAlgebra.star (linComb4 (R := R) (rows 1) x)) (linComb4 (R := R) (rows 1) x))))
          (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 2))
            (StarAlgebra.mul (StarAlgebra.star (linComb4 (R := R) (rows 2) x)) (linComb4 (R := R) (rows 2) x))))
        (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 3))
          (StarAlgebra.mul (StarAlgebra.star (linComb4 (R := R) (rows 3) x)) (linComb4 (R := R) (rows 3) x))) := by
    rw [← evalQuad4_smul, hG, evalQuad4_add, evalQuad4_add, evalQuad4_add,
        ← rank1_quad4, ← rank1_quad4, ← rank1_quad4, ← rank1_quad4]
  have hnn : le zero (mul (Z3.toRing (R := R) s) (φ.toFun (evalQuad4 (R := R) G x))) := by
    rw [← φ.map_smul, hscaled, φ.map_add, φ.map_add, φ.map_add]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 0))) _)
          (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 1))) _))
        (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 2))) _))
      (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 3))) _)
  exact nonneg_of_mul_pos_nonneg (Z3.toRing_pos_of_isPos hs) hnn

/-- Positivity of any 3×3 quadratic form possessing a direct `ℤ[√3]` SOS certificate. -/
theorem evalQuad3_nonneg_of_sos (φ : PositiveFunctional R A)
    {G : Fin 3 → Fin 3 → Z3} {coeffs : Fin 3 → Z3} {rows : Fin 3 → Fin 3 → Z3}
    (hc : ∀ r : Fin 3, (coeffs r).isPos = true)
    (heq : ∀ i j : Fin 3, G i j = sosSum3 coeffs rows i j)
    (x : Fin 3 → A) :
    le zero (φ.toFun (evalQuad3 (R := R) G x)) := by
  have hG : G = (fun i j => (coeffs 0 * rows 0 i * rows 0 j + coeffs 1 * rows 1 i * rows 1 j) +
                             coeffs 2 * rows 2 i * rows 2 j) := by
    funext i j; exact heq i j
  have hval : evalQuad3 (R := R) G x =
      StarAlgebra.add
        (StarAlgebra.add
          (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 0))
            (StarAlgebra.mul (StarAlgebra.star (linComb3 (R := R) (rows 0) x)) (linComb3 (R := R) (rows 0) x)))
          (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 1))
            (StarAlgebra.mul (StarAlgebra.star (linComb3 (R := R) (rows 1) x)) (linComb3 (R := R) (rows 1) x))))
        (StarAlgebra.smul (Z3.toRing (R := R) (coeffs 2))
          (StarAlgebra.mul (StarAlgebra.star (linComb3 (R := R) (rows 2) x)) (linComb3 (R := R) (rows 2) x))) := by
    have hstep := congrArg (fun M => evalQuad3 (R := R) M x) hG
    rw [hstep, evalQuad3_add, evalQuad3_add, ← rank1_quad3, ← rank1_quad3, ← rank1_quad3]
  rw [hval, φ.map_add, φ.map_add]
  exact add_nonneg
    (add_nonneg
      (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 0))) _)
      (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 1))) _))
    (φ.map_pos_square_nonneg (le_of_lt (Z3.toRing_pos_of_isPos (hc 2))) _)

/-! ### The scaled universal POVM elements `E₁, E₂, E₃` (representing `1296 · M₁, 1296 · M₂, 1296 · M₃`) -/

def E1 (T : InvolutionTriple R A) : A := Poly.eval T M1_canon
def E2 (T : InvolutionTriple R A) : A := Poly.eval T (Poly.sigma M1_canon)
def E3 (T : InvolutionTriple R A) : A := Poly.eval T (Poly.sigma (Poly.sigma M1_canon))
def S2 (T : InvolutionTriple R A) : A := Poly.eval T S2_canon

theorem E2_eq_E1_cycle (T : InvolutionTriple R A) : E2 T = E1 T.cycle :=
  Poly.eval_sigma T M1_canon

theorem E3_eq_E1_cycle2 (T : InvolutionTriple R A) : E3 T = E1 T.cycle.cycle := by
  rw [E3, Poly.eval_sigma, Poly.eval_sigma]; rfl

/-- Exact scaled partition of unity: `E₁ + E₂ + E₃ = 1296 · 1` in every `∗`-algebra. -/
theorem E_sum_eq (T : InvolutionTriple R A) :
    StarAlgebra.add (E1 T) (StarAlgebra.add (E2 T) (E3 T)) =
    StarAlgebra.smul (ofInt (R := R) 1296) StarAlgebra.one := by
  have h := congrArg (Poly.eval T) povm_sum_canon_eq
  rw [Poly.eval_canon, Poly.eval_add, Poly.eval_add] at h
  simp only [Poly.eval, InvolutionTriple.evalWord, StarAlgebra.add_zero] at h
  have h1296 : Z3.toRing (R := R) ⟨1296, 0⟩ = ofInt (R := R) 1296 := Z3.toRing_ofInt 1296
  rw [h1296] at h
  exact h

/-- Positivity of `E₁` under every positive linear functional `φ`. -/
theorem E1_nonneg (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le zero (φ.toFun (E1 T)) := by
  have h := congrArg (Poly.eval T) M1_canon_eq
  rw [eval_canonAdd, eval_quadPoly4C, Poly.eval_canon, Poly.eval_smul, eval_quadPoly3C] at h
  rw [E1, ← h, φ.map_add, φ.map_smul]
  have hA := evalQuad4_nonneg_of_sos φ scaleA1_pos coeffsA1_pos A1_sos_eq (fun k => Poly.eval T (u1E k))
  have hB := evalQuad3_nonneg_of_sos φ coeffsB1_pos B1_sos_eq (fun k => Poly.eval T (u1O k))
  have h6 : le zero (Z3.toRing (R := R) ⟨6, 0⟩) := le_of_lt (Z3.toRing_pos_of_isPos (by decide))
  exact add_nonneg hA (mul_nonneg h6 hB)

theorem E2_nonneg (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le zero (φ.toFun (E2 T)) := by
  rw [E2_eq_E1_cycle]; exact E1_nonneg T.cycle φ

theorem E3_nonneg (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le zero (φ.toFun (E3 T)) := by
  rw [E3_eq_E1_cycle2]; exact E1_nonneg T.cycle.cycle φ

/-- Positivity of the margin remainder `S₂` under every positive linear functional `φ`. -/
theorem S2_nonneg (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le zero (φ.toFun (S2 T)) := by
  have h := congrArg (Poly.eval T) S2_canon_eq
  rw [eval_canonAdd, eval_quadPoly4C, Poly.eval_canon, Poly.eval_smul, eval_quadPoly3C] at h
  rw [S2, ← h, φ.map_add, φ.map_smul]
  have hA := evalQuad4_nonneg_of_sos φ scaleA2_pos coeffsA2_pos A2_sos_eq (fun k => Poly.eval T (u2E k))
  have hB := evalQuad3_nonneg_of_sos φ coeffsB2_pos B2_sos_eq (fun k => Poly.eval T (u2O k))
  have h6 : le zero (Z3.toRing (R := R) ⟨6, 0⟩) := le_of_lt (Z3.toRing_pos_of_isPos (by decide))
  exact add_nonneg hA (mul_nonneg h6 hB)

/-- Exact margin identity for `E₁`:
    `E₁ - S₂ = (864 - 648√3)·1 + 648·a + 648·b`. -/
theorem E1_sub_S2_eq (T : InvolutionTriple R A) :
    StarAlgebra.add (E1 T) (StarAlgebra.neg (S2 T)) =
    StarAlgebra.add
      (StarAlgebra.smul (Z3.toRing (R := R) ⟨864, -648⟩) StarAlgebra.one)
      (StarAlgebra.add
        (StarAlgebra.smul (ofInt (R := R) 648) T.a)
        (StarAlgebra.smul (ofInt (R := R) 648) T.b)) := by
  have h := congrArg (Poly.eval T) margin_canon_eq
  rw [Poly.eval_canon, Poly.eval_add, Poly.eval_smul] at h
  have hm1 : Z3.toRing (R := R) ⟨-1, 0⟩ = neg one := by
    rw [show (⟨-1, 0⟩ : Z3) = Z3.ofInt (-1) from rfl, Z3.toRing_ofInt, ofInt_neg, ofInt_one]
  rw [hm1, StarAlgebra.neg_one_smul] at h
  simp only [Poly.eval, InvolutionTriple.evalWord, InvolutionTriple.evalGen,
             StarAlgebra.mul_one, StarAlgebra.add_zero] at h
  have h648 : Z3.toRing (R := R) ⟨648, 0⟩ = ofInt (R := R) 648 := Z3.toRing_ofInt 648
  rw [h648] at h
  exact h

/-- Scaled lower-bound margin for `E₁` under any positive linear functional `φ`:
    `(864 - 648√3)·φ(1) + 648·(φ(a) + φ(b)) ≤ φ(E₁)`. -/
theorem E1_margin_scaled (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (φ.toFun StarAlgebra.one))
            (mul (ofInt (R := R) 648) (add (φ.toFun T.a) (φ.toFun T.b))))
       (φ.toFun (E1 T)) := by
  rw [le_iff_sub_nonneg]
  have hdiff := congrArg φ.toFun (E1_sub_S2_eq T)
  rw [φ.map_add, φ.map_neg, φ.map_add, φ.map_add, φ.map_smul, φ.map_smul, φ.map_smul,
      ← left_distrib] at hdiff
  have hS2 : φ.toFun (S2 T) =
      sub (φ.toFun (E1 T))
        (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (φ.toFun StarAlgebra.one))
             (mul (ofInt (R := R) 648) (add (φ.toFun T.a) (φ.toFun T.b)))) := by
    rw [sub, ← hdiff, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [← hS2]
  exact S2_nonneg T φ

/-- Scaled lower-bound margin for `E₂` (`a ↦ c, b ↦ -a`). -/
theorem E2_margin_scaled (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (φ.toFun StarAlgebra.one))
            (mul (ofInt (R := R) 648) (add (φ.toFun T.c) (neg (φ.toFun T.a)))))
       (φ.toFun (E2 T)) := by
  rw [E2_eq_E1_cycle]
  have h := E1_margin_scaled T.cycle φ
  simp only [InvolutionTriple.cycle, φ.map_neg] at h
  exact h

/-- Scaled lower-bound margin for `E₃` (`a ↦ -b, b ↦ -c`). -/
theorem E3_margin_scaled (T : InvolutionTriple R A) (φ : PositiveFunctional R A) :
    le (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (φ.toFun StarAlgebra.one))
            (mul (ofInt (R := R) 648) (add (neg (φ.toFun T.b)) (neg (φ.toFun T.c)))))
       (φ.toFun (E3 T)) := by
  rw [E3_eq_E1_cycle2]
  have h := E1_margin_scaled T.cycle.cycle φ
  simp only [InvolutionTriple.cycle, φ.map_neg] at h
  exact h

theorem ring_add4_swap (p q r s : R) :
    add (add p q) (add r s) = add (add p r) (add q s) := by
  rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]

/-- **Theorem (Scaled Prior-Weighted Trine Bound over any ordered ring `R` with `√3`).**
    For any three positive linear functionals `ψ₁, ψ₂, ψ₃` on any unital `∗`-algebra `A`
    and any three self-adjoint involutions `a, b, c ∈ A`:
    ```
    648 · ((ψ₁(a) - ψ₂(a)) + (ψ₁(b) - ψ₃(b)) + (ψ₂(c) - ψ₃(c)))
      - (ψ₁(E₁) + ψ₂(E₂) + ψ₃(E₃))
      ≤ (648√3 - 864) · (ψ₁(1) + ψ₂(1) + ψ₃(1)).
    ``` -/
theorem trine_bound_weighted_scaled (T : InvolutionTriple R A)
    (ψ₁ ψ₂ ψ₃ : PositiveFunctional R A) :
    le (sub (mul (ofInt (R := R) 648)
              (add (add (sub (ψ₁.toFun T.a) (ψ₂.toFun T.a))
                        (sub (ψ₁.toFun T.b) (ψ₃.toFun T.b)))
                   (sub (ψ₂.toFun T.c) (ψ₃.toFun T.c))))
            (add (ψ₁.toFun (E1 T)) (add (ψ₂.toFun (E2 T)) (ψ₃.toFun (E3 T)))))
       (mul (Z3.toRing (R := R) ⟨-864, 648⟩)
            (add (ψ₁.toFun StarAlgebra.one) (add (ψ₂.toFun StarAlgebra.one) (ψ₃.toFun StarAlgebra.one)))) := by
  have h1 := E1_margin_scaled T ψ₁
  have h2 := E2_margin_scaled T ψ₂
  have h3 := E3_margin_scaled T ψ₃
  have hsum := add_le_add h1 (add_le_add h2 h3)
  have hW :
      add (add (ψ₁.toFun T.a) (ψ₁.toFun T.b))
          (add (add (ψ₂.toFun T.c) (neg (ψ₂.toFun T.a)))
               (add (neg (ψ₃.toFun T.b)) (neg (ψ₃.toFun T.c)))) =
      add (add (sub (ψ₁.toFun T.a) (ψ₂.toFun T.a))
               (sub (ψ₁.toFun T.b) (ψ₃.toFun T.b)))
          (sub (ψ₂.toFun T.c) (ψ₃.toFun T.c)) := by
    simp only [sub]
    rw [add_comm (ψ₂.toFun T.c) (neg (ψ₂.toFun T.a)),
        ring_add4_swap (neg (ψ₂.toFun T.a)) (ψ₂.toFun T.c) (neg (ψ₃.toFun T.b)) (neg (ψ₃.toFun T.c)),
        ring_add4_swap (ψ₁.toFun T.a) (ψ₁.toFun T.b) (add (neg (ψ₂.toFun T.a)) (neg (ψ₃.toFun T.b)))
              (add (ψ₂.toFun T.c) (neg (ψ₃.toFun T.c)))]
    rw [← add_assoc (ψ₁.toFun T.a) (neg (ψ₂.toFun T.a)),
        add_assoc (add (ψ₁.toFun T.a) (neg (ψ₂.toFun T.a))) (neg (ψ₃.toFun T.b)),
        ← add_assoc (neg (ψ₃.toFun T.b)) (ψ₁.toFun T.b),
        add_comm (neg (ψ₃.toFun T.b)) (ψ₁.toFun T.b),
        ← add_assoc (add (ψ₁.toFun T.a) (neg (ψ₂.toFun T.a)))]
  have hL :
      add (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (ψ₁.toFun StarAlgebra.one))
               (mul (ofInt (R := R) 648) (add (ψ₁.toFun T.a) (ψ₁.toFun T.b))))
          (add (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (ψ₂.toFun StarAlgebra.one))
                    (mul (ofInt (R := R) 648) (add (ψ₂.toFun T.c) (neg (ψ₂.toFun T.a)))))
               (add (mul (Z3.toRing (R := R) ⟨864, -648⟩) (ψ₃.toFun StarAlgebra.one))
                    (mul (ofInt (R := R) 648) (add (neg (ψ₃.toFun T.b)) (neg (ψ₃.toFun T.c)))))) =
      add (mul (Z3.toRing (R := R) ⟨864, -648⟩)
               (add (ψ₁.toFun StarAlgebra.one) (add (ψ₂.toFun StarAlgebra.one) (ψ₃.toFun StarAlgebra.one))))
          (mul (ofInt (R := R) 648)
               (add (add (sub (ψ₁.toFun T.a) (ψ₂.toFun T.a))
                         (sub (ψ₁.toFun T.b) (ψ₃.toFun T.b)))
                    (sub (ψ₂.toFun T.c) (ψ₃.toFun T.c)))) := by
    rw [ring_add4_swap (mul (Z3.toRing (R := R) ⟨864, -648⟩) (ψ₂.toFun StarAlgebra.one)),
        ring_add4_swap (mul (Z3.toRing (R := R) ⟨864, -648⟩) (ψ₁.toFun StarAlgebra.one)),
        ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, hW]
  rw [hL] at hsum
  have hcneg : Z3.toRing (R := R) ⟨864, -648⟩ = neg (Z3.toRing (R := R) ⟨-864, 648⟩) := by
    rw [← Z3.toRing_neg]; rfl
  rw [hcneg, neg_mul] at hsum
  -- General lemma: -B + X ≤ S ⟹ X - S ≤ B
  have hrearr : ∀ B X S : R, le (add (neg B) X) S → le (sub X S) B := by
    intro B X S hle
    rw [le_iff_sub_nonneg] at hle ⊢
    have heq : sub B (sub X S) = sub S (add (neg B) X) := by
      simp only [sub, neg_add, neg_neg]
      rw [add_comm (neg X) S, ← add_assoc, add_comm B S, add_assoc]
    rw [heq]
    exact hle
  exact hrearr _ _ _ hsum

end AlgebraicEval

/-! ### Exact unscaled statements over any ordered field `R` containing `√3` (such as `ℝ`) -/

/-- An ordered field containing a positive square root of 3. -/
class OrderedFieldWithSqrt3 (R : Type u) extends OrderedRingWithSqrt3 R where
  inv : R → R
  mul_inv_cancel : ∀ {x : R}, lt zero x → mul x (inv x) = one

namespace OrderedFieldWithSqrt3

variable {R : Type u} [OrderedFieldWithSqrt3 R]

def div (x y : R) : R := mul x (inv y)

theorem inv_mul_cancel {x : R} (hx : lt zero x) : mul (inv x) x = one := by
  rw [mul_comm, mul_inv_cancel hx]

theorem inv_pos {x : R} (hx : lt zero x) : lt zero (inv x) := by
  apply pos_of_mul_pos_pos hx
  rw [mul_inv_cancel hx]
  exact zero_lt_one

theorem div_le_div_of_le {x y c : R} (hc : lt zero c) (h : le x y) :
    le (div x c) (div y c) := by
  rw [le_iff_sub_nonneg] at h ⊢
  have hsub : sub (div y c) (div x c) = mul (sub y x) (inv c) := by
    simp only [div, sub, right_distrib, neg_mul]
  rw [hsub]
  exact mul_nonneg h (le_of_lt (inv_pos hc))

end OrderedFieldWithSqrt3

section MainTheorems

variable {R : Type u} {A : Type v} [OrderedFieldWithSqrt3 R] [StarAlgebra R A]

/-- The explicit universal degree-4 POVM `(M₁, M₂, M₃)` built from any three self-adjoint involutions. -/
def M1 (T : InvolutionTriple R A) : A :=
  StarAlgebra.smul (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) (E1 T)

def M2 (T : InvolutionTriple R A) : A :=
  StarAlgebra.smul (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) (E2 T)

def M3 (T : InvolutionTriple R A) : A :=
  StarAlgebra.smul (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) (E3 T)

theorem pos_1296 : lt zero (ofInt (R := R) 1296) := ofInt_pos (by decide)
theorem pos_2 : lt zero (ofInt (R := R) 2) := ofInt_pos (by decide)
theorem pos_3 : lt zero (ofInt (R := R) 3) := ofInt_pos (by decide)

/-- **Theorem 1 (Universal Explicit POVM).**
    For any three self-adjoint involutions `a, b, c` in any unital `∗`-algebra `A` over `R`:
    1. `M₁ + M₂ + M₃ = 1` identically, and
    2. `φ(M₁) ≥ 0`, `φ(M₂) ≥ 0`, `φ(M₃) ≥ 0` for every positive linear functional `φ : A → R`. -/
theorem universal_trine_povm (T : InvolutionTriple R A) :
    (StarAlgebra.add (M1 T) (StarAlgebra.add (M2 T) (M3 T)) = StarAlgebra.one) ∧
    (∀ φ : PositiveFunctional R A,
      le zero (φ.toFun (M1 T)) ∧ le zero (φ.toFun (M2 T)) ∧ le zero (φ.toFun (M3 T))) := by
  constructor
  · simp only [M1, M2, M3]
    rw [← StarAlgebra.smul_add, ← StarAlgebra.smul_add, E_sum_eq,
        ← StarAlgebra.mul_smul, OrderedFieldWithSqrt3.inv_mul_cancel pos_1296, StarAlgebra.one_smul]
  · intro φ
    have hinv : le zero (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) :=
      le_of_lt (OrderedFieldWithSqrt3.inv_pos pos_1296)
    refine ⟨?_, ?_, ?_⟩
    · rw [M1, φ.map_smul]; exact mul_nonneg hinv (E1_nonneg T φ)
    · rw [M2, φ.map_smul]; exact mul_nonneg hinv (E2_nonneg T φ)
    · rw [M3, φ.map_smul]; exact mul_nonneg hinv (E3_nonneg T φ)

/-- **Theorem 2 (Prior-Weighted Trine Bound).**
    For any three positive linear functionals `ψ₁, ψ₂, ψ₃` (representing unnormalized `wᵢ ρᵢ` with `wᵢ = ψᵢ(1)`)
    and any three self-adjoint involutions `a, b, c ∈ A`:
    ```
    (1/2)·((ψ₁(a) - ψ₂(a)) + (ψ₁(b) - ψ₃(b)) + (ψ₂(c) - ψ₃(c)))
      - (ψ₁(M₁) + ψ₂(M₂) + ψ₃(M₃))
      ≤ (√3/2 - 2/3) · (ψ₁(1) + ψ₂(1) + ψ₃(1)).
    ``` -/
theorem prior_weighted_trine_bound (T : InvolutionTriple R A)
    (ψ₁ ψ₂ ψ₃ : PositiveFunctional R A) :
    le (sub (OrderedFieldWithSqrt3.div
              (add (add (sub (ψ₁.toFun T.a) (ψ₂.toFun T.a))
                        (sub (ψ₁.toFun T.b) (ψ₃.toFun T.b)))
                   (sub (ψ₂.toFun T.c) (ψ₃.toFun T.c)))
              (ofInt (R := R) 2))
            (add (ψ₁.toFun (M1 T)) (add (ψ₂.toFun (M2 T)) (ψ₃.toFun (M3 T)))))
       (mul (sub (OrderedFieldWithSqrt3.div s3 (ofInt (R := R) 2))
                 (OrderedFieldWithSqrt3.div (ofInt (R := R) 2) (ofInt (R := R) 3)))
            (add (ψ₁.toFun StarAlgebra.one) (add (ψ₂.toFun StarAlgebra.one) (ψ₃.toFun StarAlgebra.one)))) := by
  have h := OrderedFieldWithSqrt3.div_le_div_of_le (pos_1296 (R := R)) (trine_bound_weighted_scaled T ψ₁ ψ₂ ψ₃)
  have h648_div : ∀ x : R,
      OrderedFieldWithSqrt3.div (mul (ofInt (R := R) 648) x) (ofInt (R := R) 1296) =
      OrderedFieldWithSqrt3.div x (ofInt (R := R) 2) := by
    intro x
    unfold OrderedFieldWithSqrt3.div
    have h1296 : ofInt (R := R) 1296 = mul (ofInt (R := R) 648) (ofInt (R := R) 2) :=
      (congrArg (ofInt (R := R)) (by decide : (1296 : Int) = 648 * 2)).trans (ofInt_mul 648 2)
    have hcancel : mul (ofInt (R := R) 648) (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) =
        OrderedFieldWithSqrt3.inv (ofInt (R := R) 2) := by
      have hmul2 : mul (ofInt (R := R) 2)
            (mul (ofInt (R := R) 648) (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296))) = one := by
        rw [← mul_assoc, mul_comm (ofInt (R := R) 2), ← h1296,
            OrderedFieldWithSqrt3.mul_inv_cancel pos_1296]
      have h3 := congrArg (mul (OrderedFieldWithSqrt3.inv (ofInt (R := R) 2))) hmul2
      rw [← mul_assoc, OrderedFieldWithSqrt3.inv_mul_cancel pos_2, one_mul, mul_one] at h3
      exact h3
    rw [mul_comm (ofInt (R := R) 648) x, mul_assoc, hcancel]
  have hcoef :
      OrderedFieldWithSqrt3.div (Z3.toRing (R := R) ⟨-864, 648⟩) (ofInt (R := R) 1296) =
      sub (OrderedFieldWithSqrt3.div s3 (ofInt (R := R) 2))
          (OrderedFieldWithSqrt3.div (ofInt (R := R) 2) (ofInt (R := R) 3)) := by
    unfold OrderedFieldWithSqrt3.div Z3.toRing
    simp only [sub, right_distrib]
    have h648 : mul (mul (ofInt (R := R) 648) s3) (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) =
        mul s3 (OrderedFieldWithSqrt3.inv (ofInt (R := R) 2)) := h648_div s3
    have h864 : mul (ofInt (R := R) (-864)) (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)) =
        neg (mul (ofInt (R := R) 2) (OrderedFieldWithSqrt3.inv (ofInt (R := R) 3))) := by
      have h1296 : ofInt (R := R) 1296 = mul (ofInt (R := R) 432) (ofInt (R := R) 3) :=
        (congrArg (ofInt (R := R)) (by decide : (1296 : Int) = 432 * 3)).trans (ofInt_mul 432 3)
      have h864_eq : ofInt (R := R) (-864) = neg (mul (ofInt (R := R) 432) (ofInt (R := R) 2)) :=
        (congrArg (ofInt (R := R)) (by decide : (-864 : Int) = -(432 * 2))).trans
          ((ofInt_neg (432 * 2)).trans (congrArg neg (ofInt_mul 432 2)))
      rw [h864_eq, neg_mul]
      apply congrArg neg
      have hmul3 : mul (ofInt (R := R) 3)
            (mul (mul (ofInt (R := R) 432) (ofInt (R := R) 2))
                 (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296))) = ofInt (R := R) 2 := by
        rw [← mul_assoc, mul_comm (ofInt (R := R) 3), mul_assoc (ofInt (R := R) 432),
            mul_comm (ofInt (R := R) 2) (ofInt (R := R) 3), ← mul_assoc (ofInt (R := R) 432),
            ← h1296, mul_assoc (ofInt (R := R) 1296), mul_comm (ofInt (R := R) 2),
            ← mul_assoc (ofInt (R := R) 1296), OrderedFieldWithSqrt3.mul_inv_cancel pos_1296, one_mul]
      have h3 := congrArg (mul (OrderedFieldWithSqrt3.inv (ofInt (R := R) 3))) hmul3
      rw [← mul_assoc, OrderedFieldWithSqrt3.inv_mul_cancel pos_3, one_mul,
          mul_comm (OrderedFieldWithSqrt3.inv (ofInt (R := R) 3))] at h3
      exact h3
    rw [add_comm, h648, h864]
  have hdiv_sub : ∀ X Y : R,
      OrderedFieldWithSqrt3.div (sub X Y) (ofInt (R := R) 1296) =
      sub (OrderedFieldWithSqrt3.div X (ofInt (R := R) 1296))
          (OrderedFieldWithSqrt3.div Y (ofInt (R := R) 1296)) := by
    intro X Y
    simp only [OrderedFieldWithSqrt3.div, sub, right_distrib, neg_mul]
  have hM :
      OrderedFieldWithSqrt3.div
        (add (ψ₁.toFun (E1 T)) (add (ψ₂.toFun (E2 T)) (ψ₃.toFun (E3 T))))
        (ofInt (R := R) 1296) =
      add (ψ₁.toFun (M1 T)) (add (ψ₂.toFun (M2 T)) (ψ₃.toFun (M3 T))) := by
    simp only [M1, M2, M3, OrderedFieldWithSqrt3.div, ψ₁.map_smul, ψ₂.map_smul, ψ₃.map_smul,
               right_distrib]
    rw [mul_comm _ (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)),
        mul_comm _ (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296)),
        mul_comm _ (OrderedFieldWithSqrt3.inv (ofInt (R := R) 1296))]
  have hRHS :
      OrderedFieldWithSqrt3.div
        (mul (Z3.toRing (R := R) ⟨-864, 648⟩)
             (add (ψ₁.toFun StarAlgebra.one) (add (ψ₂.toFun StarAlgebra.one) (ψ₃.toFun StarAlgebra.one))))
        (ofInt (R := R) 1296) =
      mul (sub (OrderedFieldWithSqrt3.div s3 (ofInt (R := R) 2))
               (OrderedFieldWithSqrt3.div (ofInt (R := R) 2) (ofInt (R := R) 3)))
          (add (ψ₁.toFun StarAlgebra.one) (add (ψ₂.toFun StarAlgebra.one) (ψ₃.toFun StarAlgebra.one))) := by
    unfold OrderedFieldWithSqrt3.div at hcoef ⊢
    rw [mul_comm (Z3.toRing (R := R) ⟨-864, 648⟩), mul_assoc, hcoef, mul_comm]
  rw [hdiv_sub, h648_div, hM, hRHS] at h
  exact h

/-- **Theorem 3 (Resolution of Conjecture 6.3 — The Trine Bound, Weiner 2026).**
    For any three states `φ₁, φ₂, φ₃` (`φᵢ(1) = 1`, `φᵢ(x* x) ≥ 0`) on any unital `∗`-algebra `A`
    and any three self-adjoint involutions `a, b, c ∈ A`:
    ```
    (1/2)·((φ₁(a) - φ₂(a)) + (φ₁(b) - φ₃(b)) + (φ₂(c) - φ₃(c)))
      - (φ₁(M₁) + φ₂(M₂) + φ₃(M₃))
      ≤ 3√3 / 2 - 2.
    ```
    Applying this to the Helstrom involutions `a = W₁₂, b = W₁₃, c = W₂₃` of three quantum
    density matrices `(ρ₁, ρ₂, ρ₃)` on `ℂᵈ` yields `β = T - S_opt ≤ T - ∑ᵢ Tr(ρᵢ Mᵢ) ≤ 3√3/2 - 2`. -/
theorem conjecture_6_3_trine_bound (T : InvolutionTriple R A)
    (φ₁ φ₂ φ₃ : PositiveFunctional R A)
    (h1 : φ₁.toFun StarAlgebra.one = one)
    (h2 : φ₂.toFun StarAlgebra.one = one)
    (h3 : φ₃.toFun StarAlgebra.one = one) :
    le (sub (OrderedFieldWithSqrt3.div
              (add (add (sub (φ₁.toFun T.a) (φ₂.toFun T.a))
                        (sub (φ₁.toFun T.b) (φ₃.toFun T.b)))
                   (sub (φ₂.toFun T.c) (φ₃.toFun T.c)))
              (ofInt (R := R) 2))
            (add (φ₁.toFun (M1 T)) (add (φ₂.toFun (M2 T)) (φ₃.toFun (M3 T)))))
       (sub (OrderedFieldWithSqrt3.div (mul (ofInt (R := R) 3) s3) (ofInt (R := R) 2))
            (ofInt (R := R) 2)) := by
  have h := prior_weighted_trine_bound T φ₁ φ₂ φ₃
  rw [h1, h2, h3] at h
  have h3_eq : add (one : R) (add one one) = ofInt (R := R) 3 := by
    rw [ofInt_three, add_assoc]
  rw [h3_eq] at h
  have hrhs :
      mul (sub (OrderedFieldWithSqrt3.div s3 (ofInt (R := R) 2))
               (OrderedFieldWithSqrt3.div (ofInt (R := R) 2) (ofInt (R := R) 3)))
          (ofInt (R := R) 3) =
      sub (OrderedFieldWithSqrt3.div (mul (ofInt (R := R) 3) s3) (ofInt (R := R) 2))
          (ofInt (R := R) 2) := by
    simp only [sub, OrderedFieldWithSqrt3.div, right_distrib, neg_mul]
    congr 1
    · rw [mul_comm (mul s3 _), ← mul_assoc]
    · rw [mul_assoc, OrderedFieldWithSqrt3.inv_mul_cancel pos_3, mul_one]
  rw [hrhs] at h
  exact h

end MainTheorems

end TrineBound
