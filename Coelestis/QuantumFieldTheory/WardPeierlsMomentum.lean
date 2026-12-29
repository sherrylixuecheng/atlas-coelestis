import Coelestis.QuantumFieldTheory.WardLatticeBackground

/-!
# QF-158 · A continuous Peierls twist and the longitudinal momentum vertex

For finitely many sites and configurations, twist each link by the real
momentum parameter times the coordinate difference. The vertex is the
incoming inverse kernel times the divided difference of the endpoint
phase. Its value at zero transfer is the infinitesimal phase response.
The partition sum and the full propagator at zero twist are nonsingular.

Diagonal conjugation preserves the determinant weights and transports the
full inverse. The phase difference then gives the contracted identity.
Differentiation at zero transfer gives the commutator and continuity.
For a translation-invariant kernel with internal labels, the origin row
gives a Fourier symbol with the specified real displacement representatives.
These representatives define an interpolation between periodic momenta.
The interpolation need not preserve translation invariance at other twists.
No infinite-volume limit or identification with a continuum QED vertex is used.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Full two-point matrix in a constant longitudinal background. -/
noncomputable def wardTwist (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p : ℝ) : Matrix ι ι ℂ :=
  wardFullPropagator w D (fun i j => p * (x i - x j))

/-- Endpoint phase response per unit transfer, with the incoming kernel held fixed. -/
noncomputable def wardTwistVertex (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p q : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    dslope (fun t : ℝ => Complex.exp (Complex.I * ((x i : ℂ) - x j) * t)) 0 q *
      (wardTwist w D x p)⁻¹ i j

private theorem phase_deriv (z : ℂ) (p : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (z * t)) (Complex.exp (z * p) * z) p := by
  have h := (((hasDerivAt_id' (p : ℂ)).const_mul z).cexp).comp_ofReal
  simpa using h

private theorem phase_matrix (x : ι → ℝ) (k : ℝ) :
    let P := Matrix.diagonal (fun i => Complex.exp (Complex.I * (x i : ℂ) * k))
    let Q := Matrix.diagonal (fun i => Complex.exp (-(Complex.I * (x i : ℂ)) * k))
    P * Q = 1 ∧ Q * P = 1 := by
  dsimp only
  constructor <;> rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one] <;>
    congr 1 <;> funext i <;> rw [← Complex.exp_add, ← add_mul] <;> simp

/-- The phase response contracts to the difference of the actual inverse
propagators and is continuous at zero transfer. -/
theorem ward_peierls_momentum_vertex (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p : ℝ) (hZ : ∑ s, w s * (D s).det ≠ 0)
    (hS : IsUnit (wardTwist w D x 0).det) :
    (∀ k : ℝ, ∑ s, w s * (wardPeierls (D s) (fun i j => k * (x i - x j))).det ≠ 0) ∧
    (∀ k, wardTwist w D x k * (wardTwist w D x k)⁻¹ = 1 ∧
      (wardTwist w D x k)⁻¹ * wardTwist w D x k = 1) ∧
    (∀ k : ℝ, ∀ i j, (wardTwist w D x k)⁻¹ i j =
      Complex.exp (Complex.I * ((x i : ℂ) - x j) * k) * (wardTwist w D x 0)⁻¹ i j) ∧
    (∀ q : ℝ, (q : ℂ) • wardTwistVertex w D x p q =
      (wardTwist w D x (p + q))⁻¹ - (wardTwist w D x p)⁻¹) ∧
    ContinuousAt (wardTwistVertex w D x p) 0 ∧
    HasDerivAt (fun k => (wardTwist w D x k)⁻¹) (wardTwistVertex w D x p 0) p := by
  let P (k : ℝ) := Matrix.diagonal (fun i => Complex.exp (Complex.I * (x i : ℂ) * k))
  let Q (k : ℝ) := Matrix.diagonal (fun i => Complex.exp (-(Complex.I * (x i : ℂ)) * k))
  have hP (k : ℝ) : P k * Q k = 1 := (phase_matrix x k).1
  have hQ (k : ℝ) : Q k * P k = 1 := (phase_matrix x k).2
  have hdet (k : ℝ) : (P k).det * (Q k).det = 1 := by
    rw [← Matrix.det_mul, hP, Matrix.det_one]
  have hconj (k : ℝ) (M : Matrix ι ι ℂ) :
      (P k * M * Q k).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet, one_mul]
  have hinv (k : ℝ) (M : Matrix ι ι ℂ) :
      (P k * M * Q k)⁻¹ = P k * M⁻¹ * Q k := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (hP k),
      Matrix.inv_eq_left_inv (hQ k), Matrix.mul_assoc]
  have hlink (k : ℝ) (M : Matrix ι ι ℂ) :
      wardPeierls M (fun i j => k * (x i - x j)) = P k * M * Q k := by
    ext i j
    simp only [wardPeierls, Matrix.of_apply, P, Q, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hzero (M : Matrix ι ι ℂ) : wardPeierls M (fun _ _ => 0) = M := by
    ext i j
    simp [wardPeierls]
  have hfull (k : ℝ) : wardTwist w D x k = P k * wardTwist w D x 0 * Q k := by
    simp only [wardTwist, wardFullPropagator, zero_mul, hzero, hlink, hconj, hinv,
      Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hentry (k : ℝ) (i j : ι) : (wardTwist w D x k)⁻¹ i j =
      Complex.exp (Complex.I * ((x i : ℂ) - x j) * k) * (wardTwist w D x 0)⁻¹ i j := by
    rw [hfull, hinv]
    simp only [P, Q, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    ring
  refine ⟨fun k => ?_, fun k => ?_, hentry, fun q => ?_, ?_, ?_⟩
  · simpa only [hlink, hconj] using hZ
  · have hunit : IsUnit (wardTwist w D x k).det := by rw [hfull, hconj]; exact hS
    exact ⟨Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩
  · ext i j
    let z := Complex.I * ((x i : ℂ) - x j)
    have hphase := sub_smul_dslope (fun t : ℝ => Complex.exp (z * t)) 0 q
    simp only [sub_zero, Complex.real_smul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hphase
    simp only [Matrix.smul_apply, smul_eq_mul, wardTwistVertex, Matrix.of_apply,
      Matrix.sub_apply, hentry p i j, hentry (p + q) i j, ← mul_assoc]
    rw [hphase]
    simp only [z, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (continuousAt_dslope_same.mpr (phase_deriv _ 0).differentiableAt).mul continuousAt_const
  · apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simp only [wardTwistVertex, Matrix.of_apply, dslope_same, (phase_deriv _ 0).deriv,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hentry p i j]
    refine ((phase_deriv (Complex.I * ((x i : ℂ) - x j)) p).mul_const
      ((wardTwist w D x 0)⁻¹ i j)).congr_of_eventuallyEq ?_ |>.congr_deriv (by ring)
    exact Filter.Eventually.of_forall fun k => hentry k i j

/-- The zero-transfer vertex is the position commutator of the incoming
inverse, including the factor of i from the Peierls phase. -/
theorem ward_peierls_forward_commutator (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p : ℝ) :
    wardTwistVertex w D x p 0 =
      Complex.I • (Matrix.diagonal (fun i => (x i : ℂ)) * (wardTwist w D x p)⁻¹ -
        (wardTwist w D x p)⁻¹ * Matrix.diagonal (fun i => (x i : ℂ))) := by
  ext i j
  simp only [wardTwistVertex, Matrix.of_apply, dslope_same, (phase_deriv _ 0).deriv,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Sum the origin row over cells, retaining both internal indices. -/
def wardOriginBlock {G n : Type*} [Fintype G] [AddCommGroup G]
    (M : Matrix (G × n) (G × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun a b => ∑ r, M (0, a) (r, b)

/-- At a momentum whose phase is a character, the origin block is the
Fourier multiplier of the translation-invariant inverse kernel. The
real displacement lift specifies the vertex at arbitrary transfers. -/
theorem ward_peierls_fourier_vertex {G n : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] [Fintype n] [DecidableEq n]
    (w : σ → ℂ) (D : σ → Matrix (G × n) (G × n) ℂ) (x : G → ℝ) (p : ℝ)
    (hZ : ∑ s, w s * (D s).det ≠ 0)
    (hS : IsUnit (wardTwist w D (fun i => x i.1) 0).det)
    (hTrans : ∀ r s a b, (wardTwist w D (fun i => x i.1) 0)⁻¹ (r, a) (s, b) =
      (wardTwist w D (fun i => x i.1) 0)⁻¹ (0, a) (s - r, b))
    (χ : AddChar G ℂ)
    (hχ : ∀ r, χ r = Complex.exp (Complex.I * ((x 0 : ℂ) - x r) * p)) :
    let K (k : ℝ) := wardOriginBlock (wardTwist w D (fun i => x i.1) k)⁻¹
    let Γ (q : ℝ) := wardOriginBlock (wardTwistVertex w D (fun i => x i.1) p q)
    (∀ r a b, ∑ s, (wardTwist w D (fun i => x i.1) 0)⁻¹ (r, a) (s, b) * χ s =
      χ r * K p a b) ∧
    (∀ q : ℝ, (q : ℂ) • Γ q = K (p + q) - K p) ∧
    ContinuousAt Γ 0 ∧ HasDerivAt K (Γ 0) p := by
  dsimp only
  obtain ⟨_, _, hentry, hcontract, hcont, hderiv⟩ :=
    ward_peierls_momentum_vertex w D (fun i => x i.1) p hZ hS
  refine ⟨fun r a b => ?_, fun q => ?_, ?_, ?_⟩
  · let M := (wardTwist w D (fun i => x i.1) 0)⁻¹
    rw [← Equiv.sum_comp (Equiv.addRight r) (fun s => M (r, a) (s, b) * χ s)]
    simp only [wardOriginBlock, Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change M (r, a) (s + r, b) * χ (s + r) = _
    rw [show M (r, a) (s + r, b) = M (0, a) (s, b) by
      simpa only [M, add_sub_cancel_right] using hTrans r (s + r) a b,
      AddChar.map_add_eq_mul, hentry p (0, a) (s, b), ← hχ s]
    dsimp only [M]
    ring
  · ext a b
    simp only [wardOriginBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun M : Matrix (G × n) (G × n) ℂ => M (0, a) (s, b)) (hcontract q)
  · have horigin : Continuous (wardOriginBlock : Matrix (G × n) (G × n) ℂ → Matrix n n ℂ) := by
      apply continuous_pi
      intro a
      apply continuous_pi
      intro b
      exact continuous_finsetSum _ fun s _ =>
        (continuous_apply (s, b)).comp (continuous_apply (0, a))
    exact horigin.continuousAt.comp hcont
  · apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    exact HasDerivAt.fun_sum fun s _ =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hderiv (0, a)) (s, b)

end Coelestis.QuantumFieldTheory
