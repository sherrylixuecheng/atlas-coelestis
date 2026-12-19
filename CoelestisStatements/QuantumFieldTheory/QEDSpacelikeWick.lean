import CoelestisStatements.QuantumFieldTheory.QEDPauliVillarsCharge
import CoelestisStatements.QuantumFieldTheory.ScalarBubbleParameterReduction

/-!
# QF-13 draft · Wick rotation at fixed spatial loop momentum

In a frame with zero external energy, the original two propagators have the
same complex energy variable. For spatial off-diagonal indices their spin
numerator is independent of that variable. Both denominators have the Feynman
prescription with the same strictly positive imaginary part. A first-quadrant
square avoids their zeros, and the two far sides vanish as its size increases.
All integrals in the rotation have fixed spatial momentum. The prescription
limit is taken on the Euclidean axis with both energies squared positive.

For the Euclidean Feynman-combined kernel, completing the square and
translating the combined integrable integrand give the centered routing.
The Pauli–Villars weights imply an inverse-eighth-power propagator bound in
the norm of the centered loop momentum, enough for a quadratic numerator.
The even off-diagonal component is identified with the Ward draft's
radial cutoff limit. The spatial integral and Feynman parameter integral
have not been interchanged with the Lorentzian energy boundary value.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology Interval Real Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- A Feynman denominator with a the energy squared at fixed spatial momentum. -/
noncomputable def qedFeynmanEnergyDenominator (a ε : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - (a : ℂ) + (ε : ℂ) * I

/-- Energy dependence of a spatial off-diagonal component of the unshifted
fermion loop, with its energy-independent trace numerator N. -/
noncomputable def qedTwoPropagatorEnergy (N : ℂ) (a b ε : ℝ) (z : ℂ) : ℂ :=
  N / (qedFeynmanEnergyDenominator a ε z * qedFeynmanEnergyDenominator b ε z)

/-- The difference between real- and imaginary-axis energy cutoffs tends to
zero for the two-propagator integrand. The Wick Jacobian is I. -/
theorem qed_two_propagator_wick_defect (N : ℂ) (a b ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun R : ℝ =>
      (∫ t : ℝ in 0..R, qedTwoPropagatorEnergy N a b ε t) -
        I * (∫ t : ℝ in 0..R, qedTwoPropagatorEnergy N a b ε (t * I)))
      atTop (𝓝 0) := by sorry

/-- Both full-axis energy integrals converge absolutely at fixed spatial
momentum, and the real-axis value equals I times the rotated-axis value. -/
theorem qed_two_propagator_wick (N : ℂ) (a b ε : ℝ) (hε : 0 < ε) :
    Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε t) ∧
    Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε (t * I)) ∧
    (∫ t : ℝ, qedTwoPropagatorEnergy N a b ε t) =
      I * (∫ t : ℝ, qedTwoPropagatorEnergy N a b ε (t * I)) := by sorry

/-- The denominator from x times the (k+q) propagator plus (1−x) times
the k propagator is centered by the routing ℓ = k + xq. -/
theorem qed_euclidean_feynman_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k q : E) (s x : ℝ) :
    x * (‖k + q‖ ^ 2 + s) + (1 - x) * (‖k‖ ^ 2 + s) =
      ‖k + x • q‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2) := by sorry

/-- The Euclidean propagator pair admits the centered Feynman-parameter
formula pointwise whenever both original denominators are positive. -/
theorem qed_euclidean_feynman_combine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k q : E) (s : ℝ)
    (hk : 0 < ‖k‖ ^ 2 + s) (hkq : 0 < ‖k + q‖ ^ 2 + s) :
    (∫ x : ℝ in 0..1,
      1 / (‖k + x • q‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) ^ 2) =
      1 / ((‖k + q‖ ^ 2 + s) * (‖k‖ ^ 2 + s)) := by sorry

/-- The translated and reflected average of the unshifted off-diagonal trace
is the even polynomial used in the centered Euclidean radial reduction. -/
theorem qed_euclidean_off_diagonal_shifted_even (li lj qi qj x : ℝ) :
    let trace := fun ki kj : ℝ => 4 * (ki * (kj + qj) + (ki + qi) * kj)
    (trace (li - x * qi) (lj - x * qj) + trace (-li - x * qi) (-lj - x * qj)) / 2 =
      8 * (li * lj - x * (1 - x) * qi * qj) := by sorry

/-- The exact two-moment Pauli–Villars cancellation for the combined
squared propagators. The single-species terms are combined pointwise. -/
theorem qed_pv_squared_propagator_cancellation {D M : ℝ}
    (hD : 0 < D) (hM : 0 ≤ M) :
    1 / D ^ 2 - 2 / (D + M) ^ 2 + 1 / (D + 2 * M) ^ 2 =
      2 * M ^ 2 * (3 * D ^ 2 + 6 * D * M + 2 * M ^ 2) /
        (D ^ 2 * (D + M) ^ 2 * (D + 2 * M) ^ 2) := by sorry

/-- The Pauli–Villars combination at fixed common Euclidean denominator. -/
noncomputable def qedPVInverseSquare (D M : ℝ) : ℝ :=
  1 / D ^ 2 - 2 / (D + M) ^ 2 + 1 / (D + 2 * M) ^ 2

/-- A positive centered Feynman gap and the two Pauli–Villars cancellations
make a continuous numerator of at most quadratic growth integrable in four
Euclidean dimensions. -/
theorem qed_euclidean_centered_pv_integrable
    (N : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) → ℝ) (hN : Continuous N)
    {C D M : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ l, 1 < ‖l‖ → ‖N l‖ ≤ C * ‖l‖ ^ 2)
    (hD : 0 < D) (hM : 0 ≤ M) :
    Integrable (fun l => N l * qedPVInverseSquare (‖l‖ ^ 2 + D) M) := by sorry

/-- Translation applies to the combined integrand if it is integrable. The
unshifted and centered forms have the same integral with the numerator
translated at the same time as the denominator. -/
theorem qed_euclidean_pv_integral_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddRightInvariant]
    (N : E → ℝ) (q : E) (x s M : ℝ)
    (hInt : Integrable (fun l : E =>
      N (l - x • q) * qedPVInverseSquare (‖l‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) M) μ) :
    let unshifted := fun k : E => N k * qedPVInverseSquare
      (x * (‖k + q‖ ^ 2 + s) + (1 - x) * (‖k‖ ^ 2 + s)) M
    let centered := fun l : E =>
      N (l - x • q) * qedPVInverseSquare (‖l‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) M
    Integrable unshifted μ ∧ (∫ k, unshifted k ∂μ) = ∫ l, centered l ∂μ := by sorry

/-- The reflected centered numerator agrees pointwise with the existing
trace, in the coordinates used by the Euclidean radial integral. -/
theorem qed_euclidean_shifted_trace_matches {i j : Fin 3} (hij : i ≠ j)
    (l q : Lorentz.Vector) (x : ℝ) :
    let trace := fun ki kj : ℝ =>
      4 * (ki * (kj + q (Sum.inr j)) + (ki + q (Sum.inr i)) * kj)
    (trace (l (Sum.inr i) - x * q (Sum.inr i)) (l (Sum.inr j) - x * q (Sum.inr j)) +
      trace (-l (Sum.inr i) - x * q (Sum.inr i)) (-l (Sum.inr j) - x * q (Sum.inr j))) / 2 =
      qedOffDiagonalTrace i j l q x := by sorry

/-- After rotating the energy, both negative signs cancel in the two
propagators. The prescription becomes a negative imaginary part in each
Euclidean denominator. -/
theorem qed_two_propagator_imag_axis (N : ℂ) (a b ε t : ℝ) :
    qedTwoPropagatorEnergy N a b ε (t * I) =
      N / (((t : ℂ) ^ 2 + a - ε * I) * ((t : ℂ) ^ 2 + b - ε * I)) := by sorry

/-- At fixed spatial momentum with positive energies squared, the Euclidean
energy integral has a dominated limit as the Feynman parameter ε tends to
zero. This limit is taken on the rotated contour. -/
theorem qed_wick_prescription_limit (N : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, qedTwoPropagatorEnergy N a b ε (t * I))
      (𝓝 0) (𝓝 (∫ t : ℝ, qedTwoPropagatorEnergy N a b 0 (t * I))) := by sorry

/-- At fixed spatial momentum and positive energies squared, the
Lorentzian boundary value of the original propagator pair equals the
prescription-free Euclidean energy integral with the Wick Jacobian. -/
theorem qed_two_propagator_feynman_boundary (N : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, qedTwoPropagatorEnergy N a b ε t)
      (𝓝[>] 0) (𝓝 (I * ∫ t : ℝ, qedTwoPropagatorEnergy N a b 0 (t * I))) := by sorry

/-- The centered even component with the three species combined before
integration. The loop measure normalization is applied outside this kernel. -/
noncomputable def qedPVCenteredOffDiagonal (i j : Fin 3) (q : Lorentz.Vector)
    (x M : ℝ) (l : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) : ℝ :=
  qedOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x *
    qedPVInverseSquare (‖l‖ ^ 2 + x * (1 - x) * qedPVQSq q) M

/-- The convergent whole-space even component agrees with the radial tensor
limit used by the reference subtraction and the running-charge theorem. -/
theorem qed_euclidean_centered_pv_radial_match {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0) (x : ℝ)
    {M : ℝ} (hD : 0 < x * (1 - x) * qedPVQSq q) (hM : 0 < M)
    : Tendsto (fun Λ => qedPVPolarizationCutoff q (Sum.inr i) (Sum.inr j)
      (x * (1 - x)) M Λ) atTop
      (𝓝 ((∫ l, qedPVCenteredOffDiagonal i j q x M l) / (2 * Real.pi) ^ 4)) := by sorry

/-- The reference-minus-target difference of the normalized off-diagonal
whole-space integrals is the density in the one-loop charge matching. -/
theorem qed_euclidean_centered_pv_reference {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (t : ℝ) {x M : ℝ} (hx : x ∈ Ioo 0 1) (hM : 0 < M)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0) :
    ((∫ l, qedPVCenteredOffDiagonal i j q₀ x M l) / (2 * Real.pi) ^ 4) /
        -(q₀ (Sum.inr i) * q₀ (Sum.inr j)) -
      ((∫ l, qedPVCenteredOffDiagonal i j q x M l) / (2 * Real.pi) ^ 4) /
        -(q (Sum.inr i) * q (Sum.inr j)) = qedPVSubtractedDensity t M x := by sorry

end Coelestis.QuantumFieldTheory
