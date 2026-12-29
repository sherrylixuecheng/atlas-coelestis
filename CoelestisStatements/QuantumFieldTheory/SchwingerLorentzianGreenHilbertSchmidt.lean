import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianBoundaryGreen
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Ops
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert–Schmidt realization of the finite-time Dirac Green kernel

A bounded measurable scalar kernel on a finite measure space acts
on actual L² classes. Pairing a source with the conjugate kernel row
identifies its integral, and finite Bessel bounds on the rows prove
Hilbert–Schmidt membership. The spinor kernel is encoded on time
times the two-component counting space.

Gesztesy and Makarov, arXiv:math/0312267, use the semi-separable
Hilbert–Schmidt kernels underlying modified Fredholm determinants.
This file establishes the operator-ideal input. It does not invoke
a global modified determinant or an integrated variational identity.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set Asymptotics
open scoped BigOperators InnerProductSpace Matrix Topology Interval

namespace Coelestis.QuantumFieldTheory

/-- Restricted Lebesgue time measure times the two-component counting
measure. Endpoints carry zero Lebesgue mass. -/
noncomputable def schwingerDiracTimeMeasure (T : ℝ) : Measure (ℝ × Fin 2) :=
  (volume.restrict (Set.Ioc 0 T)).prod Measure.count

/-- The two homogeneous columns in the Dirac Green solution. -/
def schwingerDiracGreenFrame (u v : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(u t), -star (v t); (v t), star (u t)]

/-- Coordinates of a source in the evolving Dirac frame. -/
def schwingerDiracGreenFrameAdjoint (u v : ℝ → ℂ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (u s), star (v s); -v s, u s]

/-- The mixed Green kernel: the forward Cauchy response minus the
homogeneous correction that sets the outgoing boundary value to zero. -/
noncomputable def schwingerDiracMixedKernel
    (u v : ℝ → ℂ) (α β : ℂ) (t s : ℝ) (i j : Fin 2) : ℂ :=
  (if s ≤ t then (schwingerDiracGreenFrame u v t * schwingerDiracGreenFrameAdjoint u v s) i j
    else 0) -
    schwingerDiracGreenFrame u v t i 0 *
      ((α * schwingerDiracGreenFrameAdjoint u v s 0 j +
        β * schwingerDiracGreenFrameAdjoint u v s 1 j) / α)

/-- The mixed Green kernel followed by pointwise bulk multiplication,
written on the scalar time-component product space. -/
noncomputable def schwingerDiracMixedPerturbationKernel
    (u v : ℝ → ℂ) (α β : ℂ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (z : (ℝ × Fin 2) × (ℝ × Fin 2)) : ℂ :=
  ∑ j : Fin 2, schwingerDiracMixedKernel u v α β z.1.1 z.2.1 z.1.2 j * Q z.2.1 j z.2.2

/-- A bounded measurable kernel on a finite measure space determines a
bounded Hilbert–Schmidt map of genuine L² equivalence classes. -/
theorem schwinger_bounded_kernel_hilbert_schmidt_norm
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X × X → ℂ) (hK : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K (x, y)‖ ≤ C) :
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt),
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      hA.normSq ≤ C ^ 2 * (μ.real Set.univ) ^ 2 ∧
      ‖A‖ ≤ C * μ.real Set.univ := by
  sorry

/-- A bounded measurable kernel on a finite measure space determines a
bounded Hilbert–Schmidt map of genuine L² equivalence classes. -/
theorem schwinger_bounded_kernel_hilbert_schmidt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X × X → ℂ) (hK : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K (x, y)‖ ≤ C) :
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt),
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      hA.normSq ≤ C ^ 2 * (μ.real Set.univ) ^ 2 := by
  sorry

/-- The fixed-row Green kernel composed with a bounded bulk
multiplier is measurable and has a uniform scalar component bound. -/
theorem schwinger_fixed_row_green_kernel_bound
    (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (α β : ℂ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : ∀ i j, Measurable (fun s => Q s i j))
    (B : ℝ) (hB : 0 ≤ B) (hQB : ∀ s i j, ‖Q s i j‖ ≤ B) :
    let K := schwingerDiracMixedPerturbationKernel u v α β Q
    Measurable K ∧ ∀ x y, ‖K (x, y)‖ ≤ 2 * (2 + (‖α‖ + ‖β‖) / ‖α‖) * B := by
  sorry

/-- The finite-time mixed Dirac Green response followed by a bounded
bulk perturbation is realized by a genuine Hilbert–Schmidt operator on
the finite-interval spinor L² space. -/
theorem schwinger_dirac_mixed_perturbation_hilbert_schmidt
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hQ : ∀ i j, Measurable (fun s => Q s i j))
    (B : ℝ) (hB : 0 ≤ B) (hQB : ∀ s i j, ‖Q s i j‖ ≤ B) :
    let μ := schwingerDiracTimeMeasure T
    let α := schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T)
    let β := schwingerNegativeBandAmplitude (k + b * T) M (-star (v T)) (star (u T))
    let K := schwingerDiracMixedPerturbationKernel u v α β Q
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt),
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      hA.normSq ≤ (2 * (2 + (‖α‖ + ‖β‖) / ‖α‖) * B) ^ 2 * (μ.real Set.univ) ^ 2 := by
  sorry

/-- On a continuous source the time-component Green kernel gives
the previously constructed forced solution with both mixed
boundary data zero. The scalar time integration uses the same
two-component sum as counting measure on `Fin 2`. -/
theorem schwinger_dirac_mixed_kernel_recovers_green
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0)
    (f g : C(ℝ, ℂ)) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (i : Fin 2) :
    let p := k + b * T
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    let F := fun s : ℝ => ![f s, g s]
    let source : SchwingerDiracBoundaryData := ((f, g), (0, 0))
    let G := schwingerDiracCauchyGreen u v (schwingerDiracBoundaryPullback p M T u v source) t
    (∫ s in 0..T, ∑ j : Fin 2, schwingerDiracMixedKernel u v α β t s i j * F s j) =
      ![G.1, G.2] i := by
  sorry

section LocalModifiedDeterminant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The local logarithm of the two-modified determinant of `1 - z A`.
The linear trace is subtracted, so only trace-class powers occur. -/
noncomputable def schwingerLocalModifiedFredholmLog (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) : ℂ :=
  -(∑' n : ℕ, z ^ (n + 2) * hSquare.tracePairing (A ^ n) / (n + 2 : ℂ))

/-- Restore a prescribed linear trace counterterm, then exponentiate
the local modified determinant logarithm. -/
noncomputable def schwingerLocalRegularizedDet (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (counterterm z : ℂ) : ℂ :=
  Complex.exp (counterterm * z + schwingerLocalModifiedFredholmLog A hSquare z)

/-- The square of the Hilbert–Schmidt Green perturbation is trace class. -/
theorem schwinger_hilbert_schmidt_square_trace_class (A : H →L[ℂ] H)
    (hA : A.IsHilbertSchmidt) : (A * A).IsTraceClass := by
  sorry

/-- Absolute convergence of the trace series on a uniform operator-norm
disk, with an explicit quadratic bound. -/
theorem schwinger_local_modified_fredholm_log_bound (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) (hz : ‖z‖ * ‖A‖ ≤ 1 / 2) :
    Summable (fun n : ℕ => ‖z ^ (n + 2) * hSquare.tracePairing (A ^ n) / (n + 2 : ℂ)‖) ∧
    ‖schwingerLocalModifiedFredholmLog A hSquare z‖ ≤ 2 * hSquare.traceNorm * ‖z‖ ^ 2 := by
  sorry

/-- The restored local determinant is unity at zero coupling and has
derivative equal to the linear trace counterterm. -/
theorem schwinger_local_regularized_det_derivative (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (c : ℂ) :
    schwingerLocalRegularizedDet A hSquare c 0 = 1 ∧
      HasDerivAt (schwingerLocalRegularizedDet A hSquare c) c 0 := by
  sorry

end LocalModifiedDeterminant

/-- The independently defined local bulk determinant uses the
Hilbert–Schmidt realization of the mixed Green response. Its linear
trace counterterm gives precisely the outgoing first-variation
quotient for a trace-free perturbation. -/
theorem schwinger_dirac_local_bulk_det_first_variation
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ∀ t, Matrix.trace (Q t) = 0)
    (hQ : ∀ i j, Measurable (fun s => Q s i j))
    (B : ℝ) (hB : 0 ≤ B) (hQB : ∀ s i j, ‖Q s i j‖ ≤ B)
    (f g : C(ℝ, ℂ)) (hSource : ∀ t,
      f t = Q t 0 0 * u t + Q t 0 1 * v t ∧
      g t = Q t 1 0 * u t + Q t 1 1 * v t)
    (x y : ℝ → ℂ) (hVariation : IsSchwingerForcedDiracMode b k M f g x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let p := k + b * T
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    let K := schwingerDiracMixedPerturbationKernel u v α β Q
    let c := -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t))
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (_hA : A.IsHilbertSchmidt)
      (hSquare : (A * A).IsTraceClass),
      (∀ a : Lp ℂ 2 μ, ((A a : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun s => ∫ t, K (s, t) * a t ∂μ) ∧
      HasDerivAt (schwingerLocalRegularizedDet A hSquare c)
        (schwingerNegativeBandAmplitude p M (x T) (y T) / α) 0 := by
  sorry

/-- The adjoint of the bounded L² kernel operator has the conjugate
transposed kernel. The equality is on L² equivalence classes. -/
theorem schwinger_kernel_adjoint_representation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X × X → ℂ) (hK : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K (x, y)‖ ≤ C)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hA : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ) :
    ∀ f : Lp ℂ 2 μ, ((star A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, star (K (y, x)) * f y ∂μ := by
  sorry

/-- The product of two bounded measurable Hilbert–Schmidt kernels has
trace equal to the integral of its composed kernel on the diagonal.
The trace-class proof is by Hilbert–Schmidt factorization. Unlike the
individual Green kernels, the product contributes no diagonal jump
convention to the trace. -/
theorem schwinger_green_kernel_product_trace
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBoundK : ∀ x y, ‖K (x, y)‖ ≤ C) (hBoundL : ∀ x y, ‖L (x, y)‖ ≤ D)
    (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt)
    (hRepA : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ)
    (hRepB : ∀ f : Lp ℂ 2 μ, ((B f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, L (x, y) * f y ∂μ) :
    ∃ hAB : (A * B).IsTraceClass,
      hAB.trace = ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ := by
  sorry

section LocalResolventDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Neumann resolvent of `1 - z A` on its operator-norm disk. -/
noncomputable def schwingerLocalNeumannResolvent (A : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  ∑' n : ℕ, (z • A) ^ n

/-- Termwise differentiation of the trace-power logarithm identifies
the full local derivative with the trace pairing against the
Neumann resolvent. -/
theorem schwinger_local_modified_log_resolvent_derivative (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) (hz : ‖z‖ < 1 / (1 + ‖A‖)) :
    HasDerivAt (schwingerLocalModifiedFredholmLog A hSquare)
      (-z * hSquare.tracePairing (schwingerLocalNeumannResolvent A z)) z := by
  sorry


/-- The trace-pairing derivative is the trace of the actual resolvent
difference. This uses the Neumann inverse identity, with no trace
assigned to the individual Hilbert–Schmidt terms. -/
theorem schwinger_local_resolvent_trace_difference (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) (hz : ‖z • A‖ < 1) :
    let R := schwingerLocalNeumannResolvent A z
    ∃ hDiff : (A * R - A).IsTraceClass,
      hDiff.trace = z * hSquare.tracePairing R := by
  sorry

end LocalResolventDerivative

/-- When the perturbed Green response represents the Neumann
resolvent composition, the bulk logarithmic derivative is the
linear counterterm minus the composed kernel's diagonal trace.
Only the Hilbert–Schmidt product contributes the second term. -/
theorem schwinger_local_green_resolvent_log_derivative
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [IsFiniteMeasure μ] (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBoundK : ∀ x y, ‖K (x, y)‖ ≤ C) (hBoundL : ∀ x y, ‖L (x, y)‖ ≤ D)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt)
    (hSquare : (A * A).IsTraceClass)
    (z c : ℂ) (hz : ‖z‖ < 1 / (1 + ‖A‖))
    (hRepK : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ)
    (hRepL : ∀ f : Lp ℂ 2 μ,
      (((A * schwingerLocalNeumannResolvent A z) f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => ∫ y, L (x, y) * f y ∂μ) :
    HasDerivAt (fun w : ℂ => c * w + schwingerLocalModifiedFredholmLog A hSquare w)
      (c - z * ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ) z := by
  sorry

/-- Two bounded continuous kernels for the same L² operator agree
pointwise on the closure of the measured open interior. This
promotes the equality of a continuous Green-kernel difference and
a composed resolvent kernel to their diagonal values. -/
theorem schwinger_continuous_kernels_eq_on_closure
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (s : Set X) [IsFiniteMeasure (μ.restrict s)]
    (K L : X × X → ℂ) (hK : Continuous K) (hL : Continuous L)
    (C : ℝ) (hC : 0 ≤ C) (hKB : ∀ x y, ‖K (x, y)‖ ≤ C)
    (hLB : ∀ x y, ‖L (x, y)‖ ≤ C)
    (A : Lp ℂ 2 (μ.restrict s) →L[ℂ] Lp ℂ 2 (μ.restrict s))
    (hRepK : ∀ f : Lp ℂ 2 (μ.restrict s), ((A f : Lp ℂ 2 (μ.restrict s)) : X → ℂ) =ᵐ[μ.restrict s]
      fun x => ∫ y in s, K (x, y) * f y ∂μ)
    (hRepL : ∀ f : Lp ℂ 2 (μ.restrict s), ((A f : Lp ℂ 2 (μ.restrict s)) : X → ℂ) =ᵐ[μ.restrict s]
      fun x => ∫ y in s, L (x, y) * f y ∂μ) :
    ∀ x ∈ closure (interior s), ∀ y ∈ closure (interior s), K (x, y) = L (x, y) := by
  sorry

end Coelestis.QuantumFieldTheory


