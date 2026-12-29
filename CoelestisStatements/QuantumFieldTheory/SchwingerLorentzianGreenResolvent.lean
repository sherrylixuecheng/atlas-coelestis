import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianGreenHilbertSchmidt

/-!
# Fixed-boundary resolvent identity for the switched Dirac block

Keep the incoming positive row and the outgoing negative row fixed
when changing the bulk slope. In the unperturbed frame, the two
homogeneous branches of a perturbed Green column obey a forced
equation. Their common principal jump yields the resolvent identity
through an explicit integral of the slope perturbation.

This is the local differential ingredient of the semi-separable
Dirac determinant reduction. Gesztesy and Makarov,
arXiv:math/0312267, give the corresponding integral-operator setting.
Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped Interval Matrix BigOperators Topology

namespace Coelestis.QuantumFieldTheory

/-- The bounded-time change of the Dirac generator from changing its
slope, on the time interval in which the field acts. -/
def schwingerDiracSlopePerturbation (δ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-I * ((δ * t : ℝ) : ℂ), 0; 0, I * ((δ * t : ℝ) : ℂ)]


/-- The perturbed impulse response has the unperturbed response's
principal jump. In the unperturbed frame its additional response
is exactly the integral of the slope perturbation, with the
incoming and outgoing rows held fixed. -/
theorem schwinger_fixed_boundary_green_correction
    (b₀ b₁ k M p T t s : ℝ) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Ioc 0 T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀)
    (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0)
    (i j : Fin 2) :
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
    let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
    let A := fun r : ℝ => (schwingerDiracFrameCoordinates (u₀ r) (v₀ r)
      (-I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 0 j)
      (I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 1 j)).1
    let B := fun r : ℝ => (schwingerDiracFrameCoordinates (u₀ r) (v₀ r)
      (-I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 0 j)
      (I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 1 j)).2
    IntervalIntegrable A volume 0 t ∧ IntervalIntegrable B volume 0 t ∧
    IntervalIntegrable A volume 0 T ∧ IntervalIntegrable B volume 0 T ∧
    G₁ t s i j - G₀ t s i j =
      schwingerDiracGreenFrame u₀ v₀ t i 0 * ((∫ r in 0..t, A r) -
        (α₀ * (∫ r in 0..T, A r) + β₀ * (∫ r in 0..T, B r)) / α₀) +
      schwingerDiracGreenFrame u₀ v₀ t i 1 * (∫ r in 0..t, B r) := by
  sorry

/-- The exact fixed-row pointwise mixed Green resolvent identity.
It holds off the initial endpoint for the source variable, with no
small-coupling hypothesis whenever both boundary coefficients are
nonzero. -/
theorem schwinger_fixed_boundary_green_resolvent
    (b₀ b₁ k M p T t s : ℝ) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Ioc 0 T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀)
    (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0)
    (i j : Fin 2) :
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
    let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
    let Q := schwingerDiracSlopePerturbation (b₁ - b₀)
    G₁ t s i j - G₀ t s i j =
      ∫ r in 0..T, ((G₀ t r : Matrix (Fin 2) (Fin 2) ℂ) * Q r *
        (G₁ r s : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
  sorry

/-- Both first-order Green kernels have identity jump from their
common principal derivative. Their difference is jointly continuous
through the diagonal, including the two-sided coincidence limit. -/
theorem schwinger_dirac_green_difference_continuous
    (u₀ v₀ u₁ v₁ : ℝ → ℂ) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hu₁ : Continuous u₁) (hv₁ : Continuous v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (α₀ β₀ α₁ β₁ : ℂ) (i j : Fin 2) :
    Continuous (fun z : ℝ × ℝ =>
      schwingerDiracMixedKernel u₁ v₁ α₁ β₁ z.1 z.2 i j -
        schwingerDiracMixedKernel u₀ v₀ α₀ β₀ z.1 z.2 i j) := by
  sorry

/-- Composition of bounded integral kernels on the finite time
measure, proved by Bochner Fubini on L² source classes. -/
theorem schwinger_bounded_kernel_comp_apply
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hKB : ∀ x y, ‖K (x, y)‖ ≤ C) (hLB : ∀ x y, ‖L (x, y)‖ ≤ D)
    (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hA : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ)
    (hB : ∀ f : Lp ℂ 2 μ, ((B f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, L (x, y) * f y ∂μ)
    (f : Lp ℂ 2 μ) :
    (((A * B) f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x =>
      ∫ y, (∫ r, K (x, r) * L (r, y) ∂μ) * f y ∂μ := by
  sorry

/-- The fixed-row Dirac Green perturbations on the actual time-spin
L² space satisfy the resolvent identity. The slope is extended by
clamping the time variable off the physical interval, which does
not affect the measured kernels. -/
theorem schwinger_fixed_boundary_l2_resolvent (b₀ b₁ k M p T : ℝ) (hT : 0 < T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀) (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let Q := fun r : ℝ => schwingerDiracSlopePerturbation (b₁ - b₀) (max 0 (min T r))
    let K₀ := schwingerDiracMixedPerturbationKernel u₀ v₀
      (schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T))
      (schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))) Q
    let K₁ := schwingerDiracMixedPerturbationKernel u₁ v₁
      (schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T))
      (schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))) Q
    ∃ A₀ A₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      A₀.IsHilbertSchmidt ∧ A₁.IsHilbertSchmidt ∧
      (∀ f : Lp ℂ 2 μ, ((A₀ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₀ (x, y) * f y ∂μ) ∧
      (∀ f : Lp ℂ 2 μ, ((A₁ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₁ (x, y) * f y ∂μ) ∧
      (∀ x y : ℝ × Fin 2, x.1 ∈ Set.Ioc 0 T → y.1 ∈ Set.Ioc 0 T →
        K₁ (x, y) - K₀ (x, y) = ∫ z, K₀ (x, z) * K₁ (z, y) ∂μ) ∧
      A₁ - A₀ = A₀ * A₁ := by
  sorry

/-- Taking the difference of midpoint Green values gives the
difference of the forward-side values: the common half-identity
cancels exactly. -/
theorem schwinger_fixed_boundary_green_diagonal_difference
    (u₀ v₀ u₁ v₁ : ℝ → ℂ) (α₀ β₀ α₁ β₁ : ℂ) (r : ℝ)
    (hn₀ : Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1) :
    schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ r -
        schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ r =
      (schwingerDiracMixedKernel u₁ v₁ α₁ β₁ r r : Matrix (Fin 2) (Fin 2) ℂ) -
        (schwingerDiracMixedKernel u₀ v₀ α₀ β₀ r r : Matrix (Fin 2) (Fin 2) ℂ) := by
  sorry

/-- For the actual fixed-row slope change, the trace-class operator
difference is the integral of the continuous Green-diagonal
difference against that slope perturbation. -/
theorem schwinger_fixed_boundary_l2_trace_difference (b₀ b₁ k M p T : ℝ) (hT : 0 < T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀) (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let P := schwingerDiracSlopePerturbation (b₁ - b₀)
    let Q := fun r : ℝ => P (max 0 (min T r))
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let K₀ := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
    let K₁ := schwingerDiracMixedPerturbationKernel u₁ v₁ α₁ β₁ Q
    ∃ (A₀ A₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hD : (A₁ - A₀).IsTraceClass),
      A₀.IsHilbertSchmidt ∧ A₁.IsHilbertSchmidt ∧ A₁ - A₀ = A₀ * A₁ ∧
      (∀ f : Lp ℂ 2 μ, ((A₀ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₀ (x, y) * f y ∂μ) ∧
      (∀ f : Lp ℂ 2 μ, ((A₁ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₁ (x, y) * f y ∂μ) ∧
      hD.trace = ∫ t in 0..T, Matrix.trace
        ((schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ t -
          schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ t) * P t) := by
  sorry

/-- At a nonzero real slope parameter inside the Neumann disk, the
local trace-power logarithm with its fixed-row counterterm has the
negative trace of the physical perturbed Green diagonal as its
complex derivative. The two endpoints have identical spectral rows. -/
theorem schwinger_fixed_row_bulk_log_derivative (b k M p T z : ℝ) (hT : 0 < T)
    (hz₀ : z ≠ 0) (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b k M u₀ v₀)
    (h₁ : IsSchwingerDiracMode (b + z) k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0)
    (A : Lp ℂ 2 (schwingerDiracTimeMeasure T) →L[ℂ] Lp ℂ 2 (schwingerDiracTimeMeasure T))
    (hSquare : (A * A).IsTraceClass) (hz : ‖(z : ℂ)‖ < 1 / (1 + ‖A‖)) :
    let μ := schwingerDiracTimeMeasure T
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let Q := fun r : ℝ => schwingerDiracSlopePerturbation 1 (max 0 (min T r))
    let K := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
    let J₀ := schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀
    let J₁ := schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁
    let c := -(∫ t in 0..T, Matrix.trace (J₀ t * schwingerDiracSlopePerturbation 1 t))
    (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) →
    HasDerivAt (fun w : ℂ => c * w + schwingerLocalModifiedFredholmLog A hSquare w)
      (-(∫ t in 0..T, Matrix.trace (J₁ t * schwingerDiracSlopePerturbation 1 t))) (z : ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory





