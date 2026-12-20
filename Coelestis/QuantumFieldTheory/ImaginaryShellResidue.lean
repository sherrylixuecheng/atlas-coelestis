import Coelestis.QuantumFieldTheory.IsolatedSpectralPole
import Hilbert6.Spectral.ProjectionValuedMeasure
import Mathlib.Tactic

/-!
# QF-07 · Spectral amputation along imaginary off-shell approach

For any finite positive mass-square measure, multiplication by the imaginary
shell offset and approach from above extract the exact spectral atom,
including when the continuum accumulates at that mass. The amputated
integrand is bounded by one. For an actual projection-valued spectral
measure the result is the one-particle projection weight. This is a
two-point spectral amputation result; multipoint in/out reduction
requires scattering-state construction.

## QF-07 · Joint amputation for factorized external spectral legs

A product of independent scalar spectral resolvents, times a regular
vertex, has a joint imaginary-shell residue equal to the vertex limit
times all spectral atom weights. The regular vertex and factorization
are inputs. This does not identify an interacting correlator with the
factorized model or construct scattering matrix elements.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory Set Hilbert6.Spectral
open scoped Topology InnerProductSpace

/-- Imaginary off-shell amputation extracts the atom with no spectral gap assumption. -/
theorem scalar_spectral_imaginary_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℝ) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) * Complex.I) *
      scalarSpectralResolvent μ ((m : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 ((μ.real {m} : ℝ) : ℂ)) := by
  let K (ε s : ℝ) : ℂ := ((ε : ℂ) * Complex.I) / ((m : ℂ) + (ε : ℂ) * Complex.I - s)
  let f : ℝ → ℂ := ({m} : Set ℝ).indicator (fun _ => 1)
  have hPoint (s : ℝ) : Tendsto (fun ε => K ε s) (𝓝[>] (0 : ℝ)) (𝓝 (f s)) := by
    by_cases hs : s = m
    · subst m
      have hEq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (1 : ℂ) = K ε s := by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
        have he : (ε : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hε).ne') Complex.I_ne_zero
        simp [K, add_sub_cancel_left, he]
      simpa [f] using tendsto_const_nhds.congr' hEq
    · have ht : Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => (ε : ℂ) * Complex.I) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hDen : Tendsto (fun ε : ℝ => (m : ℂ) + (ε : ℂ) * Complex.I - s)
          (𝓝[>] (0 : ℝ)) (𝓝 ((m : ℂ) - s)) := by
        simpa using (ht.const_add (m : ℂ)).sub_const (s : ℂ)
      have hne : (m : ℂ) - s ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hs))
      simpa [K, f, hs, Pi.div_def] using ht.div hDen hne
  have hBound (ε s : ℝ) : ‖K ε s‖ ≤ 1 := by
    have hDen : |ε| ≤ ‖(m : ℂ) + (ε : ℂ) * Complex.I - s‖ := by
      simpa [Complex.mul_im] using Complex.abs_im_le_norm ((m : ℂ) + (ε : ℂ) * Complex.I - s)
    simp only [K, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hz : (m : ℂ) + (ε : ℂ) * Complex.I - s = 0
    · simp [hz]
    · exact (div_le_one (norm_pos_iff.mpr hz)).mpr hDen
  have hDCT : Tendsto (fun ε => ∫ s, K ε s ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, f s ∂μ)) := by
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun ε => (show Measurable (K ε) by unfold K; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall (hBound ε)) (integrable_const _)
      (Eventually.of_forall hPoint)
  have hAtom : (∫ s, f s ∂μ) = ((μ.real {m} : ℝ) : ℂ) := by
    unfold f
    rw [integral_indicator_const (1 : ℂ) (measurableSet_singleton m)]
    simp [Complex.real_smul]
  rw [hAtom] at hDCT
  refine hDCT.congr fun ε => ?_
  simp [K, scalarSpectralResolvent, div_eq_mul_inv, integral_const_mul]

/-- The amputated spectral matrix element equals the mass-shell projection weight. -/
theorem scalar_pvm_imaginary_atom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjectionValuedMeasure ℝ H) (ψ : H) (m : ℝ) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) * Complex.I) *
      scalarSpectralResolvent (P.assoc ψ) ((m : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (↑(⟪ψ, P {m} ψ⟫_ℂ).re : ℂ)) := by
  simpa only [measureReal_def, P.assoc_apply ψ (measurableSet_singleton m)] using
    scalar_spectral_imaginary_atom (P.assoc ψ) m

end Coelestis.QuantumFieldTheory

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Filter Set
open scoped Topology BigOperators

/-- The joint shell filter need not approach the separate shells at equal rates. -/
theorem joint_scalar_spectral_amputation {ι X : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (m : ι → ℝ)
    (F : Filter X) (ε : ι → X → ℝ) (V : X → ℂ) (v : ℂ)
    (hε : ∀ i, Tendsto (ε i) F (𝓝[>] (0 : ℝ))) (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun x => V x * ∏ i,
      ((ε i x : ℂ) * Complex.I) *
        scalarSpectralResolvent (μ i) ((m i : ℂ) + (ε i x : ℂ) * Complex.I))
      F (𝓝 (v * ∏ i, ((μ i).real {m i} : ℂ))) := by
  refine hV.mul (tendsto_finsetProd Finset.univ ?_)
  intro i hi
  exact (scalar_spectral_imaginary_atom (μ i) (m i)).comp (hε i)

/-- With no external legs, the joint product is the empty product. -/
theorem joint_scalar_spectral_amputation_empty {X : Type*} (F : Filter X) (V : X → ℂ) (v : ℂ)
    (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun x => V x * ∏ i : Fin 0, (1 : ℂ)) F (𝓝 (v * ∏ i : Fin 0, (1 : ℂ))) := by
  simpa using hV

end Coelestis.QuantumFieldTheory
