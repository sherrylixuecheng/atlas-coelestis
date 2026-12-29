import Coelestis.CondensedMatter.TKNNSingleBandEdgePhases

/-!
# CD-12 · A nonzero Berry flux with an explicit smooth square gauge

Interpolate the unnormalized vector between the first basis vector on the
left and that vector times exp(i y) on the right. A second component is
nonzero at every interior interpolation parameter, so normalization is smooth.
The top and bottom vectors agree. The signed flux is −2π.
-/

set_option autoImplicit false

open Coelestis.CondensedMatter BerryGeometry

namespace CoelestisTest.CondensedMatter

local notation "P₂" => ℝ × ℝ
local notation "τ" => (2 * Real.pi)
local notation "E" => EuclideanSpace ℂ (Fin 2)

private noncomputable def edgeVector (j : Fin 2) : E :=
  EuclideanSpace.single j 1

private noncomputable def edgeInterp (k : P₂) : ℂ := ↑(k.1 / τ)

private noncomputable def edgeRaw (k : P₂) : E :=
  ((1 - edgeInterp k) + edgeInterp k * Complex.exp ((k.2 : ℂ) * Complex.I)) • edgeVector 0 +
    (edgeInterp k * (1 - edgeInterp k)) • edgeVector 1

private theorem edge_raw_ne_zero (k : P₂) : edgeRaw k ≠ 0 := by
  intro h
  have h₂ := congrArg (fun v : E => v 1) h
  have h₁ := congrArg (fun v : E => v 0) h
  simp [edgeRaw, edgeVector] at h₂ h₁
  rcases h₂ with hZero | hOne
  · simp [hZero] at h₁
  · rw [sub_eq_zero.mp hOne |>.symm] at h₁
    simp at h₁

private theorem edge_raw_smooth : ContDiff ℝ 2 edgeRaw := by
  have hL : ContDiff ℝ 2 edgeInterp :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const _)
  have hY : ContDiff ℝ 2 (fun k : P₂ => (k.2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
  unfold edgeRaw
  exact (((contDiff_const.sub hL).add (hL.mul hY.cexp)).smul contDiff_const).add
    ((hL.mul (contDiff_const.sub hL)).smul contDiff_const)

private noncomputable def edgeFrame (k : P₂) : E :=
  (‖edgeRaw k‖⁻¹ : ℝ) • edgeRaw k

private theorem edge_frame_smooth : ContDiff ℝ 2 edgeFrame :=
  ((edge_raw_smooth.norm ℂ edge_raw_ne_zero).inv
    (fun k => norm_ne_zero_iff.mpr (edge_raw_ne_zero k))).smul edge_raw_smooth

private theorem edge_frame_norm (k : P₂) : ‖edgeFrame k‖ = 1 := by
  rw [edgeFrame, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (edge_raw_ne_zero k))]

private theorem edge_frame_right (y : ℝ) :
    edgeFrame (τ, y) = Complex.exp ((y : ℂ) * Complex.I) • edgeFrame (0, y) := by
  have ht : τ ≠ 0 := by positivity
  have hE : ‖edgeVector 0‖ = 1 := by simp [edgeVector, PiLp.norm_single]
  have hR : edgeRaw (τ, y) = Complex.exp ((y : ℂ) * Complex.I) • edgeVector 0 := by
    simp [edgeRaw, edgeInterp, ht]
  have hL : edgeRaw (0, y) = edgeVector 0 := by simp [edgeRaw, edgeInterp]
  simp [edgeFrame, hR, hL, hE, norm_smul, Complex.norm_exp_ofReal_mul_I]

private theorem edge_frame_top (x : ℝ) :
    edgeFrame (x, τ) = Complex.exp ((0 : ℝ) * Complex.I) • edgeFrame (x, 0) := by
  have hPhase : Complex.exp ((τ : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have hRaw : edgeRaw (x, τ) = edgeRaw (x, 0) := by simp [edgeRaw, edgeInterp, hPhase]
  simp [edgeFrame, hRaw]

example :
    (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, tknnFrameCurvature edgeFrame (x, y)) = -τ := by
  obtain ⟨C, hFlux, hPhase⟩ :=
    tknn_frame_flux_integer edgeFrame id (fun _ => 0) edge_frame_smooth edge_frame_norm
      contDiff_id contDiff_const edge_frame_right edge_frame_top
  rw [hFlux, ← hPhase]
  simp

private noncomputable def constantBand : PointwiseEigenbasisData (Fin 2) (Fin 1) ℂ where
  hamiltonian := 0
  hamiltonian_selfAdjoint := IsSelfAdjoint.zero _
  eigenbasis := OrthonormalBasis.singleton (Fin 1) ℂ
  energy := fun _ => 0
  hamiltonian_eigenvector := by simp
  hamiltonianDerivative := fun _ => 0
  eigenvectorDerivative := fun _ _ => 0
  energyDerivative := fun _ _ => 0
  differentiatedEigenpair := by simp
  differentiatedOrthonormality := by simp

example :
    ∃ C : ℤ, occupiedChernIntegral (fun _ => constantBand) {(0 : Fin 1)} = C ∧
      kuboHallConductance 1 1 (fun _ => constantBand) {(0 : Fin 1)} =
        1 ^ 2 / (τ * 1) * C := by
  apply tknn_kuboHallConductance_integer_of_frame 1 1 (fun _ => constantBand) 0
    (fun _ _ => IsSelfAdjoint.zero _) (fun _ m hm => (hm (Subsingleton.elim m 0)).elim)
    (fun _ => constantBand.eigenbasis 0) (fun _ => 0) (fun _ => 0)
    contDiff_const (fun _ => rfl)
  · intro k
    simp [constantBand]
  · intro k
    simp [constantBand]
  · exact contDiff_const
  · exact contDiff_const
  · simp
  · simp

end CoelestisTest.CondensedMatter
