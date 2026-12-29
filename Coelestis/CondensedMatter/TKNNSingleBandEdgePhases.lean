import Coelestis.CondensedMatter.TKNNKuboChern
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CD-12 · Single-band TKNN quantization with opposite-edge phases

A normalized C² eigenvector on the Brillouin-zone square has opposite edges
identified by phases exp(i α(y)) and exp(i β(x)). The Berry curvature uses
the orientation (x, y) and convention A = −Im ⟨φ, dφ⟩. The flux is the
endpoint change of β minus that of α. The two paths to the upper-right
corner give the same vector, placing the flux in 2πℤ. For a single isolated
filled band whose pointwise eigenvector derivatives agree with this gauge,
the finite-band interband Kubo formula then gives the Hall conductance in
units of e²/h. The theorem takes the square gauge and real phase lifts as
data. Construction of these data from a gapped projector and derivation of
the interband Kubo formula from time-dependent response remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set BerryGeometry

namespace Coelestis.CondensedMatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Berry curvature of a normalized eigenvector in the positively oriented momentum axes. -/
noncomputable def tknnFrameCurvature (φ : ℝ × ℝ → H) (k : ℝ × ℝ) : ℝ :=
  -2 * (inner ℂ (fderiv ℝ φ k (1, 0)) (fderiv ℝ φ k (0, 1))).im

local notation "P₂" => ℝ × ℝ
local notation "τ" => (2 * Real.pi)

private theorem tknn_axes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P₂ → E) (k : P₂) (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun x => f (x, k.2)) (fderiv ℝ f k (1, 0)) k.1 ∧
    HasDerivAt (fun y => f (k.1, y)) (fderiv ℝ f k (0, 1)) k.2 :=
  ⟨hf.hasFDerivAt.comp_hasDerivAt k.1
      ((hasDerivAt_id' k.1).prodMk (hasDerivAt_const k.1 k.2)),
    hf.hasFDerivAt.comp_hasDerivAt k.2
      ((hasDerivAt_const k.2 k.1).prodMk (hasDerivAt_id' k.2))⟩

private theorem tknn_partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P₂ → E) (hSmooth : ContDiff ℝ 2 f) (v : P₂) :
    ContDiff ℝ 1 (fun k => fderiv ℝ f k v) :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.comp (hSmooth.fderiv_right (by norm_num))

private theorem tknn_mixed_partial (φ : P₂ → H) (hSmooth : ContDiff ℝ 2 φ)
    (k v w : P₂) :
    fderiv ℝ (fun k => fderiv ℝ φ k w) k v =
      fderiv ℝ (fun k => fderiv ℝ φ k v) k w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) k :=
    (hSmooth.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt (by norm_num)
  have h (a b : P₂) :
      fderiv ℝ (fun k => fderiv ℝ φ k b) k a = fderiv ℝ (fderiv ℝ φ) k a b :=
    congrArg (fun D : P₂ →L[ℝ] H => D a)
      (((ContinuousLinearMap.apply ℝ H b).hasFDerivAt.comp k hd.hasFDerivAt).fderiv)
  rw [h, h]
  exact (hSmooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private noncomputable def tknnConnection (φ : P₂ → H) (v k : P₂) : ℝ :=
  -(inner ℂ (φ k) (fderiv ℝ φ k v)).im

private theorem tknn_connection_smooth (φ : P₂ → H) (hSmooth : ContDiff ℝ 2 φ) (v : P₂) :
    ContDiff ℝ 1 (tknnConnection φ v) :=
  (Complex.imCLM.contDiff.comp ((hSmooth.of_le (by norm_num)).inner ℂ
    (tknn_partial_smooth φ hSmooth v))).neg

private theorem tknn_curl (φ : P₂ → H) (hSmooth : ContDiff ℝ 2 φ) (k : P₂) :
    fderiv ℝ (tknnConnection φ (0, 1)) k (1, 0) -
      fderiv ℝ (tknnConnection φ (1, 0)) k (0, 1) = tknnFrameCurvature φ k := by
  have hφ := tknn_axes φ k (hSmooth.contDiffAt.differentiableAt (by norm_num))
  have hx := tknn_axes (fun k => fderiv ℝ φ k (1, 0)) k
    ((tknn_partial_smooth φ hSmooth (1, 0)).contDiffAt.differentiableAt (by norm_num))
  have hy := tknn_axes (fun k => fderiv ℝ φ k (0, 1)) k
    ((tknn_partial_smooth φ hSmooth (0, 1)).contDiffAt.differentiableAt (by norm_num))
  have h₁ := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt k.1 (hφ.1.inner ℂ hy.1)).neg
  have h₂ := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt k.2 (hφ.2.inner ℂ hx.2)).neg
  have hA := tknn_axes (tknnConnection φ (0, 1)) k
    ((tknn_connection_smooth φ hSmooth (0, 1)).contDiffAt.differentiableAt (by norm_num))
  have hB := tknn_axes (tknnConnection φ (1, 0)) k
    ((tknn_connection_smooth φ hSmooth (1, 0)).contDiffAt.differentiableAt (by norm_num))
  rw [hA.1.unique h₁, hB.2.unique h₂, tknn_mixed_partial φ hSmooth k (1, 0) (0, 1)]
  simp only [Complex.imCLM_apply, Complex.add_im, tknnFrameCurvature]
  have him : (inner ℂ (fderiv ℝ φ k (0, 1)) (fderiv ℝ φ k (1, 0))).im =
      -(inner ℂ (fderiv ℝ φ k (1, 0)) (fderiv ℝ φ k (0, 1))).im :=
    inner_im_symm (𝕜 := ℂ) (fderiv ℝ φ k (0, 1)) (fderiv ℝ φ k (1, 0))
  rw [Prod.mk.eta, him]
  ring

private theorem tknn_edge_connection (f g : ℝ → H) (θ : ℝ → ℝ) (t : ℝ)
    (df dg : H) (dθ : ℝ) (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t)
    (hθ : HasDerivAt θ dθ t) (hNorm : ‖f t‖ = 1)
    (hEdge : ∀ s, g s = Complex.exp ((θ s : ℂ) * Complex.I) • f s) :
    -(inner ℂ (g t) dg).im - (-(inner ℂ (f t) df).im) = -dθ := by
  let phase := Complex.exp ((θ t : ℂ) * Complex.I)
  let q : ℂ := (dθ : ℂ) * Complex.I
  have hPhase := (hθ.ofReal_comp.mul_const Complex.I).cexp
  have hEdge' : dg = (phase * q) • f t + phase • df := by
    have hEq : (fun s => Complex.exp ((θ s : ℂ) * Complex.I)) • f = g :=
      funext fun s => (hEdge s).symm
    have hd := hPhase.smul hf
    rw [hEq] at hd
    simpa only [add_comm] using hg.unique hd
  have hSelf : inner ℂ (f t) (f t) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hNorm]
    norm_num
  have hUnit : starRingEnd ℂ phase * phase = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [phase, Complex.norm_exp_ofReal_mul_I]
  have hI : inner ℂ (g t) dg = inner ℂ (f t) df + q := by
    rw [hEdge t, hEdge']
    change inner ℂ (phase • f t) ((phase * q) • f t + phase • df) = _
    simp only [inner_add_right, inner_smul_left, inner_smul_right, hSelf, mul_one]
    calc
      _ = (starRingEnd ℂ phase * phase) * (inner ℂ (f t) df + q) := by ring
      _ = _ := by rw [hUnit, one_mul]
  rw [hI, Complex.add_im]
  simp [q, Complex.mul_im]

private theorem tknn_boundary_integral (A B : P₂ → ℝ)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) :
    (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ,
      (fderiv ℝ B (x, y) (1, 0) - fderiv ℝ A (x, y) (0, 1))) =
    (∫ y in (0 : ℝ)..τ, (B (τ, y) - B (0, y))) -
      (∫ x in (0 : ℝ)..τ, (A (x, τ) - A (x, 0))) := by
  let D₁ (k : P₂) := fderiv ℝ B k (1, 0)
  let D₂ (k : P₂) := fderiv ℝ A k (0, 1)
  have hT : 0 ≤ τ := by positivity
  have h₁ : Continuous D₁ :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hB.fderiv_right (m := 0) (by norm_num)).continuous
  have h₂ : Continuous D₂ :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
      (hA.fderiv_right (m := 0) (by norm_num)).continuous
  have hprod (D : P₂ → ℝ) (h : Continuous D) :
      Integrable D ((volume.restrict (Ioc 0 τ)).prod (volume.restrict (Ioc 0 τ))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have houter (D : P₂ → ℝ) (h : Continuous D) :
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..τ, D (x, y)) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    simp only [intervalIntegral.integral_of_le hT]
    exact (hprod D h).integral_prod_left
  have hSwap :
      (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, D₁ (x, y)) =
        ∫ y in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..τ, D₁ (x, y) := by
    simp only [intervalIntegral.integral_of_le hT]
    exact integral_integral_swap (hprod D₁ h₁)
  have hRight (y : ℝ) :
      (∫ x in (0 : ℝ)..τ, D₁ (x, y)) = B (τ, y) - B (0, y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => B (x, y))
      (fun x _ => (tknn_axes B (x, y) (hB.differentiable (by norm_num) _)).1)
      ((h₁.comp (by fun_prop : Continuous (fun x : ℝ => (x, y)))).intervalIntegrable _ _)
  have hTop (x : ℝ) :
      (∫ y in (0 : ℝ)..τ, D₂ (x, y)) = A (x, τ) - A (x, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => A (x, y))
      (fun y _ => (tknn_axes A (x, y) (hA.differentiable (by norm_num) _)).2)
      ((h₂.comp (by fun_prop : Continuous (fun y : ℝ => (x, y)))).intervalIntegrable _ _)
  change (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, (D₁ (x, y) - D₂ (x, y))) = _
  have hSplit (x : ℝ) :
      (∫ y in (0 : ℝ)..τ, (D₁ (x, y) - D₂ (x, y))) =
        (∫ y in (0 : ℝ)..τ, D₁ (x, y)) - (∫ y in (0 : ℝ)..τ, D₂ (x, y)) :=
    intervalIntegral.integral_sub
      ((h₁.comp (by fun_prop : Continuous (fun y : ℝ => (x, y)))).intervalIntegrable _ _)
      ((h₂.comp (by fun_prop : Continuous (fun y : ℝ => (x, y)))).intervalIntegrable _ _)
  simp only [hSplit]
  rw [intervalIntegral.integral_sub (houter D₁ h₁) (houter D₂ h₂), hSwap]
  simp only [hRight, hTop]

/-- Opposite-edge phases determine the Berry flux, which is an integer multiple of 2π. -/
theorem tknn_frame_flux_integer (φ : ℝ × ℝ → H) (α β : ℝ → ℝ)
    (hSmooth : ContDiff ℝ 2 φ) (hNorm : ∀ k, ‖φ k‖ = 1)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y : ℝ, φ (2 * Real.pi, y) = Complex.exp ((α y : ℂ) * Complex.I) • φ (0, y))
    (hTop : ∀ x : ℝ, φ (x, 2 * Real.pi) = Complex.exp ((β x : ℂ) * Complex.I) • φ (x, 0)) :
    ∃ C : ℤ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        tknnFrameCurvature φ (x, y)) = 2 * Real.pi * C ∧
      (β (2 * Real.pi) - β 0) - (α (2 * Real.pi) - α 0) = 2 * Real.pi * C := by
  let A := tknnConnection φ (1, 0)
  let B := tknnConnection φ (0, 1)
  have hDerivative (k : P₂) := tknn_axes φ k
    (hSmooth.contDiffAt.differentiableAt (by norm_num))
  have hR (y : ℝ) : B (τ, y) - B (0, y) = -deriv α y :=
    tknn_edge_connection (fun s => φ (0, s)) (fun s => φ (τ, s)) α y _ _ _
      (hDerivative (0, y)).2 (hDerivative (τ, y)).2
      ((hα.differentiable (by norm_num) y).hasDerivAt) (hNorm (0, y)) hRight
  have hT (x : ℝ) : A (x, τ) - A (x, 0) = -deriv β x :=
    tknn_edge_connection (fun s => φ (s, 0)) (fun s => φ (s, τ)) β x _ _ _
      (hDerivative (x, 0)).1 (hDerivative (x, τ)).1
      ((hβ.differentiable (by norm_num) x).hasDerivAt) (hNorm (x, 0)) hTop
  have hIntegral (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
      (∫ t in (0 : ℝ)..τ, deriv θ t) = θ τ - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hθ.differentiable (by norm_num) t).hasDerivAt)
      (hθ.continuous_deriv_one.intervalIntegrable _ _)
  have hFlux : (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ,
      tknnFrameCurvature φ (x, y)) = (β τ - β 0) - (α τ - α 0) := by
    have h := tknn_boundary_integral A B (tknn_connection_smooth φ hSmooth (1, 0))
      (tknn_connection_smooth φ hSmooth (0, 1))
    calc
      _ = (∫ y in (0 : ℝ)..τ, (B (τ, y) - B (0, y))) -
          (∫ x in (0 : ℝ)..τ, (A (x, τ) - A (x, 0))) := by
            simpa only [A, B, tknn_curl φ hSmooth] using h
      _ = _ := by
        simp only [hR, hT, intervalIntegral.integral_neg, hIntegral α hα, hIntegral β hβ]
        ring
  have hNonzero : φ (0, 0) ≠ 0 := by
    intro h
    simpa [h] using hNorm (0, 0)
  have hCorner :
      Complex.exp ((β τ : ℂ) * Complex.I + (α 0 : ℂ) * Complex.I) =
        Complex.exp ((α τ : ℂ) * Complex.I + (β 0 : ℂ) * Complex.I) := by
    apply smul_left_injective ℂ hNonzero
    dsimp only
    rw [Complex.exp_add, Complex.exp_add, ← smul_smul, ← smul_smul,
      ← hRight 0, ← hTop 0, ← hTop τ, ← hRight τ]
  obtain ⟨C, hC⟩ := Complex.exp_eq_exp_iff_exists_int.mp hCorner
  have hWinding : (β τ - β 0) - (α τ - α 0) = τ * C := by
    rw [← Complex.ofReal_ofNat] at hC
    have him := congrArg Complex.im hC
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, mul_zero, add_zero, zero_mul,
      sub_zero, mul_one] at him
    linarith
  exact ⟨C, hFlux.trans hWinding, hWinding⟩

/-- The interband Kubo formula for a single isolated filled band is quantized
when its eigenbasis data agree with a smooth square gauge with opposite-edge phases. -/
theorem tknn_kuboHallConductance_integer_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CompleteSpace H] (e hbar : ℝ)
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (n : ι)
    (hSelf : ∀ k ρ, IsSelfAdjoint ((data k).hamiltonianDerivative ρ))
    (hIsolated : ∀ k m, m ≠ n → (data k).energy m ≠ (data k).energy n)
    (φ : ℝ × ℝ → H) (α β : ℝ → ℝ)
    (hSmooth : ContDiff ℝ 2 φ)
    (hFrame : ∀ k, (data k).eigenbasis n = φ k)
    (hDx : ∀ k, (data k).eigenvectorDerivative 0 n = fderiv ℝ φ k (1, 0))
    (hDy : ∀ k, (data k).eigenvectorDerivative 1 n = fderiv ℝ φ k (0, 1))
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y : ℝ, φ (2 * Real.pi, y) = Complex.exp ((α y : ℂ) * Complex.I) • φ (0, y))
    (hTop : ∀ x : ℝ, φ (x, 2 * Real.pi) = Complex.exp ((β x : ℂ) * Complex.I) • φ (x, 0)) :
    ∃ C : ℤ, occupiedChernIntegral data {n} = C ∧
      kuboHallConductance e hbar data {n} = e ^ 2 / (2 * Real.pi * hbar) * C := by
  have hNorm (k : P₂) : ‖φ k‖ = 1 := by
    rw [← hFrame k]
    exact (data k).eigenbasis.orthonormal.norm_eq_one n
  obtain ⟨C, hFlux, _⟩ :=
    tknn_frame_flux_integer φ α β hSmooth hNorm hα hβ hRight hTop
  have hGap : ∀ k, ∀ i ∈ ({n} : Finset ι), ∀ m, m ≠ i →
      (data k).energy m ≠ (data k).energy i := by
    intro k i hi m hm
    obtain rfl := Finset.mem_singleton.mp hi
    exact hIsolated k m hm
  have hChern : occupiedChernIntegral data {n} = C := by
    have hPoint (k : P₂) : (data k).berryCurvature 0 1 n = tknnFrameCurvature φ k := by
      simp only [PointwiseEigenbasisData.berryCurvature, tknnFrameCurvature, hDx, hDy]
    unfold occupiedChernIntegral
    simp only [Finset.sum_singleton, hPoint, hFlux]
    field_simp [Real.pi_ne_zero]
  exact ⟨C, hChern, (kuboHallConductance_eq_chernIntegral e hbar data {n} hSelf hGap).trans
    (congrArg (fun c : ℝ => e ^ 2 / (2 * Real.pi * hbar) * c) hChern)⟩

end Coelestis.CondensedMatter
