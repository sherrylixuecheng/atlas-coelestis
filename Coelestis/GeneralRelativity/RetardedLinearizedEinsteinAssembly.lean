import Coelestis.Electromagnetism.RetardedPastCompactMaxwellAssembly
import Coelestis.GeneralRelativity.LinearizedEinsteinLorenzWaveAssembly

/-!
# GR-09 · Native retarded linearized Einstein perturbation

On four-dimensional flat spacetime with light speed one and the implemented
Minkowski signature `(+,-,-,-)`, an ordinary symmetric conserved stress
tensor with smooth components and past-compact support has a smooth retarded
metric perturbation in vendor Lorenz gauge. The source is the covariant
stress itself. The trace-reversed metric solves `□h̄ = −16πG T`, so the
actual vendor linearized Einstein tensor is `8πG T`.

Construct raised trace-reversed columns with the verified retarded scalar
waves and their Lorenz divergence identity. Uniqueness gives symmetry, and
trace reversal converts the native covariant wave field into the actual
metric perturbation. Uniqueness is within smooth Lorenz-gauge perturbations
with past-compact trace-reversed components. The spatial Green-kernel
representation and radiation flux remain separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
  GeneralRelativity.Metrics.Conformal
open Electromagnetism Minkowski KleinGordon.Spacetime GreenOperator WaveEquation
  SpaceTime minkowskiMatrix TensorSpecies Tensor realLorentzTensor
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- The covariant stress component in the native Lorentz tensor basis. -/
noncomputable def linearizedStressComponent (T : SpaceTime 3 → ℝT[3, .down, .down])
    (i j : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) : ℝ :=
  (Tensor.basis _).repr (T x) ![i, j]

local notation "I" => Fin 1 ⊕ Fin 3
local notation "X" => SpaceTime 3

private lemma native_wave_diagonal (f : X → ℝ) :
    minkowskiDalembertian f = ∑ k : I, (η k k : ℝ) • ∂_ k (∂_ k f) := by
  funext x
  rw [minkowskiDalembertian_def]
  simp_rw [ginvComp_minkowski]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    simp [minkowskiMatrix.off_diag_zero hji.symm]
  · simp

private lemma native_wave_of_smooth (u : smoothFields 3 ℝ) :
    minkowskiDalembertian (u : X → ℝ) = (smoothWaveOperator u : X → ℝ) := by
  rw [native_wave_diagonal, smoothWaveOperator_coe]

private lemma native_wave_scale (a : ℝ) (f : X → ℝ) (hf : ContDiff ℝ ∞ f) :
    minkowskiDalembertian (fun x => a * f x) = fun x => a * minkowskiDalembertian f x := by
  let u : smoothFields 3 ℝ := ⟨f, hf⟩
  change minkowskiDalembertian ((a • u : smoothFields 3 ℝ) : X → ℝ) = _
  rw [native_wave_of_smooth, map_smul, Submodule.coe_smul, ← native_wave_of_smooth]
  rfl

private lemma native_wave_pastCompact_unique (f g : X → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfPast : (causalRelation 3).IsPastCompact (tsupport f))
    (hgPast : (causalRelation 3).IsPastCompact (tsupport g))
    (hWave : minkowskiDalembertian f = minkowskiDalembertian g) : f = g := by
  let u : smoothFields 3 ℝ := ⟨f, hf⟩
  let v : smoothFields 3 ℝ := ⟨g, hg⟩
  let P := equation (d := 3) (V := ℝ) 0
  have hSame : smoothWaveOperator u = smoothWaveOperator v := by
    apply Subtype.ext
    rw [← native_wave_of_smooth, ← native_wave_of_smooth]
    exact hWave
  have h := (Minkowski.smoothPastLocalization P).pastCompact_unique
    (realRetardedGreenOperator (d := 3) 0) (u := u) (v := v) hfPast hgPast (by
      change KleinGordon.Spacetime.operator 0 u = KleinGordon.Spacetime.operator 0 v
      simpa [KleinGordon.Spacetime.operator] using hSame)
  exact congrArg (fun w : smoothFields 3 ℝ => (w : X → ℝ)) h

private lemma native_diag_square (i : I) : η i i * η i i = 1 := by
  cases i with
  | inl k =>
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp
  | inr k => simp

private lemma component_derivative_scale (i : I) (a : ℝ) (f : X → ℝ)
    (hf : Differentiable ℝ f) (x : X) :
    ∂_ i (fun y => a * f y) x = a * ∂_ i f x := by
  rw [SpaceTime.deriv_eq, fderiv_const_mul (hf x)]
  rfl

private lemma smooth_traceReverse_components (P : MetricPerturbation 3)
    (hP : ∀ i j, ContDiff ℝ ∞ (fun x => P.hComp x i j)) (i j : I) :
    ContDiff ℝ ∞ (fun x => P.traceReversed.hComp x i j) := by
  have hTrace : ContDiff ℝ ∞ (perturbationTrace P) := by
    rw [show perturbationTrace P =
      (fun x => ∑ i : I, ∑ j : I, η i j * P.hComp x i j) from by
      funext x
      simp only [perturbationTrace_def, ginvComp_minkowski]]
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => contDiff_const.mul (hP a b)
  simp_rw [MetricPerturbation.hComp_traceReversed, gComp_minkowski]
  exact (hP i j).sub (contDiff_const.mul hTrace)

private lemma native_metric_ext_components (P Q : MetricPerturbation 3)
    (h : ∀ i j x, P.hComp x i j = Q.hComp x i j) : P = Q := by
  apply MetricPerturbation.ext
  intro x
  apply (Tensor.basis _).repr.injective
  ext b
  have hb : ![b 0, b 1] = b := by
    funext k
    fin_cases k <;> rfl
  simpa only [MetricPerturbation.hComp, hb] using h (b 0) (b 1) x

private lemma retarded_einstein_columns (c : ℝ) (T : X → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0) :
    ∃ b : I → I → X → ℝ,
      (∀ i j, ContDiff ℝ ∞ (b i j)) ∧
      (∀ i j, tsupport (b i j) ⊆ (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ i j, minkowskiDalembertian (b i j) = fun x => c * linearizedStressComponent T i j x) ∧
      (∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (b i j) x = 0) := by
  let toCurrent (j : I) (t : ℝT[3, .down, .down]) : Lorentz.Vector 3 :=
    ⟨fun i => c * η i i * (Tensor.basis _).repr t ![i, j]⟩
  let J (j : I) : LorentzCurrentDensity 3 := toCurrent j ∘ T
  have hJSmooth (j : I) : ContDiff ℝ ∞ (J j) := by
    apply (Lorentz.Vector.contDiff_apply _).1
    intro i
    exact contDiff_const.mul (hSmooth i j)
  have hJSupport (j : I) : tsupport (J j) ⊆ tsupport T := by
    refine tsupport_comp_subset (g := toCurrent j) ?_ T
    ext i
    simp [toCurrent, Lorentz.Vector.zero_apply]
  have hJPast (j : I) : (causalRelation 3).IsPastCompact (tsupport (J j)) :=
    CausalRelation.IsPastCompact.mono _ hPast (isClosed_tsupport _) (hJSupport j)
  have hJDiv (j : I) (x : X) : ∑ i, ∂_ i (fun y => J j y i) x = 0 := by
    have hTerm (i : I) : ∂_ i (fun y => J j y i) x =
        c * ((η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x) := by
      change ∂_ i (fun y => (c * η i i) * linearizedStressComponent T i j y) x = _
      rw [component_derivative_scale i _ _ ((hSmooth i j).differentiable (by simp))]
      ring
    simp only [hTerm, ← Finset.mul_sum, hConserved, mul_zero]
  have hRet (j : I) := Coelestis.Electromagnetism.retarded_pastCompact_maxwell (J j) (hJSmooth j) (hJPast j) (hJDiv j)
  choose A hA hAWave hASupport hALorenz _ using hRet
  let b (i j : I) (x : X) := (η i i : ℝ) * A j x i
  have hASmooth (i j : I) : ContDiff ℝ ∞ (fun x => A j x i) :=
    (Lorentz.Vector.coordCLM i).contDiff.comp (hA j)
  refine ⟨b, fun i j => contDiff_const.mul (hASmooth i j), ?_, ?_, ?_⟩
  · intro i j
    exact (tsupport_smul_subset_right (fun _ => (η i i : ℝ)) (fun x => A j x i)).trans
      ((hASupport j i).trans ((causalRelation 3).causalFuture_mono (hJSupport j)))
  · intro i j
    have hAForm : minkowskiDalembertian (fun x => A j x i) = fun x => J j x i :=
      (native_wave_diagonal _).trans (hAWave j i)
    change minkowskiDalembertian (fun x => η i i * A j x i) = _
    rw [native_wave_scale _ _ (hASmooth i j), hAForm]
    funext x
    change η i i * ((c * η i i) * linearizedStressComponent T i j x) =
      c * linearizedStressComponent T i j x
    calc
      _ = (η i i * η i i) * (c * linearizedStressComponent T i j x) := by ring
      _ = _ := by rw [native_diag_square i, one_mul]
  · intro j x
    have hTerm (i : I) : η i i * ∂_ i (b i j) x = ∂_ i (fun y => A j y i) x := by
      change η i i * ∂_ i (fun y => η i i * A j y i) x = _
      rw [component_derivative_scale i _ _ ((hASmooth i j).differentiable (by simp)), ← mul_assoc,
        native_diag_square i, one_mul]
    simpa only [hTerm] using hALorenz j x

/-- A smooth, past-compact, symmetric conserved stress sources a unique
smooth retarded native linearized Einstein perturbation in Lorenz gauge. -/
theorem retarded_linearizedEinstein_exists_unique
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun x => P.hComp x i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => P.traceReversed.hComp x i j)) ∧
      (∀ i j, tsupport (fun x => P.traceReversed.hComp x i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ x j, IsLorenzGauge P x j) ∧
      (∀ x i j, minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x =
        (-16 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      (∀ x i j, linearizedEinstein P x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      ∀ Q : MetricPerturbation 3,
        (∀ i j, ContDiff ℝ ∞ (fun x => Q.traceReversed.hComp x i j)) →
        (∀ i j, (causalRelation 3).IsPastCompact (tsupport (fun x => Q.traceReversed.hComp x i j))) →
        (∀ x j, IsLorenzGauge Q x j) →
        (∀ x i j, linearizedEinstein Q x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) →
        Q = P := by
  let c := -16 * Real.pi * G
  obtain ⟨b, hbSmooth, hbSupport, hbWave, hbDiv⟩ := retarded_einstein_columns c T hSmooth hPast hConserved
  have hbPast (i j : I) : (causalRelation 3).IsPastCompact (tsupport (b i j)) :=
    CausalRelation.IsPastCompact.mono _
      (CausalRelation.IsPastCompact.causalFuture _ (hasCompactCausalDiamonds 3) hPast)
      (isClosed_tsupport _) (hbSupport i j)
  have hbSymm (i j : I) : b i j = b j i := by
    apply native_wave_pastCompact_unique _ _ (hbSmooth i j) (hbSmooth j i) (hbPast i j) (hbPast j i)
    rw [hbWave, hbWave]
    funext x
    rw [hSymm]
  let B : MetricPerturbation 3 :=
    ⟨fun x => covTensorOfComp (fun i j => b i j x),
      fun x => covTensorOfComp_symm _ (fun i j => congrFun (hbSymm i j) x)⟩
  have hBComp (i j : I) : (fun x => B.hComp x i j) = b i j := by
    funext x
    simp [B, MetricPerturbation.hComp]
  have hBSmooth (i j : I) : ContDiff ℝ ∞ (fun x => B.hComp x i j) := by
    rw [hBComp]
    exact hbSmooth i j
  let P := B.traceReversed
  have hPTrace : P.traceReversed = B := B.traceReversed_involutive
  have hP : ∀ i j, ContDiff ℝ ∞ (fun x => P.hComp x i j) :=
    smooth_traceReverse_components B hBSmooth
  have hPGauge (x : X) (j : I) : IsLorenzGauge P x j := by
    simp only [IsLorenzGauge, lorenzDivergence_def, hPTrace, hBComp, ginvComp_minkowski]
    have hDiag (i : I) : (∑ k : I, η i k * ∂_ k (b i j) x) = η i i * ∂_ i (b i j) x := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        simp [minkowskiMatrix.off_diag_zero hki.symm]
      · simp
    simp only [hDiag, hbDiv]
  have hPWave (x : X) (i j : I) :
      minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x =
        (-16 * Real.pi * G) * linearizedStressComponent T i j x := by
    rw [hPTrace, hBComp, hbWave]
  have hCurvature (x : X) (i j : I) :
      linearizedEinstein P x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x := by
    rw [linearized_einstein_lorenz_wave P (fun μ ν => (hP μ ν).of_le (by simp)) hPGauge,
      hPWave]
    ring
  refine ⟨P, hP, ?_, ?_, hPGauge, hPWave, hCurvature, ?_⟩
  · rw [hPTrace]
    exact hBSmooth
  · rw [hPTrace]
    simpa only [hBComp] using hbSupport
  · intro Q hQBar hQPast hQGauge hQCurvature
    have hQ (i j : I) : ContDiff ℝ 2 (fun x => Q.hComp x i j) := by
      have h := smooth_traceReverse_components Q.traceReversed hQBar i j
      rw [MetricPerturbation.traceReversed_involutive] at h
      exact h.of_le (by simp)
    have hQWave (i j : I) :
        minkowskiDalembertian (fun x => Q.traceReversed.hComp x i j) = fun x =>
          c * linearizedStressComponent T i j x := by
      funext x
      have h := linearized_einstein_lorenz_wave Q hQ hQGauge x i j
      rw [hQCurvature] at h
      dsimp [c]
      linear_combination 2 * h
    have hEq (i j : I) : (fun x => Q.traceReversed.hComp x i j) = b i j :=
      native_wave_pastCompact_unique _ _ (hQBar i j) (hbSmooth i j) (hQPast i j) (hbPast i j)
        ((hQWave i j).trans (hbWave i j).symm)
    have hBar : Q.traceReversed = B := native_metric_ext_components _ _ (fun i j x =>
      congrFun ((hEq i j).trans (hBComp i j).symm) x)
    calc
      Q = Q.traceReversed.traceReversed := Q.traceReversed_involutive.symm
      _ = P := congrArg MetricPerturbation.traceReversed hBar

end Coelestis.GeneralRelativity
