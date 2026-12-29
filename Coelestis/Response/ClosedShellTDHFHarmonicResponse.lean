import Coelestis.Response.ClosedShellTDHFLinearization
import Coelestis.Response.RPACasidaPoleExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# RS-09 · Monochromatic forcing of the linearized closed-shell TDHF equation

The time-domain equation can be written for any real virtual–occupied
drive. A real symmetric one-body perturbation realizes that drive as a
Hermitian cosine potential in the closed-shell commutator. Away from the Casida spectrum the
linearized equation has a single-frequency real tangent, with uniquely
determined cosine and sine amplitudes at nonzero real frequency. The
in-phase directional response is the weighted Casida resolvent.

The proof evaluates the actual perturbation commutator at the occupied
reference and uses the unique driven RPA amplitudes. Differentiating the
sinusoidal profiles proves the time-domain equations. Evaluating those
equations at zero and at a quarter period identifies both phase pairs.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix MatrixOrder

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The Hermitian one-body perturbation with sign convention −V cos(ωt). -/
noncomputable def closedShellTDHFCosinePerturbation
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℂ :=
  Matrix.of fun p q => (-(Real.cos (ω * t) * V p q) : ℝ)

/-- A real occupied–virtual profile with one cosine and one sine component. -/
noncomputable def closedShellTDHFHarmonicProfile
    (ω : ℝ) (c s : v × o → ℝ) (t : ℝ) : v × o → ℝ :=
  Real.cos (ω * t) • c + Real.sin (ω * t) • s

/-- The linearized time-domain equation for the real and imaginary parts of
the occupied–virtual tangent, with the one-body cosine force. -/
def IsClosedShellTDHFForcedResponse
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω : ℝ) (x y : ℝ → v × o → ℝ) : Prop :=
  let A := closedShellTDHFBlockA ε g
  let B := closedShellTDHFBlockB g
  ∀ (t : ℝ) (i : v × o),
    HasDerivAt (fun u => x u i) (((A - B) *ᵥ y t) i) t ∧
    HasDerivAt (fun u => y u i)
      (-((A + B) *ᵥ x t) i + Real.cos (ω * t) * voBlock V i) t

/-- The actual perturbation commutator is the pure imaginary cosine force
in virtual–occupied coordinates. -/
theorem closedShellTDHF_cosine_force_vo
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω t : ℝ) (hV : V.IsSymm) :
    let W := closedShellTDHFCosinePerturbation V ω t
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    W.IsHermitian ∧ ∀ a i, ((-Complex.I) • (W * P - P * W)) (Sum.inr a) (Sum.inl i) =
      Complex.mk 0 (Real.cos (ω * t) * voBlock V (a, i)) := by
  dsimp only
  let W := closedShellTDHFCosinePerturbation V ω t
  let P : Matrix (o ⊕ v) (o ⊕ v) ℂ := fromBlocks 1 0 0 0
  change W.IsHermitian ∧ ∀ a i, ((-Complex.I) • (W * P - P * W)) (Sum.inr a) (Sum.inl i) =
    Complex.mk 0 (Real.cos (ω * t) * voBlock V (a, i))
  constructor
  · ext p q
    simp only [W, closedShellTDHFCosinePerturbation, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, hV.apply p q]
  · intro a i
    have hW : (W * P) (Sum.inr a) (Sum.inl i) = W (Sum.inr a) (Sum.inl i) := by
      simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hP : (P * W) (Sum.inr a) (Sum.inl i) = 0 := by
      simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hP, hW, sub_zero]
    change (-Complex.I) * ((-(Real.cos (ω * t) * V (Sum.inr a) (Sum.inl i)) : ℝ) : ℂ) = _
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, voBlock] <;> ring

private lemma harmonic_profile_hasDerivAt
    (ω : ℝ) (c s : v × o → ℝ) (t : ℝ) (i : v × o) :
    HasDerivAt (fun u => closedShellTDHFHarmonicProfile ω c s u i)
      ((-Real.sin (ω * t) * ω) * c i + (Real.cos (ω * t) * ω) * s i) t := by
  have hLin := (hasDerivAt_id t).const_mul ω
  have hLin' : HasDerivAt (fun u => ω * u) ω t := by simpa [id_eq, mul_comm] using hLin
  have hCos := (Real.hasDerivAt_cos (ω * t)).comp t hLin'
  have hSin := (Real.hasDerivAt_sin (ω * t)).comp t hLin'
  simpa only [closedShellTDHFHarmonicProfile, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply] using
    (hCos.mul_const (c i)).fun_add (hSin.mul_const (s i))

/-- Off resonance the linearized closed-shell field has a time-harmonic
solution with unique single-frequency coefficients and the Casida response. -/
theorem closedShellTDHF_exists_unique_harmonic_response
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω : ℝ) (hV : V.IsSymm) (hω : ω ≠ 0)
    (hS : (closedShellTDHFBlockA ε g - closedShellTDHFBlockB g).PosDef)
    (hOff : IsUnit (QM.ManyBody.casidaMatrix (closedShellTDHFBlockA ε g) (closedShellTDHFBlockB g) -
      ω ^ 2 • (1 : Matrix (v × o) (v × o) ℝ))) :
    ∃ s d : v × o → ℝ,
      IsClosedShellTDHFForcedResponse ε g V ω
        (closedShellTDHFHarmonicProfile ω s 0) (closedShellTDHFHarmonicProfile ω 0 (-d)) ∧
      (∀ xc xs yc ys : v × o → ℝ,
        IsClosedShellTDHFForcedResponse ε g V ω
          (closedShellTDHFHarmonicProfile ω xc xs) (closedShellTDHFHarmonicProfile ω yc ys) →
        xc = s ∧ xs = 0 ∧ yc = 0 ∧ ys = -d) ∧
      (∀ t, 4 * (voBlock V ⬝ᵥ closedShellTDHFHarmonicProfile ω s 0 t) =
        Real.cos (ω * t) * rpaCasidaSpectralResponse
          (closedShellTDHFBlockA ε g) (closedShellTDHFBlockB g) (voBlock V) (ω ^ 2)) ∧
      ∀ t : ℝ,
        let W := closedShellTDHFCosinePerturbation V ω t
        let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
        W.IsHermitian ∧ ∀ a i, ((-Complex.I) • (W * P - P * W)) (Sum.inr a) (Sum.inl i) =
          Complex.mk 0 (Real.cos (ω * t) * voBlock V (a, i)) := by
  let A := closedShellTDHFBlockA ε g
  let B := closedShellTDHFBlockB g
  let P := A + B
  let S := A - B
  let b := voBlock V
  let J := CFC.sqrt S
  let K := QM.ManyBody.casidaMatrix A B - ω ^ 2 • (1 : Matrix (v × o) (v × o) ℝ)
  let s := J *ᵥ (K⁻¹ *ᵥ (J *ᵥ b))
  let d := ω • (S⁻¹ *ᵥ s)
  obtain ⟨hFirst, hSecond, hUnique, hWeighted⟩ := rpaDriven_casida_response A B b ω hS hOff
  change P *ᵥ s - ω • d = b at hFirst
  change S *ᵥ d - ω • s = 0 at hSecond
  have hSecondEq : S *ᵥ d = ω • s := sub_eq_zero.mp hSecond
  have hFirstAt (i : v × o) : (P *ᵥ s) i = b i + ω * d i := by
    have h := congrFun hFirst i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  refine ⟨s, d, ?_, ?_, ?_, fun t => closedShellTDHF_cosine_force_vo V ω t hV⟩
  · intro t i
    constructor
    · refine (harmonic_profile_hasDerivAt ω s 0 t i).congr_deriv ?_
      change _ = (S *ᵥ closedShellTDHFHarmonicProfile ω 0 (-d) t) i
      simp only [closedShellTDHFHarmonicProfile, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, Matrix.mulVec_neg, hSecondEq, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, add_zero]
      ring
    · refine (harmonic_profile_hasDerivAt ω 0 (-d) t i).congr_deriv ?_
      change _ = -(P *ᵥ closedShellTDHFHarmonicProfile ω s 0 t) i + Real.cos (ω * t) * b i
      simp only [closedShellTDHFHarmonicProfile, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        hFirstAt, mul_zero, add_zero]
      ring
  · intro xc xs yc ys hResponse
    have hQuarterAngle : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by
      field_simp [hω] <;> ring
    have hxZero (i : v × o) : ω * xs i = (S *ᵥ yc) i := by
      have h := (harmonic_profile_hasDerivAt ω xc xs 0 i).unique (hResponse 0 i).1
      change _ = (S *ᵥ closedShellTDHFHarmonicProfile ω yc ys 0) i at h
      simpa [closedShellTDHFHarmonicProfile] using h
    have hyZero (i : v × o) : ω * ys i = -(P *ᵥ xc) i + b i := by
      have h := (harmonic_profile_hasDerivAt ω yc ys 0 i).unique (hResponse 0 i).2
      change _ = -(P *ᵥ closedShellTDHFHarmonicProfile ω xc xs 0) i + Real.cos (ω * 0) * b i at h
      simpa [closedShellTDHFHarmonicProfile] using h
    have hxQuarter (i : v × o) : -(ω * xc i) = (S *ᵥ ys) i := by
      let t := Real.pi / (2 * ω)
      have h := (harmonic_profile_hasDerivAt ω xc xs t i).unique (hResponse t i).1
      change _ = (S *ᵥ closedShellTDHFHarmonicProfile ω yc ys t) i at h
      simpa [t, hQuarterAngle, closedShellTDHFHarmonicProfile] using h
    have hyQuarter (i : v × o) : -(ω * yc i) = -(P *ᵥ xs) i := by
      let t := Real.pi / (2 * ω)
      have h := (harmonic_profile_hasDerivAt ω yc ys t i).unique (hResponse t i).2
      change _ = -(P *ᵥ closedShellTDHFHarmonicProfile ω xc xs t) i + Real.cos (ω * t) * b i at h
      simpa [t, hQuarterAngle, closedShellTDHFHarmonicProfile] using h
    have hC1 : P *ᵥ xc - ω • (-ys) = b := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linarith [hyZero i]
    have hC2 : S *ᵥ (-ys) - ω • xc = 0 := by
      funext i
      simp only [Matrix.mulVec_neg, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul]
      linarith [hxQuarter i]
    obtain ⟨hxc, hys⟩ := hUnique xc (-ys) hC1 hC2
    have hS1 : P *ᵥ xs - ω • yc = 0 := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linarith [hyQuarter i]
    have hS2 : S *ᵥ yc - ω • xs = 0 := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linarith [hxZero i]
    obtain ⟨_, _, hUniqueZero, _⟩ := rpaDriven_casida_response A B (0 : v × o → ℝ) ω hS hOff
    obtain ⟨hxs, hyc⟩ := hUniqueZero xs yc hS1 hS2
    refine ⟨hxc, ?_, ?_, ?_⟩
    · simpa using hxs
    · simpa using hyc
    · change -ys = d at hys
      simpa only [neg_neg] using congrArg Neg.neg hys
  · intro t
    change 4 * (b ⬝ᵥ closedShellTDHFHarmonicProfile ω s 0 t) =
      Real.cos (ω * t) * rpaCasidaSpectralResponse A B b (ω ^ 2)
    have hResponse : 4 * (b ⬝ᵥ s) = rpaCasidaSpectralResponse A B b (ω ^ 2) := hWeighted
    rw [← hResponse]
    simp only [closedShellTDHFHarmonicProfile, smul_zero, add_zero, dotProduct_smul, smul_eq_mul]
    ring

end Coelestis.Response
