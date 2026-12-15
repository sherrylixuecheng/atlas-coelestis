import PaperVerify.MLCapA
import PaperVerify.MLZerosHankel
import PaperVerify.MLCemySmall
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Imaginary zeros of `E_α`: applications (Section 7, new part)

* `ml_conj`: the Taylor coefficients are real, so `E_{α,β}(z̄) = conj E_{α,β}(z)`;
* **Proposition prop:conservative**: for `∂ₜ^α U = 𝒜U` with `𝒜ψₙ = iμₙψₙ`, the multipliers satisfy
  `|E_α(iμₙT^α)| = |E_α(-i|μₙ|T^α)|`, so the zero set, the kernel and the stability bound of
  Corollary cor:backward carry over with `λₙ` replaced by `|μₙ|`;
* **Proposition prop:oscillator**: `E_α(ωJ₀T^α) = a·Id + b·J₀`, `a + ib = E_α(iωT^α)`, and the three
  conditions (some / every solution vanishes at `T`; `α = α_k`, `ωT^α = x_k`) are equivalent;
  the explicit solution eq:oscsol.
-/

open Complex Real Set Filter Topology Matrix
open scoped ComplexConjugate

namespace PaperVerify.MLZero

open PaperVerify.Fractional PaperVerify.MLTail

/-- the Taylor coefficients are real: `E_{α,β}(z̄) = conj E_{α,β}(z)` -/
theorem ml_conj (α β : ℝ) (z : ℂ) : mittagLeffler α β (conj z) = conj (mittagLeffler α β z) := by
  rw [mittagLeffler_eq_tsum, mittagLeffler_eq_tsum, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_pow, mlCoeff, Complex.conj_ofReal]

lemma zc_eq (s : ℝ) : zc s = -(I * s) := by
  apply Complex.ext <;> simp [zc]

lemma norm_ml_conjI (α a : ℝ) : ‖mittagLeffler α 1 (I * a)‖ = ‖mittagLeffler α 1 (zc a)‖ := by
  have : (I * (a : ℂ)) = conj (zc a) := by apply Complex.ext <;> simp [zc]
  rw [this, ml_conj, Complex.norm_conj]

/-- `|E_α(iμs)| = |E_α(-i|μ|s)|` for real `μ`, `s` -/
theorem norm_ml_imag (α : ℝ) (μ s : ℝ) :
    ‖mittagLeffler α 1 (I * ((μ * s : ℝ) : ℂ))‖ = ‖mittagLeffler α 1 (zc (|μ| * s))‖ := by
  rcases le_or_gt 0 μ with h | h
  · rw [abs_of_nonneg h]; exact norm_ml_conjI α (μ * s)
  · rw [abs_of_neg h]
    have : I * ((μ * s : ℝ) : ℂ) = zc (-μ * s) := by apply Complex.ext <;> simp [zc]
    rw [this]

/-- the multiplier `E_α(iμs)` vanishes iff `E_α(-i|μ|s)` does -/
theorem ml_imag_eq_zero_iff (α : ℝ) (μ s : ℝ) :
    mittagLeffler α 1 (I * ((μ * s : ℝ) : ℂ)) = 0 ↔ Zml α (|μ| * s) := by
  unfold Zml
  rw [← norm_eq_zero, norm_ml_imag, norm_eq_zero]

/-- **Proposition prop:conservative** (stability part): for `𝒜ψₙ = iμₙψₙ`, `|μₙ| → ∞`, and a final
time with no vanishing multiplier, `inf_n |μₙ|T^α |E_α(iμₙT^α)| > 0`, i.e.
`‖U(T)‖_{H₁} ≥ C₁‖U₀‖` with `C₁ = T^{-α} ω`. -/
theorem conservative_backward {α T : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hT : 0 < T) {μ : ℕ → ℝ}
    (hμ : Tendsto (fun n => |μ n|) atTop atTop) (hμ0 : ∀ n, μ n ≠ 0)
    (hne : ∀ n, mittagLeffler α 1 (I * ((μ n * T ^ α : ℝ) : ℂ)) ≠ 0) :
    ∃ ω > 0, ∀ n, ω ≤ |μ n| * T ^ α * ‖mittagLeffler α 1 (I * ((μ n * T ^ α : ℝ) : ℂ))‖ := by
  have hTα : 0 < T ^ α := Real.rpow_pos_of_pos hT α
  have hη : Tendsto (fun n => |μ n| * T ^ α) atTop atTop := hμ.atTop_mul_const hTα
  have hpos : ∀ n, 0 < |μ n| * T ^ α := fun n => mul_pos (abs_pos.2 (hμ0 n)) hTα
  have hne' : ∀ n, mittagLeffler α 1 (⟨0, -(|μ n| * T ^ α)⟩ : ℂ) ≠ 0 := fun n h =>
    hne n ((ml_imag_eq_zero_iff α (μ n) (T ^ α)).2 h)
  obtain ⟨-, ω, hω, hb⟩ := PaperVerify.MLZeros.backward_ingredients_ML hα hα1 hη hpos hne'
  refine ⟨ω, hω, fun n => ?_⟩
  have := hb n
  rw [show (⟨0, -(|μ n| * T ^ α)⟩ : ℂ) = zc (|μ n| * T ^ α) from rfl, ← norm_ml_imag] at this
  exact this

/-- **Proposition prop:conservative** (exceptional set): with the zeros `(α_k, x_k)` of `thm:main`
(prop:cap (b) as hypothesis), the multiplier `E_α(iμT^α)` vanishes iff `α = α_k` and
`|μ|T^α = x_k` for some `k ≥ 1`; so `{U₀ : U(T) = 0} = span{ψₙ : |μₙ|T^{α_k} = x_k}`. -/
theorem conservative_zero_iff {capα capx : ℕ → ℝ}
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) {α μ s : ℝ} (hα : 0 < α) (hα1 : α < 1) (hμ : μ ≠ 0) (hs : 0 < s) :
    mittagLeffler α 1 (I * ((μ * s : ℝ) : ℂ)) = 0 ↔
      ∃ k, 1 ≤ k ∧ α = (if k ≤ 400 then capα k else αT k) ∧
        |μ| * s = (if k ≤ 400 then capx k else xT k) := by
  rw [ml_imag_eq_zero_iff]
  exact (thm_main_capb hcapb hzcap hmcap hjoin).1 α (|μ| * s) hα hα1 (mul_pos (abs_pos.2 hμ) hs)

/-! ### The fractional oscillator -/

/-- `J₀ = [[0,1],[-1,0]]` -/
def J0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

lemma J0_sq : J0 * J0 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J0, Matrix.mul_apply, Fin.sum_univ_two]

lemma J0_pow (n : ℕ) : J0 ^ n = (I ^ n).re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (I ^ n).im • J0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, J0_sq, pow_succ]
    simp only [mul_I_re, mul_I_im, smul_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J0] <;> ring

/-- the matrix Mittag-Leffler function `E_α(sJ₀) = Σ sⁿJ₀ⁿ/Γ(αn+1)` -/
noncomputable def mlJ (α s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑' n : ℕ, (s ^ n / Real.Gamma (α * n + 1)) • J0 ^ n

/-- `E_α(sJ₀) = a·Id + b·J₀` with `a + ib = E_α(is)` -/
theorem hasSum_mlJ {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasSum (fun n : ℕ => (s ^ n / Real.Gamma (α * n + 1)) • J0 ^ n)
      ((mittagLeffler α 1 (I * s)).re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (mittagLeffler α 1 (I * s)).im • J0) := by
  have hS := (summable_mlCoeff_mul_pow hα one_pos (I * s)).hasSum
  rw [← mittagLeffler_eq_tsum] at hS
  have e : ∀ n : ℕ, mlCoeff α 1 n * (I * s) ^ n = ((s ^ n / Real.Gamma (α * n + 1) : ℝ) : ℂ) * I ^ n :=
    fun n => by simp only [mlCoeff]; push_cast; ring
  simp_rw [e] at hS
  have hre := Complex.reCLM.hasSum hS
  have him := Complex.imCLM.hasSum hS
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at hre him
  have := (hre.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (him.smul_const J0)
  refine this.congr_fun fun n => ?_
  rw [J0_pow, smul_add, smul_smul, smul_smul]

theorem mlJ_eq {α : ℝ} (hα : 0 < α) (s : ℝ) :
    mlJ α s = (mittagLeffler α 1 (I * s)).re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (mittagLeffler α 1 (I * s)).im • J0 := (hasSum_mlJ hα s).tsum_eq

/-- the solution of the oscillator at time `T`: `(p, q)(T) = E_α(ωJ₀T^α)(p₀, q₀)` -/
noncomputable def oscSol (α ω T : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ := mlJ α (ω * T ^ α) *ᵥ v

/-- **eq:oscsol**: the explicit form of the solution -/
theorem oscSol_explicit {α : ℝ} (hα : 0 < α) (ω T : ℝ) (v : Fin 2 → ℝ) :
    oscSol α ω T v = ![(mittagLeffler α 1 (I * ((ω * T ^ α : ℝ) : ℂ))).re * v 0 +
        (mittagLeffler α 1 (I * ((ω * T ^ α : ℝ) : ℂ))).im * v 1,
      -(mittagLeffler α 1 (I * ((ω * T ^ α : ℝ) : ℂ))).im * v 0 + (mittagLeffler α 1 (I * ((ω * T ^ α : ℝ) : ℂ))).re * v 1] := by
  unfold oscSol; rw [mlJ_eq hα]
  ext i; fin_cases i <;> simp [J0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `a = E_{2α}(-s²)`, `b = s E_{2α,1+α}(-s²)` (the splitting `[CEMY, (2.10)]`) -/
theorem oscillator_coeffs {α : ℝ} (hα : 0 < α) (s : ℝ) :
    mittagLeffler α 1 (I * s) =
      mittagLeffler (2 * α) 1 (-(s : ℂ) ^ 2) + I * s * mittagLeffler (2 * α) (1 + α) (-(s : ℂ) ^ 2) := by
  have h2 : (I * (s : ℂ)) ^ 2 = -(s : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [ml_even_odd hα, h2]

/-- **Proposition prop:oscillator** (i) ⇔ (ii) ⇔ `E_α(-iωT^α) = 0` -/
theorem oscillator_iff {α : ℝ} (hα : 0 < α) (ω T : ℝ) :
    ((∃ v : Fin 2 → ℝ, v ≠ 0 ∧ oscSol α ω T v = 0) ↔ ∀ v, oscSol α ω T v = 0) ∧
      ((∀ v, oscSol α ω T v = 0) ↔ mittagLeffler α 1 (zc (ω * T ^ α)) = 0) := by
  set E := mittagLeffler α 1 (I * ((ω * T ^ α : ℝ) : ℂ))
  have hz : mittagLeffler α 1 (zc (ω * T ^ α)) = 0 ↔ E.re = 0 ∧ E.im = 0 := by
    have hn : ‖mittagLeffler α 1 (I * ((ω * T ^ α : ℝ) : ℂ))‖ = ‖mittagLeffler α 1 (zc (|1| * (ω * T ^ α)))‖ := by
      have := norm_ml_imag α 1 (ω * T ^ α); simpa using this
    rw [abs_one, one_mul] at hn
    rw [← norm_eq_zero, ← hn, norm_eq_zero, Complex.ext_iff]; simp [E]
  have hsol := oscSol_explicit hα ω T
  have h2 : (∀ v, oscSol α ω T v = 0) ↔ E.re = 0 ∧ E.im = 0 := by
    constructor
    · intro h
      have h0 := congrFun (h ![1, 0]) 0
      have h1 := congrFun (h ![1, 0]) 1
      rw [hsol] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, neg_eq_zero.1 h1⟩
    · rintro ⟨ha, hb⟩ v; rw [hsol, ha, hb]; ext i; fin_cases i <;> simp
  refine ⟨⟨fun ⟨v, hv, h0⟩ => ?_, fun h => ⟨![1, 0], by simp, h ![1, 0]⟩⟩, h2.trans hz.symm⟩
  rw [h2]
  have e0 := congrFun h0 0
  have e1 := congrFun h0 1
  rw [hsol] at e0 e1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc; push_neg at hc; apply hv; ext i; fin_cases i <;> simp [hc.1, hc.2]
  have hdet : (E.re ^ 2 + E.im ^ 2) * v 0 = 0 ∧ (E.re ^ 2 + E.im ^ 2) * v 1 = 0 := by
    constructor <;> [linear_combination E.re * e0 - E.im * e1; linear_combination E.im * e0 + E.re * e1]
  have hs : E.re ^ 2 + E.im ^ 2 = 0 := by
    rcases hv' with h | h
    · exact (mul_eq_zero.1 hdet.1).resolve_right h
    · exact (mul_eq_zero.1 hdet.2).resolve_right h
  constructor <;> nlinarith [sq_nonneg E.re, sq_nonneg E.im]

/-- **Proposition prop:oscillator** (iii): with the zeros of `thm:main` (prop:cap (b) as hypothesis),
some (equivalently every) solution vanishes at `T` iff `α = α_k` and `ωT^α = x_k`. -/
theorem prop_oscillator {capα capx : ℕ → ℝ}
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) {α ω T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hω : 0 < ω) (hT : 0 < T) :
    ((∃ v : Fin 2 → ℝ, v ≠ 0 ∧ oscSol α ω T v = 0) ↔ ∀ v, oscSol α ω T v = 0) ∧
      ((∀ v, oscSol α ω T v = 0) ↔ ∃ k, 1 ≤ k ∧ α = (if k ≤ 400 then capα k else αT k) ∧
        ω * T ^ α = (if k ≤ 400 then capx k else xT k)) := by
  obtain ⟨h1, h2⟩ := oscillator_iff hα ω T
  refine ⟨h1, h2.trans ?_⟩
  exact (thm_main_capb hcapb hzcap hmcap hjoin).1 α (ω * T ^ α) hα hα1
    (mul_pos hω (Real.rpow_pos_of_pos hT α))

end PaperVerify.MLZero
