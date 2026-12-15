import PaperVerify.MLZeroApps

/-!
# Example ex:wave (first-order wave system), modal level

For a Dirichlet eigenvalue `λ > 0` the system `∂ₜ^α u = v`, `∂ₜ^α v = Δu` acts on the `n`th mode
by the block `B_λ = [[0,1],[-λ,0]]`.

* `Bl_skew`: `B_λ` is skew-adjoint for `⟪(a,b),(a',b')⟫_λ = λ a ā' + b b̄'` (the energy inner product
  of `H¹₀ × L²` restricted to the mode);
* `Bl_eig_plus/minus`, `eig_orth`, `eig_norm`: eigenvalues `±i√λ` with orthogonal eigenvectors
  `(1, ±i√λ)` of squared norm `2λ`; `Bl_det`: `det(B_λ - z) = z² + λ`;
* `Bl_inv`: `B_λ⁻¹ = [[0,-1/λ],[1,0]]` (the modal form of `𝒜⁻¹(f,g) = (Δ⁻¹g, f)`);
* `hasSum_mlB`: `E_α(B_λ t^α) = D · E_α(√λ J₀ t^α) · D⁻¹`, `D = diag(1, √λ)`;
* `modeSol_explicit`: the modal solution
  `u(t) = E_{2α}(-λt^{2α}) u₀ + t^α E_{2α,1+α}(-λt^{2α}) v₀`,
  `v(t) = -λ t^α E_{2α,1+α}(-λt^{2α}) u₀ + E_{2α}(-λt^{2α}) v₀`
  (the manuscript has an extra factor `√λ` in front of the `v₀` term; it is not there);
* `mode_kernel`, `mode_exceptional`: some/every mode solution vanishes at `T` iff
  `α = α_k` and `T = (x_k/√λ)^{1/α_k}`.
-/

open Complex Real Matrix
open scoped ComplexConjugate

namespace PaperVerify.MLZero

open PaperVerify.Fractional PaperVerify.MLTail

/-- the modal block `[[0,1],[-λ,0]]` -/
def Bl (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -l, 0]

/-- complexified block -/
def BlC (l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -(l : ℂ), 0]

/-- the modal energy inner product `λ a ā' + b b̄'` -/
noncomputable def ipl (l : ℝ) (x y : Fin 2 → ℂ) : ℂ := (l : ℂ) * x 0 * conj (y 0) + x 1 * conj (y 1)

theorem Bl_skew (l : ℝ) (x y : Fin 2 → ℂ) :
    ipl l (BlC l *ᵥ x) y = -ipl l x (BlC l *ᵥ y) := by
  simp [ipl, BlC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_neg, Complex.conj_ofReal]; ring

theorem ipl_self_re (l : ℝ) (x : Fin 2 → ℂ) :
    ipl l x x = ((l * Complex.normSq (x 0) + Complex.normSq (x 1) : ℝ) : ℂ) := by
  simp only [ipl, mul_assoc, Complex.mul_conj]; push_cast; ring

theorem Bl_det (l : ℝ) (z : ℂ) : (BlC l - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = z ^ 2 + l := by
  simp [BlC, Matrix.det_fin_two]; ring

/-- the eigenvector for `+i√λ` -/
noncomputable def ep (l : ℝ) : Fin 2 → ℂ := ![1, I * (Real.sqrt l : ℂ)]
/-- the eigenvector for `-i√λ` -/
noncomputable def em (l : ℝ) : Fin 2 → ℂ := ![1, -(I * (Real.sqrt l : ℂ))]

lemma sqrt_sq_C {l : ℝ} (hl : 0 ≤ l) : ((Real.sqrt l : ℂ)) ^ 2 = l := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hl]

theorem Bl_eig_plus {l : ℝ} (hl : 0 ≤ l) : BlC l *ᵥ ep l = (I * (Real.sqrt l : ℂ)) • ep l := by
  have h := sqrt_sq_C hl
  ext i; fin_cases i <;> simp [BlC, ep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination h - (Real.sqrt l : ℂ) ^ 2 * I_sq

theorem Bl_eig_minus {l : ℝ} (hl : 0 ≤ l) : BlC l *ᵥ em l = (-(I * (Real.sqrt l : ℂ))) • em l := by
  have h := sqrt_sq_C hl
  ext i; fin_cases i <;> simp [BlC, em, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination h - (Real.sqrt l : ℂ) ^ 2 * I_sq

theorem eig_orth {l : ℝ} (hl : 0 ≤ l) : ipl l (ep l) (em l) = 0 := by
  have h := sqrt_sq_C hl
  simp [ipl, ep, em, map_neg, Complex.conj_ofReal]
  linear_combination (Real.sqrt l : ℂ) ^ 2 * I_sq - h

theorem eig_norm {l : ℝ} (hl : 0 ≤ l) : ipl l (ep l) (ep l) = 2 * l ∧ ipl l (em l) (em l) = 2 * l := by
  have h := sqrt_sq_C hl
  constructor <;> simp [ipl, ep, em, map_neg, Complex.conj_ofReal] <;> linear_combination h - (Real.sqrt l : ℂ) ^ 2 * I_sq

theorem Bl_inv {l : ℝ} (hl : l ≠ 0) : Bl l * !![0, -1 / l; 1, 0] = 1 ∧ !![0, -1 / l; 1, 0] * Bl l = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Bl, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- `D = diag(1, ω)` -/
def Dm (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, ω]

lemma Dm_mul_inv {ω : ℝ} (hω : ω ≠ 0) : Dm ω⁻¹ * Dm ω = 1 ∧ Dm ω * Dm ω⁻¹ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Dm, Matrix.mul_apply, Fin.sum_univ_two, hω]

lemma Bl_conj {ω : ℝ} (hω : ω ≠ 0) : Bl (ω ^ 2) = ω • (Dm ω * J0 * Dm ω⁻¹) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bl, Dm, J0, Matrix.mul_apply, Fin.sum_univ_two, hω] <;> ring

lemma Bl_pow {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) : Bl (ω ^ 2) ^ n = ω ^ n • (Dm ω * J0 ^ n * Dm ω⁻¹) := by
  induction n with
  | zero => simp [(Dm_mul_inv hω).2]
  | succ n ih =>
    rw [pow_succ, ih, Bl_conj hω, smul_mul_smul_comm, ← pow_succ]
    congr 1
    rw [show Dm ω * J0 ^ n * Dm ω⁻¹ * (Dm ω * J0 * Dm ω⁻¹) =
        Dm ω * J0 ^ n * (Dm ω⁻¹ * Dm ω) * J0 * Dm ω⁻¹ by simp only [Matrix.mul_assoc],
      (Dm_mul_inv hω).1, Matrix.mul_one, pow_succ, Matrix.mul_assoc (Dm ω)]

/-- `E_α(B_λ t^α) = Σ (t^α)ⁿ B_λⁿ / Γ(αn+1)` -/
noncomputable def mlB (α l t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑' n : ℕ, ((t ^ α) ^ n / Real.Gamma (α * n + 1)) • Bl l ^ n

theorem hasSum_mlB {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (t : ℝ) :
    HasSum (fun n : ℕ => ((t ^ α) ^ n / Real.Gamma (α * n + 1)) • Bl l ^ n)
      (Dm (Real.sqrt l) * mlJ α (Real.sqrt l * t ^ α) * Dm (Real.sqrt l)⁻¹) := by
  set ω := Real.sqrt l
  have hω : ω ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hlω : l = ω ^ 2 := (Real.sq_sqrt hl.le).symm
  have h := ((hasSum_mlJ hα (ω * t ^ α)).mul_left (Dm ω)).mul_right (Dm ω⁻¹)
  rw [← mlJ_eq hα] at h
  refine h.congr_fun fun n => ?_
  rw [hlω, Bl_pow hω, smul_smul, Matrix.mul_smul, Matrix.smul_mul, mul_pow]
  congr 1; ring

theorem mlB_eq {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (t : ℝ) :
    mlB α l t = Dm (Real.sqrt l) * mlJ α (Real.sqrt l * t ^ α) * Dm (Real.sqrt l)⁻¹ :=
  (hasSum_mlB hα hl t).tsum_eq

/-- the `n`th mode `(u, v)(t) = E_α(B_λ t^α)(u₀, v₀)` -/
noncomputable def modeSol (α l t : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ := mlB α l t *ᵥ w

lemma ml_real_im (α β x : ℝ) : (mittagLeffler α β (x : ℂ)).im = 0 := by
  have := ml_conj α β (x : ℂ)
  rw [Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.1 this.symm

lemma ml_imag_split {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (mittagLeffler α 1 (I * s)).re = (mittagLeffler (2 * α) 1 ((-(s ^ 2) : ℝ) : ℂ)).re ∧
    (mittagLeffler α 1 (I * s)).im = s * (mittagLeffler (2 * α) (1 + α) ((-(s ^ 2) : ℝ) : ℂ)).re := by
  rw [oscillator_coeffs hα]
  have e : -(s : ℂ) ^ 2 = ((-(s ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  have h1 := ml_real_im (2 * α) 1 (-(s ^ 2))
  have h2 := ml_real_im (2 * α) (1 + α) (-(s ^ 2))
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, I_re, I_im,
    ofReal_re, ofReal_im, h1, h2] <;> ring

lemma mlB_explicit {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (t : ℝ) :
    mlB α l t = !![(mittagLeffler α 1 (I * ((Real.sqrt l * t ^ α : ℝ) : ℂ))).re,
      (mittagLeffler α 1 (I * ((Real.sqrt l * t ^ α : ℝ) : ℂ))).im / Real.sqrt l;
      -(Real.sqrt l * (mittagLeffler α 1 (I * ((Real.sqrt l * t ^ α : ℝ) : ℂ))).im),
      (mittagLeffler α 1 (I * ((Real.sqrt l * t ^ α : ℝ) : ℂ))).re] := by
  have hω : Real.sqrt l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  rw [mlB_eq hα hl, mlJ_eq hα]
  generalize mittagLeffler α 1 (I * ((Real.sqrt l * t ^ α : ℝ) : ℂ)) = E
  generalize Real.sqrt l = ω at hω ⊢
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [Dm, J0, Matrix.one_apply, hω] <;> field_simp

/-- **Example ex:wave, modal solution** (corrected): for `t ≥ 0`,
`u(t) = E_{2α}(-λt^{2α}) u₀ + t^α E_{2α,1+α}(-λt^{2α}) v₀`, and
`v(t) = -λ t^α E_{2α,1+α}(-λt^{2α}) u₀ + E_{2α}(-λt^{2α}) v₀`. -/
theorem modeSol_explicit {α l t : ℝ} (hα : 0 < α) (hl : 0 < l) (ht : 0 ≤ t) (w : Fin 2 → ℝ) :
    modeSol α l t w =
      ![(mittagLeffler (2 * α) 1 ((-(l * t ^ (2 * α)) : ℝ) : ℂ)).re * w 0 +
          t ^ α * (mittagLeffler (2 * α) (1 + α) ((-(l * t ^ (2 * α)) : ℝ) : ℂ)).re * w 1,
        -(l * t ^ α * (mittagLeffler (2 * α) (1 + α) ((-(l * t ^ (2 * α)) : ℝ) : ℂ)).re) * w 0 +
          (mittagLeffler (2 * α) 1 ((-(l * t ^ (2 * α)) : ℝ) : ℂ)).re * w 1] := by
  have hω : Real.sqrt l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hsq : (Real.sqrt l * t ^ α) ^ 2 = l * t ^ (2 * α) := by
    rw [mul_pow, Real.sq_sqrt hl.le, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht]; norm_num [mul_comm]
  obtain ⟨hre, him⟩ := ml_imag_split hα (Real.sqrt l * t ^ α)
  rw [hsq] at hre him
  have hl' : l = Real.sqrt l * Real.sqrt l := (Real.mul_self_sqrt hl.le).symm
  unfold modeSol; rw [mlB_explicit hα hl, hre, him]
  generalize (mittagLeffler (2 * α) 1 ((-(l * t ^ (2 * α)) : ℝ) : ℂ)).re = A
  generalize (mittagLeffler (2 * α) (1 + α) ((-(l * t ^ (2 * α)) : ℝ) : ℂ)).re = B
  have k1 : Real.sqrt l * t ^ α * B / Real.sqrt l = t ^ α * B := by field_simp
  have k2 : Real.sqrt l * (Real.sqrt l * t ^ α * B) = l * t ^ α * B := by
    rw [← mul_assoc, ← mul_assoc, ← hl']
  rw [k1, k2]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- the mode solution is the oscillator solution conjugated by `D` -/
lemma modeSol_osc {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (T : ℝ) (w : Fin 2 → ℝ) :
    modeSol α l T w = Dm (Real.sqrt l) *ᵥ oscSol α (Real.sqrt l) T (Dm (Real.sqrt l)⁻¹ *ᵥ w) := by
  unfold modeSol oscSol; rw [mlB_eq hα hl, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Example ex:wave, kernel**: some nonzero mode datum is annihilated at `T` iff every datum is,
iff `E_α(-i√λ T^α) = 0`. -/
theorem mode_kernel {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (T : ℝ) :
    ((∃ w : Fin 2 → ℝ, w ≠ 0 ∧ modeSol α l T w = 0) ↔ ∀ w, modeSol α l T w = 0) ∧
      ((∀ w, modeSol α l T w = 0) ↔ mittagLeffler α 1 (zc (Real.sqrt l * T ^ α)) = 0) := by
  set ω := Real.sqrt l
  have hω : ω ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  obtain ⟨h1, h2⟩ := oscillator_iff hα ω T
  have hDi : ∀ v : Fin 2 → ℝ, Dm ω *ᵥ v = 0 ↔ v = 0 := fun v => by
    constructor
    · intro h; have := congrArg (Dm ω⁻¹ *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, (Dm_mul_inv hω).1] using this
    · rintro rfl; simp
  have hDi' : ∀ v : Fin 2 → ℝ, Dm ω⁻¹ *ᵥ v = 0 ↔ v = 0 := fun v => by
    constructor
    · intro h; have := congrArg (Dm ω *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, (Dm_mul_inv hω).2] using this
    · rintro rfl; simp
  have hsurj : ∀ v, Dm ω⁻¹ *ᵥ (Dm ω *ᵥ v) = v := fun v => by
    simp [Matrix.mulVec_mulVec, (Dm_mul_inv hω).1]
  have hall : (∀ w, modeSol α l T w = 0) ↔ ∀ v, oscSol α ω T v = 0 := by
    constructor
    · intro h v; have := h (Dm ω *ᵥ v); rw [modeSol_osc hα hl, hsurj, hDi] at this; exact this
    · intro h w; rw [modeSol_osc hα hl, h, Matrix.mulVec_zero]
  have hex : (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ modeSol α l T w = 0) ↔ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ oscSol α ω T v = 0 := by
    constructor
    · rintro ⟨w, hw, h⟩; rw [modeSol_osc hα hl, hDi] at h
      exact ⟨_, fun h' => hw ((hDi' w).1 h'), h⟩
    · rintro ⟨v, hv, h⟩
      refine ⟨Dm ω *ᵥ v, fun h' => hv ((hDi v).1 h'), ?_⟩
      rw [modeSol_osc hα hl, hsurj, h, Matrix.mulVec_zero]
  exact ⟨hex.trans (h1.trans hall.symm), hall.trans h2⟩

lemma time_iff {α ω T x : ℝ} (hα : 0 < α) (hω : 0 < ω) (hT : 0 < T) (hx : 0 < x) :
    ω * T ^ α = x ↔ T = (x / ω) ^ (1 / α) := by
  constructor
  · rintro rfl
    rw [mul_div_cancel_left₀ _ hω.ne', ← Real.rpow_mul hT.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  · rintro rfl
    rw [← Real.rpow_mul (div_pos hx hω).le, one_div_mul_cancel hα.ne', Real.rpow_one]
    field_simp

/-- **Example ex:wave, exceptional final times** (prop:cap (b) as hypothesis, as in `prop_oscillator`):
the `n`th mode is annihilated at `T` iff `α = α_k` and `T = (x_k/√λ)^{1/α_k}`. -/
theorem mode_exceptional {capα capx : ℕ → ℝ}
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) (hxpos : ∀ k, 1 ≤ k → 0 < (if k ≤ 400 then capx k else xT k))
    {α l T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hl : 0 < l) (hT : 0 < T) :
    ((∃ w : Fin 2 → ℝ, w ≠ 0 ∧ modeSol α l T w = 0) ↔ ∀ w, modeSol α l T w = 0) ∧
      ((∀ w, modeSol α l T w = 0) ↔ ∃ k, 1 ≤ k ∧ α = (if k ≤ 400 then capα k else αT k) ∧
        T = ((if k ≤ 400 then capx k else xT k) / Real.sqrt l) ^ (1 / α)) := by
  obtain ⟨h1, h2⟩ := mode_kernel hα hl T
  have hω := Real.sqrt_pos.2 hl
  obtain ⟨o1, o2⟩ := oscillator_iff hα (Real.sqrt l) T
  have hp := (prop_oscillator hcapb hzcap hmcap hjoin hα hα1 hω hT).2
  refine ⟨h1, h2.trans (o2.symm.trans (hp.trans ?_))⟩
  refine exists_congr fun k => ?_
  constructor
  · rintro ⟨hk, ha, hx⟩; exact ⟨hk, ha, (time_iff hα hω hT (hxpos k hk)).1 hx⟩
  · rintro ⟨hk, ha, hx⟩; exact ⟨hk, ha, (time_iff hα hω hT (hxpos k hk)).2 hx⟩

end PaperVerify.MLZero
