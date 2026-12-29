import Coelestis.Spectroscopy.QuantumDipolePropagator

/-!
# SP-13 · The physical Hermitian dipole drive `H + F cos(ωt) μ` (proof)

**Theory.** A classical monochromatic field couples to a finite-dimensional system through the
Hermitian drive `V(t) = F cos(ωt) μ` with real amplitude `F` and Hermitian dipole `μ` (ħ = 1).
The driven Schrödinger equation `U'(t) = -i (H + F cos(ωt) μ) U(t)`, `U(0) = 1`, has a unique
solution, and the solution is unitary. Its interaction-picture propagator is
`1 + K(T) + O(F²)` with the first Dyson term `K(T) = -iF ∫₀ᵀ cos(ωs) μ(s) ds`. Writing
`cos(ωs) = (e^{-iωs} + e^{iωs})/2`, the drive is the sum of two rotating-wave drives of amplitude
`F/2` at `+ω` and at `-ω`. In the probe-window-averaged golden rule the cross terms between the two
components vanish, so the rate is the sum of the two rotating-wave golden-rule rates at amplitude
`F/2`: absorption lines at `+ω` and stimulated-emission lines at `-ω`.

**Setting and assumptions.** `n` is a finite index type, `H μ : Matrix n n ℂ`, `F ω : ℝ`.
Existence and uniqueness need no further hypothesis. Unitarity needs `H` and `μ` Hermitian (with
`F` real the generator is then Hermitian). The Dyson bounds need `H` Hermitian and `T ≥ 0`; norms
are `matrixOpNorm`, the operator norm on `ℂⁿ`. The golden rule takes a unitary diagonalization
`H = U diag(E) Uᴴ`, a Hermitian `μ`, and a nonnegative, integrable, continuous probe profile `φ`
of the drive frequency, as SP-13.20 does.

**Which version.** First-order (Dyson) golden rule averaged against a probe profile, as in
SP-13.20: `T⁻¹ ∫ φ(ω) P(ω,T) dω → (π F²/2) (∫ φ dS + ∫ φ(-ν) dS(ν))`, where `S` is the
spectral measure of the thermal dipole correlation (SP-13.16). Since SP-13.20 gives
`2π|F|² ∫ φ dS` for the rotating-wave drive of amplitude `F`, the cosine drive gives one quarter of
the SP-13.20 rate with profile `φ` plus one quarter with the reflected profile `φ(-·)`: each
component carries amplitude `F/2`, hence the factor `|1/2|² = 1/4`, and the cross terms drop out.
Existence, uniqueness and unitarity hold on each closed interval `[0, T]`.

**Not covered.** Dyson orders two and higher, a combined golden rule for the exact propagator
with an explicit `O(F⁴ T)` error, a single solution on all of `ℝ`, infinite-dimensional and
continuous-spectrum Hamiltonians.

**Proof sketch.** Existence: the generic Picard–Lindelöf gluing of `rwaPropagator_exists` (re-derived here,
the host lemma is private) on `L(ℂⁿ)` with Lipschitz constant `‖H‖ + |F| ‖μ‖`. Uniqueness:
Mathlib's `ODE_solution_unique_of_mem_Icc_right`. Unitarity: `d/dt (UᴴU) = Uᴴ(iGᴴ - iG)U = 0`
for the Hermitian generator `G(t) = H + F cos(ωt) μ`, so `UᴴU = 1` on `[0, T]`
(`constant_of_has_deriv_right_zero`), and `UUᴴ = 1` in finite dimension. Dyson: the
interaction-picture equation `U_I' = -iF cos(ωt) μ(t) U_I`, `‖F cos(ωt) μ(t)‖ ≤ |F| ‖μ‖`, then
Grönwall and the fencing theorem as in `dysonRemainder_le`/`dysonRemainder_le_sq`. Golden rule: `K = K₊ + K₋` (rotating-wave
operators of amplitude `F/2` at `±ω`), so each line `(a,b)` with Bohr frequency `Δ = E_b - E_a`
carries the amplitude `c(Δ - ω) + c(Δ + ω)`. For `Δ ≠ 0`, at each `ω` one of `|Δ ∓ ω|` is at
least `|Δ|`, so the cross term is bounded by `(2/|Δ|)(|I(Δ-ω)| + |I(Δ+ω)|)` with `|I(x)| ≤ T`,
and `T⁻¹ ∫ φ |I| → 0` by dominated convergence. For `Δ = 0`,
`I(-ω) + I(ω) = 2 e^{-iωT} I(2ω)`, and SP-05.6 after `ω ↦ 2ω` gives `4π|V|²φ(0)`. Each squared
term is SP-05.6 as in SP-13.20.

Catalogue id SP-13 (propositions SP-13.22–SP-13.24).
-/

set_option autoImplicit false

open Filter Matrix Set Metric MeasureTheory
open scoped Topology NNReal ComplexConjugate

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Physical dipole drive `H + F cos(ωt) μ` with real amplitude `F` (ħ = 1). -/
noncomputable def cosDrivenHamiltonian (H μ : Matrix n n ℂ) (F ω t : ℝ) : Matrix n n ℂ :=
  H + ((F * Real.cos (ω * t) : ℝ) : ℂ) • μ

/-- First Dyson term of the cosine drive: `K(T) = -iF ∫₀ᵀ cos(ωs) μ(s) ds`, entrywise, with the
Heisenberg dipole `μ(s) = e^{isH} μ e^{-isH}`. -/
noncomputable def cosDysonOperator (H μ : Matrix n n ℂ) (F ω T : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => -Complex.I * (F : ℂ) *
    ∫ s in (0 : ℝ)..T, ((Real.cos (ω * s) : ℝ) : ℂ) * heisenbergDipole H μ s i j

/-- Second-order Dyson remainder `e^{iTH} U(T) - 1 - K(T)` for the cosine drive. -/
noncomputable def cosDysonRemainder (H μ : Matrix n n ℂ) (F ω : ℝ) (U : ℝ → Matrix n n ℂ)
    (T : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (T : ℂ)) • H) * U T - 1 - cosDysonOperator H μ F ω T

/-- Thermally averaged first-order transition probability `Tr(ρ K(T)ᴴ K(T))` for the cosine
drive. -/
noncomputable def cosTransitionProbability (β : ℝ) (H μ : Matrix n n ℂ) (F ω T : ℝ) : ℝ :=
  (trace (gibbsState β H * (cosDysonOperator H μ F ω T)ᴴ * cosDysonOperator H μ F ω T)).re

/-! ### Generic global existence for a linear field (re-derived; the `rwaPropagator_exists` lemma is private) -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma cdLocalExists (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hzero : ∀ t, v t 0 = 0) (s : ℝ) (x : E) :
    ∃ α : ℝ → E, α s = x ∧ ∀ t ∈ Ioo (s - 2 * (1 / (4 * ((K : ℝ) + 1))))
      (s + 2 * (1 / (4 * ((K : ℝ) + 1)))), HasDerivAt α (v t (α t)) t := by
  set ρ : ℝ := 2 * (1 / (4 * ((K : ℝ) + 1))) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρK : (K : ℝ) * ρ ≤ 1 / 2 := by
    rw [hρ, show (2 : ℝ) * (1 / (4 * ((K : ℝ) + 1))) = 1 / (2 * ((K : ℝ) + 1)) by
      field_simp; ring, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [K.coe_nonneg]
  let t₀ : Icc (s - ρ) (s + ρ) := ⟨s, by constructor <;> linarith⟩
  have hf : IsPicardLindelof v t₀ x (‖x‖₊ + 1) 0 (K * (2 * ‖x‖₊ + 1)) K := by
    refine ⟨fun t _ => (hLip t).lipschitzOnWith, fun y _ => (hcont y).continuousOn, ?_, ?_⟩
    · intro t _ y hy
      have h1 : ‖v t y‖ ≤ K * ‖y‖ := by
        simpa [hzero, dist_zero_right] using (hLip t).dist_le_mul y 0
      have h2 : ‖y‖ ≤ 2 * ‖x‖ + 1 := by
        have hd : dist y x ≤ ‖x‖ + 1 := by
          have := mem_closedBall.1 hy
          push_cast at this
          exact this
        rw [dist_eq_norm] at hd
        have := norm_le_norm_add_norm_sub' y x
        linarith
      push_cast
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    · have hmax : max ((s + ρ) - s) (s - (s - ρ)) = ρ := by simp
      simp only [t₀, hmax]
      push_cast
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
  obtain ⟨α, hα0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma cdGlobalExists (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hzero : ∀ t, v t 0 = 0) (x₀ : E) (T : ℝ) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt α (v t (α t)) t := by
  set h : ℝ := 1 / (4 * ((K : ℝ) + 1)) with hh
  have hpos : 0 < h := by positivity
  have step : ∀ k : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-h) (((k : ℝ) + 1) * h), HasDerivAt α (v t (α t)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨α, h0, hα⟩ := cdLocalExists v K hLip hcont hzero 0 x₀
      refine ⟨α, h0, fun t ht => hα t ⟨?_, ?_⟩⟩
      · have := ht.1; rw [← hh]; linarith
      · have := ht.2; rw [← hh]; push_cast at this; linarith
    | succ k ih =>
      obtain ⟨α, h0, hα⟩ := ih
      set s : ℝ := (k : ℝ) * h with hs
      have hs0 : 0 ≤ s := by positivity
      obtain ⟨β, hβs, hβ⟩ := cdLocalExists v K hLip hcont hzero s (α s)
      rw [← hh] at hβ
      have hαs : HasDerivAt α (v s (α s)) s := hα s ⟨by linarith, by rw [hs]; nlinarith⟩
      refine ⟨fun t => if t ≤ s then α t else β t, by simp [hs0, h0], ?_⟩
      intro t ht
      rcases lt_trichotomy t s with hlt | heq | hgt
      · have hev : (fun t => if t ≤ s then α t else β t) =ᶠ[𝓝 t] α := by
          filter_upwards [Iio_mem_nhds hlt] with u hu
          simp [le_of_lt (mem_Iio.1 hu)]
        have hd := hα t ⟨ht.1, by rw [hs] at hlt; nlinarith⟩
        simpa [le_of_lt hlt] using hd.congr_of_eventuallyEq hev
      · subst heq
        simp only [le_refl, ite_true]
        have hL : HasDerivWithinAt (fun t => if t ≤ s then α t else β t) (v s (α s)) (Iic s) s :=
          hαs.hasDerivWithinAt.congr (fun u hu => by simp [mem_Iic.1 hu]) (by simp)
        have hR : HasDerivWithinAt (fun t => if t ≤ s then α t else β t) (v s (α s)) (Ici s) s := by
          have hβd := hβ s ⟨by linarith, by linarith⟩
          rw [hβs] at hβd
          refine hβd.hasDerivWithinAt.congr (fun u hu => ?_) (by simp [hβs])
          rcases eq_or_lt_of_le (mem_Ici.1 hu) with h' | h'
          · subst h'; simp [hβs]
          · simp [not_le.2 h']
        have := hL.union hR
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · have hev : (fun t => if t ≤ s then α t else β t) =ᶠ[𝓝 t] β := by
          filter_upwards [Ioi_mem_nhds hgt] with u hu
          simp [not_le.2 (mem_Ioi.1 hu)]
        have hd := hβ t ⟨by linarith, by have := ht.2; push_cast at this; rw [hs]; nlinarith⟩
        simpa [not_le.2 hgt] using hd.congr_of_eventuallyEq hev
  obtain ⟨k, hk⟩ := exists_nat_gt (T / h)
  obtain ⟨α, h0, hα⟩ := step k
  refine ⟨α, h0, fun t ht => hα t ⟨by linarith [ht.1], ?_⟩⟩
  have : T < k * h := (div_lt_iff₀ hpos).1 hk
  nlinarith [ht.2]

end Generic

/-! ### Matrix ODE: existence, uniqueness, unitarity -/

section MatrixODE

/-- Entry `(i, j)` of an operator on `ℂⁿ`, as a real-linear continuous functional. -/
private noncomputable def cdEntryCLM (i j : n) :
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℝ] ℂ where
  toFun X := (X (WithLp.toLp 2 (Pi.single j (1 : ℂ)))).ofLp i
  map_add' X Y := by simp
  map_smul' c X := by simp
  cont := by fun_prop

private lemma cdEntryCLM_apply (M : Matrix n n ℂ) (i j : n) :
    cdEntryCLM i j (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) = M i j := by
  simp [cdEntryCLM]

private lemma cdGenerator_eq (H μ : Matrix n n ℂ) (F ω t : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • cosDrivenHamiltonian H μ F ω t) =
      (-Complex.I) • (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H +
        ((F * Real.cos (ω * t) : ℝ) : ℂ) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ) := by
  simp only [cosDrivenHamiltonian, map_smul, map_add]

private lemma cdGenerator_norm_le (H μ : Matrix n n ℂ) (F ω t : ℝ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • cosDrivenHamiltonian H μ F ω t)‖ ≤
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ +
        ‖F‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖ := by
  have hc : ‖(((F * Real.cos (ω * t) : ℝ) : ℂ))‖ ≤ ‖F‖ := by
    rw [Complex.norm_real, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [cdGenerator_eq, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

private lemma cdGenerator_lipschitz (H μ : Matrix n n ℂ) (F ω t : ℝ) :
    LipschitzWith (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖₊ +
        ‖F‖₊ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖₊)
      (fun X : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n =>
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • cosDrivenHamiltonian H μ F ω t) *
          X) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  push_cast
  exact cdGenerator_norm_le H μ F ω t

private lemma cdGenerator_continuous (H μ : Matrix n n ℂ) (F ω : ℝ)
    (X : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    Continuous fun t : ℝ =>
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • cosDrivenHamiltonian H μ F ω t) *
        X := by
  simp only [cdGenerator_eq]
  fun_prop

private lemma cdGenerator_mul (H μ : Matrix n n ℂ) (F ω t : ℝ) (M : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * M)) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • cosDrivenHamiltonian H μ F ω t) *
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M := by
  rw [← map_mul, smul_mul_assoc]

/-- **Existence of the propagator for the physical drive.** For any
`H μ : Matrix n n ℂ`, `F ω T : ℝ` there is `U` with `U(0) = 1` that solves
`U'(t) = -i (H + F cos(ωt) μ) U(t)` (a two-sided derivative) at every `t ∈ [0, T]`. -/
theorem cosPropagator_exists (H μ : Matrix n n ℂ) (F ω T : ℝ) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t := by
  obtain ⟨W, hW0, hW⟩ := cdGlobalExists _ _ (cdGenerator_lipschitz H μ F ω)
    (cdGenerator_continuous H μ F ω) (fun _ => mul_zero _) 1 T
  refine ⟨fun t => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W t), by simp [hW0],
    fun t ht => ?_⟩
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  have hd := (cdEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hW t ht)
  have hfun : (fun s => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W s) i j) =
      (cdEntryCLM i j) ∘ W := by
    funext s
    rw [Function.comp_apply,
      ← cdEntryCLM_apply ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W s)) i j,
      StarAlgEquiv.apply_symm_apply]
  rw [hfun]
  convert hd using 1
  set M := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W t) with hMdef
  have hM : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M = W t := StarAlgEquiv.apply_symm_apply _ _
  rw [← hM, ← cdGenerator_mul, cdEntryCLM_apply]

/-- **Uniqueness of the propagator for the physical drive.** Two solutions of
`U' = -i (H + F cos(ωt) μ) U` on `[0, T]` with the same value at `0` agree on `[0, T]`. -/
theorem cosPropagator_unique (H μ : Matrix n n ℂ) (F ω : ℝ) (U V : ℝ → Matrix n n ℂ)
    {T : ℝ} (h0 : U 0 = V 0)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * V t)) t) :
    ∀ t ∈ Icc 0 T, U t = V t := by
  have lift : ∀ Y : ℝ → Matrix n n ℂ,
      (∀ t ∈ Icc 0 T, HasDerivAt Y ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * Y t)) t) →
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Y s))
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • cosDrivenHamiltonian H μ F ω t) *
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Y t)) t := fun Y hY t ht =>
    (toEuclideanCLM_hasDerivAt Y _ t (hY t ht)).congr_deriv (cdGenerator_mul ..)
  have hU' := lift U hU
  have hV' := lift V hV
  have heq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t _ => (cdGenerator_lipschitz H μ F ω t).lipschitzOnWith)
    (fun t ht => (hU' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hU' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (hV' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hV' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (congrArg _ h0)
  exact fun t ht => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective (heq ht)

omit [Fintype n] [DecidableEq n] in
private lemma cosDrivenHamiltonian_isHermitian (H μ : Matrix n n ℂ) (hH : H.IsHermitian)
    (hμ : μ.IsHermitian) (F ω t : ℝ) : (cosDrivenHamiltonian H μ F ω t).IsHermitian := by
  unfold cosDrivenHamiltonian
  refine hH.add ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hμ.eq, Complex.star_def, Complex.conj_ofReal]

/-- **Unitarity of the propagator for a Hermitian drive.** If `H` and `μ` are
Hermitian and `U` solves `U' = -i (H + F cos(ωt) μ) U` on `[0, T]` with `U(0) = 1`, then
`U(t)ᴴ U(t) = 1` and `U(t) U(t)ᴴ = 1` for every `t ∈ [0, T]`. -/
theorem cosPropagator_unitary (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (hμ : μ.IsHermitian)
    (F ω : ℝ) (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ}
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    ∀ t ∈ Icc 0 T, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 := by
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (U s)ᴴ * U s) 0 t := by
    intro t ht
    have hG : (cosDrivenHamiltonian H μ F ω t)ᴴ = cosDrivenHamiltonian H μ F ω t :=
      (cosDrivenHamiltonian_isHermitian H μ hH hμ F ω t).eq
    have hP : ∀ i k, HasDerivAt (fun s => (U s)ᴴ i k)
        (((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t))ᴴ i k) t := by
      intro i k
      have h := (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hU t ht) k) i).star
      simpa only [Matrix.conjTranspose_apply] using h
    have h := matrix_mul_hasDerivAt_of_entries (fun s => (U s)ᴴ) U _ _ t hP (hU t ht)
    convert h using 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hG]
    have hI : star (-Complex.I) = Complex.I := by
      rw [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    rw [hI, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    simp
  have hconst : ∀ i j, ∀ t ∈ Icc 0 T, ((U t)ᴴ * U t) i j = ((U 0)ᴴ * U 0) i j := by
    intro i j
    have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => ((U s)ᴴ * U s) i j) 0 t := fun t ht => by
      simpa using hasDerivAt_pi.1 (hasDerivAt_pi.1 (hderiv t ht) i) j
    exact constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have h1 : (U t)ᴴ * U t = 1 := by
    ext i j
    rw [hconst i j t ht, hU0, Matrix.conjTranspose_one, Matrix.one_mul]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

end MatrixODE

/-! ### First Dyson term and the second-order remainder -/

section Dyson

private lemma cdExp_smul_add (H : Matrix n n ℂ) (a b : ℂ) :
    NormedSpace.exp ((a + b) • H) = NormedSpace.exp (a • H) * NormedSpace.exp (b • H) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left a).smul_right b)

private lemma cdExp_smul_neg_mul (H : Matrix n n ℂ) (a : ℂ) :
    NormedSpace.exp ((-a) • H) * NormedSpace.exp (a • H) = 1 := by
  rw [← cdExp_smul_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma cdExp_smul_mul_neg (H : Matrix n n ℂ) (a : ℂ) :
    NormedSpace.exp (a • H) * NormedSpace.exp ((-a) • H) = 1 := by
  rw [← cdExp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

omit [Fintype n] [DecidableEq n] in
private lemma cdSmul_eq_real_smul (H : Matrix n n ℂ) (c : ℂ) (s : ℝ) :
    (c * (s : ℂ)) • H = s • (c • H) := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

private lemma cdExp_entry_hasDerivAt (H : Matrix n n ℂ) (c : ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((c * (s : ℂ)) • H) i j)
      ((NormedSpace.exp ((c * (t : ℂ)) • H) * (c • H)) i j) t := by
  simp only [cdSmul_eq_real_smul]
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix n n ℂ →L[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) (c • H) t)

private lemma cdExpI_entry_hasDerivAt (H : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) i j)
      ((NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (Complex.I • H)) i j) t :=
  cdExp_entry_hasDerivAt H Complex.I t i j

private lemma cdDrive_algebra (X Y H μ V : Matrix n n ℂ) (f : ℂ) (hYX : Y * X = 1) :
    X * (Complex.I • H) * V + X * ((-Complex.I) • ((H + f • μ) * V)) =
      ((-Complex.I) * f) • (X * μ * Y) * (X * V) := by
  have e1 : X * μ * Y * (X * V) = X * μ * V := by
    rw [Matrix.mul_assoc (X * μ) Y, ← Matrix.mul_assoc Y, hYX, Matrix.one_mul]
  rw [Matrix.smul_mul, e1]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
    smul_add]
  module

/-- Interaction-picture equation for the cosine drive (proof helper). -/
private lemma cdInteraction_hasDerivAt (H μ : Matrix n n ℂ) (F ω : ℝ) (U : ℝ → Matrix n n ℂ)
    (t : ℝ) (hU : HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s)
      (((-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)) •
        heisenbergDipole H μ t * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U t)) t := by
  have h := matrix_mul_hasDerivAt_of_entries (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) U
    _ _ t (cdExpI_entry_hasDerivAt H t) hU
  have halg := cdDrive_algebra (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))
    (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) H μ (U t)
    ((F * Real.cos (ω * t) : ℝ) : ℂ) (cdExp_smul_neg_mul H (Complex.I * t))
  exact (congrArg (fun D : Matrix n n ℂ =>
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s) D t) halg).mp h

private lemma cdCosDyson_hasDerivAt (H μ : Matrix n n ℂ) (F ω t : ℝ) :
    HasDerivAt (cosDysonOperator H μ F ω)
      (((-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)) • heisenbergDipole H μ t) t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  have hg : Continuous fun s : ℝ =>
      ((Real.cos (ω * s) : ℝ) : ℂ) * heisenbergDipole H μ s i j :=
    (by fun_prop : Continuous fun s : ℝ => ((Real.cos (ω * s) : ℝ) : ℂ)).mul
      (heisenbergDipole_entry_continuous H μ i j)
  have h := HasDerivAt.const_mul (-Complex.I * (F : ℂ))
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hfun : (fun s => cosDysonOperator H μ F ω s i j) = fun u => -Complex.I * (F : ℂ) *
      ∫ s in (0 : ℝ)..u, ((Real.cos (ω * s) : ℝ) : ℂ) * heisenbergDipole H μ s i j := rfl
  rw [hfun]
  convert h using 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma cdCLM_mem_unitary (Z : Matrix n n ℂ) (h1 : star Z * Z = 1)
    (h2 : Z * star Z = 1) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Z ∈
      unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, h1, h2, map_one, and_self]

private lemma cdCLM_unitary_pair (X Y : Matrix n n ℂ) (hXs : star X = Y)
    (hYX : Y * X = 1) (hXY : X * Y = 1) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X ∈
        unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ∧
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y ∈
        unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  have hYs : star Y = X := by rw [← hXs, star_star]
  exact ⟨cdCLM_mem_unitary X (by rw [hXs]; exact hYX) (by rw [hXs]; exact hXY),
    cdCLM_mem_unitary Y (by rw [hYs]; exact hXY) (by rw [hYs]; exact hYX)⟩

private lemma cdStar_expI (H : Matrix n n ℂ) (hH : H.IsHermitian) (r : ℝ) :
    star (NormedSpace.exp ((Complex.I * (r : ℂ)) • H)) =
      NormedSpace.exp ((-(Complex.I * (r : ℂ))) • H) := by
  have hs : star (Complex.I * (r : ℂ)) = -(Complex.I * r) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq,
    hs]

private lemma cdNorm_drive_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F ω t : ℝ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (((-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)) • heisenbergDipole H μ t)‖ ≤
      |F| * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖ := by
  rw [map_smul, norm_smul]
  have h1 : ‖(-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)‖ ≤ |F| := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨hX, hY⟩ := cdCLM_unitary_pair _ _ (cdStar_expI H hH t)
    (cdExp_smul_neg_mul H (Complex.I * t)) (cdExp_smul_mul_neg H (Complex.I * t))
  have h2 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (heisenbergDipole H μ t)‖ =
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖ := by
    unfold heisenbergDipole
    rw [map_mul, map_mul, CStarRing.norm_mul_mem_unitary _ hY, CStarRing.norm_mem_unitary_mul _ hX]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
private lemma cdRemainder_bounds (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (cosDysonRemainder H μ F ω U T) ≤
        Real.exp (|F| * matrixOpNorm μ * T) - 1 - |F| * matrixOpNorm μ * T ∧
      matrixOpNorm (cosDysonRemainder H μ F ω U T) ≤
        (|F| * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (|F| * matrixOpNorm μ * T) := by
  have hW : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (((-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)) • heisenbergDipole H μ t) *
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U t)) t := fun t ht =>
    HasDerivAt.congr_deriv
      (toEuclideanCLM_hasDerivAt _ _ t (cdInteraction_hasDerivAt H μ F ω U t (hU t ht)))
      (map_mul _ _ _)
  have hK : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (cosDysonOperator H μ F ω s))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (((-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)) • heisenbergDipole H μ t)) t :=
    fun t _ => toEuclideanCLM_hasDerivAt _ _ t (cdCosDyson_hasDerivAt H μ F ω t)
  have hW0 : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) • H) * U 0) = 1 := by
    simp [hU0, NormedSpace.exp_zero]
  have hK0 : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (cosDysonOperator H μ F ω 0) = 0 := by
    have : cosDysonOperator H μ F ω 0 = 0 := by
      ext i j; simp [cosDysonOperator]
    rw [this, map_zero]
  have h := norm_dysonRemainder_le_of_hasDerivAt
    (fun t : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (((-Complex.I) * ((F * Real.cos (ω * t) : ℝ) : ℂ)) • heisenbergDipole H μ t))
    (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s))
    (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (cosDysonOperator H μ F ω s))
    (mul_nonneg (abs_nonneg F) (norm_nonneg _)) hT
    ContinuousLinearMap.norm_id_le hW0 hK0 hW hK (fun t _ => cdNorm_drive_le H μ hH F ω t)
  simpa only [matrixOpNorm, cosDysonRemainder, map_sub, map_one] using h

/-- **First-order Dyson expansion for the physical drive, Grönwall bound.** Let `H`
be Hermitian and let `U` solve `U' = -i (H + F cos(ωt) μ) U` on `[0, T]` with `U(0) = 1`, `T ≥ 0`.
Then `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT` with `a = |F| ‖μ‖` and
`K(T) = -iF ∫₀ᵀ cos(ωs) μ(s) ds`; `‖·‖` is the operator norm on `ℂⁿ`. -/
theorem cosDysonRemainder_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (cosDysonRemainder H μ F ω U T) ≤
      Real.exp (|F| * matrixOpNorm μ * T) - 1 - |F| * matrixOpNorm μ * T :=
  (cdRemainder_bounds H μ hH F ω U hU0 hT hU).1

/-- **The Dyson remainder of the physical drive is second order.** Under the
hypotheses of `cosDysonRemainder_le`, `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ (|F| ‖μ‖ T)² e^{|F| ‖μ‖ T} / 2`. -/
theorem cosDysonRemainder_le_sq (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (cosDysonRemainder H μ F ω U T) ≤
      (|F| * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (|F| * matrixOpNorm μ * T) :=
  (cdRemainder_bounds H μ hH F ω U hU0 hT hU).2

/-- **The cosine Dyson term splits into two rotating-wave terms.**
`K_cos(T) = K_RWA(F/2, ω, T) + K_RWA(F/2, -ω, T)`, where `K_RWA` is the first-order Dyson operator
`firstOrderDysonOperator` of the drive `(F/2) e^{∓iωt} μ` (SP-13.19). -/
theorem cosDysonOperator_eq_add (H μ : Matrix n n ℂ) (F ω T : ℝ) :
    cosDysonOperator H μ F ω T =
      firstOrderDysonOperator H μ ((F : ℂ) / 2) ω T +
        firstOrderDysonOperator H μ ((F : ℂ) / 2) (-ω) T := by
  ext i j
  simp only [cosDysonOperator, firstOrderDysonOperator, Matrix.add_apply, Matrix.of_apply]
  have hcos : ∀ s : ℝ, ((Real.cos (ω * s) : ℝ) : ℂ) * heisenbergDipole H μ s i j =
      (Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j +
        Complex.exp (-(Complex.I * ((-ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j) / 2 := by
    intro s
    have e1 : -(Complex.I * ((ω * s : ℝ) : ℂ)) = -((ω * s : ℝ) : ℂ) * Complex.I := by ring
    have e2 : -(Complex.I * ((-ω * s : ℝ) : ℂ)) = ((ω * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2, Complex.ofReal_cos, Complex.cos]
    ring
  simp_rw [hcos]
  have hc1 : Continuous fun s : ℝ =>
      Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ)))).mul
      (heisenbergDipole_entry_continuous H μ i j)
  have hc2 : Continuous fun s : ℝ =>
      Complex.exp (-(Complex.I * ((-ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-(Complex.I * ((-ω * s : ℝ) : ℂ)))).mul
      (heisenbergDipole_entry_continuous H μ i j)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)]
  ring

end Dyson

/-! ### Energy basis -/

section UnitaryHelpers
variable (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ)
include hU

private lemma cdUnitary_star_mul : Uᴴ * U = 1 := by
  have := (Matrix.mem_unitaryGroup_iff' (A := U)).mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

private lemma cdUnitary_mul_star : U * Uᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff (A := U)).mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

private lemma cdUnitary_conj_mul (X Y : Matrix n n ℂ) :
    (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
  have h := cdUnitary_star_mul U hU
  calc (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * Uᴴ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma cdUnitary_conj_trace (X : Matrix n n ℂ) : trace (U * X * Uᴴ) = trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, cdUnitary_star_mul U hU, Matrix.one_mul]

private lemma cdExp_smul_unitary_diag (E : n → ℝ) (c : ℂ) :
    NormedSpace.exp (c • (U * diagonal (fun a => (E a : ℂ)) * Uᴴ)) =
      U * diagonal (fun a => Complex.exp (c * E a)) * Uᴴ := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv (cdUnitary_star_mul U hU)
  have hunit : IsUnit U :=
    ⟨⟨U, Uᴴ, cdUnitary_mul_star U hU, cdUnitary_star_mul U hU⟩, rfl⟩
  have hd : diagonal (fun a => c * (E a : ℂ)) = c • diagonal (fun a => (E a : ℂ)) := by
    rw [← diagonal_smul]; rfl
  have hsmul : c • (U * diagonal (fun a => (E a : ℂ)) * Uᴴ) =
      U * diagonal (fun a => c * (E a : ℂ)) * U⁻¹ := by
    rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul]
  have hexp : (NormedSpace.exp (fun a => c * (E a : ℂ)) : n → ℂ) =
      fun a => Complex.exp (c * E a) := by
    funext a; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv, hexp]

end UnitaryHelpers

private lemma cdTrace_diag_conjTranspose_mul (p : n → ℂ) (K : Matrix n n ℂ) :
    trace (diagonal p * Kᴴ * K) = ∑ a, ∑ b, p a * (star (K b a) * K b a) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  ring

omit [DecidableEq n] in
private lemma cdBoltzmann_nonneg (β : ℝ) (E : n → ℝ) (a : n) : 0 ≤ boltzmannWeight β E a :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

omit [DecidableEq n] in
private lemma cdIntegral_spectral (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (f : ℝ → ℂ) :
    ∫ ν, f ν ∂(dipoleSpectralMeasure β E M) =
      ∑ a, ∑ b, ((boltzmannWeight β E a * ‖M a b‖ ^ 2 : ℝ) : ℂ) * f (E b - E a) := by
  have hint : ∀ a b, Integrable f
      ((boltzmannWeight β E a * ‖M a b‖ ^ 2).toNNReal • Measure.dirac (E b - E a)) :=
    fun a b => (integrable_dirac eNorm_lt_top).smul_measure_nnreal
  unfold dipoleSpectralMeasure
  rw [integral_finsetSum_measure fun a _ => integrable_finsetSum_measure.2 fun b _ => hint a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum_measure fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal _
    (mul_nonneg (cdBoltzmann_nonneg β E a) (sq_nonneg _)), Complex.real_smul]

omit [DecidableEq n] in
private lemma cdIntegral_spectral_real (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (φ : ℝ → ℝ) :
    ∫ ν, φ ν ∂(dipoleSpectralMeasure β E M) =
      ∑ a, ∑ b, boltzmannWeight β E a * ‖M a b‖ ^ 2 * φ (E b - E a) := by
  have h := cdIntegral_spectral β E M (fun ν => (φ ν : ℂ))
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

section Basis
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

private lemma cdGibbs_eq_diag :
    gibbsState β H = U * diagonal (fun a => (boltzmannWeight β E a : ℂ)) * Uᴴ := by
  unfold gibbsState
  rw [hH, cdExp_smul_unitary_diag U hU, cdUnitary_conj_trace U hU, trace_diagonal,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  refine congrArg (· * Uᴴ) (congrArg (U * ·) (congrArg diagonal (funext fun a => ?_)))
  simp only [Pi.smul_apply, smul_eq_mul, boltzmannWeight, Complex.ofReal_div,
    Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

private lemma cdHeis_eq_diag (t : ℝ) :
    heisenbergDipole H μ t =
      U * (diagonal (fun a => Complex.exp (Complex.I * t * E a)) * (Uᴴ * μ * U) *
        diagonal (fun a => Complex.exp (-(Complex.I * t) * E a))) * Uᴴ := by
  unfold heisenbergDipole
  have hμ : μ = U * (Uᴴ * μ * U) * Uᴴ := by
    simp only [← Matrix.mul_assoc, cdUnitary_mul_star U hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, cdUnitary_mul_star U hU, Matrix.mul_one]
  rw [hH, cdExp_smul_unitary_diag U hU, cdExp_smul_unitary_diag U hU]
  conv_lhs => rw [hμ]
  rw [cdUnitary_conj_mul U hU, cdUnitary_conj_mul U hU]

private lemma cdK_eq_diag (F : ℂ) (ω T : ℝ) :
    firstOrderDysonOperator H μ F ω T =
      U * Matrix.of (fun b a => firstOrderAmplitude 1 (F * (Uᴴ * μ * U) b a)
        (E b - E a - ω) T) * Uᴴ := by
  set M := Uᴴ * μ * U with hMdef
  have hX : ∀ s : ℝ, diagonal (fun a => Complex.exp (Complex.I * s * E a)) * M *
      diagonal (fun a => Complex.exp (-(Complex.I * s) * E a)) =
      Matrix.of fun c d => Complex.exp (Complex.I * s * E c) * M c d *
        Complex.exp (-(Complex.I * s) * E d) := by
    intro s; ext c d
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl
  have hs : ∀ s : ℝ, ∀ i j,
      Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j =
      ∑ d, ∑ c, (U i c * Uᴴ d j) *
        (M c d * Complex.exp (Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ))) := by
    intro s i j
    rw [cdHeis_eq_diag H μ U hU E hH s, ← hMdef, hX s]
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    rw [show Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ) = Complex.I * s * E c +
        (-(Complex.I * s)) * E d + (-(Complex.I * ((ω * s : ℝ) : ℂ))) by push_cast; ring,
      Complex.exp_add, Complex.exp_add]
    ring
  have hI : (1 / (Complex.I * ((1 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.ofReal_one, mul_one, one_div, Complex.inv_I]
  ext i j
  simp only [firstOrderDysonOperator, Matrix.of_apply]
  simp_rw [hs _ i j]
  have hL : (∫ s in (0 : ℝ)..T, ∑ d, ∑ c, (U i c * Uᴴ d j) *
      (M c d * Complex.exp (Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ)))) =
      ∑ d, ∑ c, (U i c * Uᴴ d j) *
        ∫ s in (0 : ℝ)..T, M c d * Complex.exp (Complex.I * (((E c - E d - ω) * s : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_finsetSum fun d _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_finsetSum fun c _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hR : (U * Matrix.of (fun b a => firstOrderAmplitude 1 (F * M b a) (E b - E a - ω) T) *
      Uᴴ) i j = ∑ d, ∑ c, (U i c * Uᴴ d j) *
        firstOrderAmplitude 1 (F * M c d) (E c - E d - ω) T := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold firstOrderAmplitude
  rw [hI]
  simp only [intervalIntegral.integral_const_mul]
  ring

omit μ in
private lemma cdTrace_eq_sum (K' : Matrix n n ℂ) :
    (trace (gibbsState β H * (U * K' * Uᴴ)ᴴ * (U * K' * Uᴴ))).re =
      ∑ a, ∑ b, boltzmannWeight β E a * ‖K' b a‖ ^ 2 := by
  rw [cdGibbs_eq_diag β H U hU E hH]
  have hct : (U * K' * Uᴴ)ᴴ = U * K'ᴴ * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hct, cdUnitary_conj_mul U hU, cdUnitary_conj_mul U hU, cdUnitary_conj_trace U hU,
    cdTrace_diag_conjTranspose_mul]
  have hterm : ∀ a b, (boltzmannWeight β E a : ℂ) * (star (K' b a) * K' b a) =
      ((boltzmannWeight β E a * ‖K' b a‖ ^ 2 : ℝ) : ℂ) := by
    intro a b
    rw [show star (K' b a) = conj (K' b a) from rfl, Complex.conj_mul']
    push_cast; ring
  simp only [hterm]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]

/-- **SP-13.22 · Cosine-drive transition probability in the energy basis.** With
`M = Uᴴ μ U` and `p_a` the Boltzmann weights,
`Tr(ρ K_cos(T)ᴴ K_cos(T)) = Σ_{a,b} p_a |c(E_b - E_a - ω) + c(E_b - E_a + ω)|²`, where `c` is SP-05's
first-order amplitude for the matrix element `(F/2) M_ba`: each Bohr line receives an absorptive
(`-ω`) and an emissive (`+ω`) rotating-wave amplitude, added coherently. -/
theorem cosTransitionProbability_eq_sum (F ω T : ℝ) :
    cosTransitionProbability β H μ F ω T =
      ∑ a, ∑ b, boltzmannWeight β E a *
        ‖firstOrderAmplitude 1 ((F : ℂ) / 2 * (Uᴴ * μ * U) b a) (E b - E a - ω) T +
          firstOrderAmplitude 1 ((F : ℂ) / 2 * (Uᴴ * μ * U) b a) (E b - E a + ω) T‖ ^ 2 := by
  unfold cosTransitionProbability
  rw [cosDysonOperator_eq_add, cdK_eq_diag H μ U hU E hH, cdK_eq_diag H μ U hU E hH,
    ← Matrix.add_mul, ← Matrix.mul_add, cdTrace_eq_sum β H U hU E hH]
  simp only [Matrix.add_apply, Matrix.of_apply, sub_neg_eq_add]

end Basis

/-! ### Probe-averaged golden rule: which rotating components survive -/

section GoldenRule

private lemma cdAmp_cont (V : ℂ) (T : ℝ) :
    Continuous fun x : ℝ => firstOrderAmplitude 1 V x T := by
  unfold firstOrderAmplitude
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 T)

private lemma cdAmp_bound (V : ℂ) (Δ T : ℝ) :
    ‖firstOrderAmplitude 1 V Δ T‖ ^ 2 ≤ ‖V‖ ^ 2 * T ^ 2 := by
  rw [normSq_firstOrderAmplitude]
  have hle : ‖OscillatoryIntegral.timeIntegral Δ T‖ ≤ |T| := by
    unfold OscillatoryIntegral.timeIntegral
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 1)
      (f := fun s : ℝ => Complex.exp (Complex.I * ((Δ * s : ℝ) : ℂ)))
      (fun s _ => by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    simpa using this
  have h2 : ‖OscillatoryIntegral.timeIntegral Δ T‖ ^ 2 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [sq_abs] at this
  have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖V‖)
  simpa using this

/-- Off resonance the amplitude is bounded uniformly in time: `|c(x)| ≤ |V| · 2/|x|`. -/
private lemma cdAmp_le (V : ℂ) {x : ℝ} (hx : x ≠ 0) (T : ℝ) :
    ‖firstOrderAmplitude 1 V x T‖ ≤ ‖V‖ * (2 / |x|) := by
  have hsq : ‖firstOrderAmplitude 1 V x T‖ ^ 2 ≤ (‖V‖ * (2 / |x|)) ^ 2 := by
    rw [normSq_firstOrderAmplitude_of_ne 1 V hx T, mul_pow, div_pow, sq_abs]
    have hx2 : 0 < x ^ 2 := by positivity
    rw [one_pow, one_mul, mul_div_assoc]
    gcongr
    nlinarith [Real.sin_sq_le_one (x * T / 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private lemma cdInt_mul (φ : ℝ → ℝ) (hφ : Integrable φ) (g : ℝ → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : ∀ ω, |g ω| ≤ C) : Integrable fun ω => φ ω * g ω :=
  hφ.mul_bdd (c := C) hg.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

private lemma cdInt_sq (φ : ℝ → ℝ) (hφ : Integrable φ) (V : ℂ) (f : ℝ → ℝ) (hf : Continuous f)
    (T : ℝ) : Integrable fun ω => φ ω * ‖firstOrderAmplitude 1 V (f ω) T‖ ^ 2 :=
  cdInt_mul φ hφ _ (((cdAmp_cont V T).comp hf).norm.pow 2) (‖V‖ ^ 2 * T ^ 2) fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact cdAmp_bound V (f ω) T

private lemma cdInt_sum (φ : ℝ → ℝ) (hφ : Integrable φ) (V : ℂ) (Δ T : ℝ) :
    Integrable fun ω => φ ω *
      ‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 := by
  refine cdInt_mul φ hφ _ ((((cdAmp_cont V T).comp (continuous_const.sub continuous_id)).add
    ((cdAmp_cont V T).comp (continuous_const.add continuous_id))).norm.pow 2)
    (4 * (‖V‖ ^ 2 * T ^ 2)) fun ω => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  set x := firstOrderAmplitude 1 V (Δ - ω) T
  set y := firstOrderAmplitude 1 V (Δ + ω) T
  have hx := cdAmp_bound V (Δ - ω) T
  have hy := cdAmp_bound V (Δ + ω) T
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- One Bohr line, absorptive component (copy of the SP-13.20 line limit). -/
private lemma cdLine (φ : ℝ → ℝ) (hφ : Integrable φ) (hφc : Continuous φ) (hφ0 : ∀ ω, 0 ≤ φ ω)
    (V : ℂ) (ν : ℝ) : Tendsto (fun T : ℝ =>
      (1 / T) * ∫ ω, φ ω * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2)
      atTop (𝓝 (2 * Real.pi * ‖V‖ ^ 2 * φ ν)) := by
  have h := tendsto_transitionRate_frequency (hbar := 1) one_pos (fun _ => V)
    (fun x => φ (ν - x)) ((hφ.comp_sub_left ν).const_mul (‖V‖ ^ 2))
    continuousAt_const (hφc.comp (continuous_sub_left ν)).continuousAt
    (fun x => hφ0 (ν - x))
  simp only [sub_zero, one_pow, div_one] at h
  refine h.congr fun T => ?_
  congr 1
  rw [← integral_sub_left_eq_self (fun ω => φ ω * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2)
    volume ν]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [sub_sub_cancel]
  ring

/-- One Bohr line, emissive component: `∫ φ(ω) |c(ν + ω)|²` picks up `φ(-ν)`. -/
private lemma cdLinePlus (φ : ℝ → ℝ) (hφ : Integrable φ) (hφc : Continuous φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (V : ℂ) (ν : ℝ) : Tendsto (fun T : ℝ =>
      (1 / T) * ∫ ω, φ ω * ‖firstOrderAmplitude 1 V (ν + ω) T‖ ^ 2)
      atTop (𝓝 (2 * Real.pi * ‖V‖ ^ 2 * φ (-ν))) := by
  have h : Tendsto (fun T : ℝ =>
      (1 / T) * ∫ ω, φ (-ω) * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2)
      atTop (𝓝 (2 * Real.pi * ‖V‖ ^ 2 * φ (-ν))) :=
    cdLine (fun x => φ (-x)) hφ.comp_neg (hφc.comp continuous_neg) (fun x => hφ0 _) V ν
  have heq : ∀ T : ℝ, ∫ ω, φ (-ω) * ‖firstOrderAmplitude 1 V (ν - ω) T‖ ^ 2 =
      ∫ ω, φ ω * ‖firstOrderAmplitude 1 V (ν + ω) T‖ ^ 2 := by
    intro T
    have := integral_neg_eq_self (fun ω => φ ω * ‖firstOrderAmplitude 1 V (ν + ω) T‖ ^ 2) volume
    simp only [← sub_eq_add_neg] at this
    exact this
  exact h.congr fun T => by rw [heq T]

/-- At zero Bohr frequency the two rotating components combine into a doubled frequency:
`I(-ω) + I(ω) = 2 e^{-iωT} I(2ω)` for the phase integral `I(x) = ∫₀ᵀ e^{ixs} ds`. -/
private lemma cdTimeIntegral_sym (ω T : ℝ) :
    OscillatoryIntegral.timeIntegral (-ω) T + OscillatoryIntegral.timeIntegral ω T =
      2 * Complex.exp (-(Complex.I * ((ω * T : ℝ) : ℂ))) *
        OscillatoryIntegral.timeIntegral (2 * ω) T := by
  rcases eq_or_ne ω 0 with h | h
  · subst h
    simp [OscillatoryIntegral.timeIntegral_zero]
    ring
  · rw [OscillatoryIntegral.timeIntegral_of_ne_zero _ _ h,
      OscillatoryIntegral.timeIntegral_of_ne_zero _ _ (neg_ne_zero.2 h),
      OscillatoryIntegral.timeIntegral_of_ne_zero _ _ (mul_ne_zero two_ne_zero h)]
    have e1 : Complex.exp (Complex.I * ((-ω * T : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * ((ω * T : ℝ) : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * ((2 * ω * T : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * ((ω * T : ℝ) : ℂ))) ^ 2 := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have e3 : Complex.exp (-(Complex.I * ((ω * T : ℝ) : ℂ))) =
        (Complex.exp (Complex.I * ((ω * T : ℝ) : ℂ)))⁻¹ := Complex.exp_neg _
    rw [e1, e2, e3]
    have ha0 : Complex.exp (Complex.I * ((ω * T : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hω : (ω : ℂ) ≠ 0 := by exact_mod_cast h
    generalize Complex.exp (Complex.I * ((ω * T : ℝ) : ℂ)) = a at ha0 ⊢
    push_cast
    field_simp
    ring

private lemma cdAmp_sym (V : ℂ) (ω T : ℝ) :
    ‖firstOrderAmplitude 1 V (0 - ω) T + firstOrderAmplitude 1 V (0 + ω) T‖ ^ 2 =
      4 * ‖firstOrderAmplitude 1 V (2 * ω) T‖ ^ 2 := by
  have h := cdTimeIntegral_sym ω T
  have hsum : firstOrderAmplitude 1 V (0 - ω) T + firstOrderAmplitude 1 V (0 + ω) T =
      2 * Complex.exp (-(Complex.I * ((ω * T : ℝ) : ℂ))) *
        firstOrderAmplitude 1 V (2 * ω) T := by
    simp only [zero_sub, zero_add, firstOrderAmplitude_eq_timeIntegral]
    linear_combination (-(Complex.I / ((1 : ℝ) : ℂ))) * V * h
  rw [hsum, norm_mul, norm_mul, Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
  norm_num
  ring

/-- Resonant line `Δ = 0`: the combined amplitude has the doubled-frequency limit. -/
private lemma cdLineZero (φ : ℝ → ℝ) (hφ : Integrable φ) (hφc : Continuous φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (V : ℂ) : Tendsto (fun T : ℝ =>
      (1 / T) * ∫ ω, φ ω *
        ‖firstOrderAmplitude 1 V (0 - ω) T + firstOrderAmplitude 1 V (0 + ω) T‖ ^ 2)
      atTop (𝓝 (2 * (2 * Real.pi * ‖V‖ ^ 2 * φ 0))) := by
  have h := tendsto_transitionRate_frequency (hbar := 1) one_pos (fun _ => V)
    (fun u => φ (u / 2)) ((hφ.comp_div two_ne_zero).const_mul (‖V‖ ^ 2))
    continuousAt_const (hφc.comp (continuous_id.div_const 2)).continuousAt (fun u => hφ0 _)
  simp only [one_pow, div_one, zero_div] at h
  refine (h.const_mul 2).congr fun T => ?_
  have hpt : (fun ω => φ ω *
      ‖firstOrderAmplitude 1 V (0 - ω) T + firstOrderAmplitude 1 V (0 + ω) T‖ ^ 2) =
      fun ω => (fun u => 4 * (‖firstOrderAmplitude 1 V u T‖ ^ 2 * φ (u / 2))) (2 * ω) := by
    funext ω
    rw [cdAmp_sym]
    have h2 : 2 * ω / 2 = ω := by ring
    simp only [h2]
    ring
  rw [hpt, Measure.integral_comp_mul_left
    (fun u => 4 * (‖firstOrderAmplitude 1 V u T‖ ^ 2 * φ (u / 2))) 2]
  simp only [integral_const_mul, smul_eq_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  ring

private lemma cdNormSq_cross (x y : ℂ) :
    |‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * ‖x‖ * ‖y‖ := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h2 : |‖x‖ - ‖y‖| ≤ ‖x + y‖ := by simpa using abs_norm_sub_norm_le x (-y)
  have h3 : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x + y‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rwa [sq_abs] at this
  rw [abs_le]
  constructor <;> nlinarith

private lemma cdCross_le (x y b s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hs : 0 < s)
    (hmin : x ≤ b ∨ y ≤ b) : 2 * x * y ≤ b / s * (x ^ 2 + y ^ 2) + 2 * b * s := by
  have h1 : 2 * x * y ≤ 2 * b * (x + y) := by rcases hmin with h | h <;> nlinarith
  have hx2 : 2 * x ≤ x ^ 2 / s + s := by
    rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]; nlinarith [sq_nonneg (x - s)]
  have hy2 : 2 * y ≤ y ^ 2 / s + s := by
    rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]; nlinarith [sq_nonneg (y - s)]
  have heq : b / s * (x ^ 2 + y ^ 2) + 2 * b * s = b * ((x ^ 2 / s + s) + (y ^ 2 / s + s)) := by
    field_simp; ring
  rw [heq]
  nlinarith

private lemma cdAlg (T s I1 I2 I3 b : ℝ) (hs : 0 < s) (hsT : s * s = T) :
    (1 / T) * (b / s * I1 + b / s * I2 + 2 * b * s * I3) =
      b * (1 / s) * ((1 / T) * I1) + b * (1 / s) * ((1 / T) * I2) + 2 * b * (1 / s) * I3 := by
  subst hsT; field_simp

/-- **SP-13.23 · The interference of the two rotating components averages out.** For one Bohr
line of frequency `Δ` with matrix element `V`, let `c(x) = c_V(x, T)` be SP-05's first-order
amplitude. For a nonnegative, integrable, continuous probe profile `φ`,
`T⁻¹ ∫ φ(ω) (|c(Δ - ω) + c(Δ + ω)|² - |c(Δ - ω)|² - |c(Δ + ω)|²) dω → 0`: the cross term between
the `e^{-iωt}` and `e^{+iωt}` halves of `cos ωt` does not contribute to the window-averaged rate,
for every `Δ` (including `Δ = 0`, where both halves are resonant at `ω = 0`). -/
theorem cosLine_interference_vanishes (φ : ℝ → ℝ) (hφ : Integrable φ) (hφc : Continuous φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (V : ℂ) (Δ : ℝ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, φ ω *
      (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
        ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2))
      atTop (𝓝 0) := by
  have hA := cdLine φ hφ hφc hφ0 V Δ
  have hB := cdLinePlus φ hφ hφc hφ0 V Δ
  have iS := cdInt_sum φ hφ V Δ
  have iX := fun T => cdInt_sq φ hφ V (fun ω => Δ - ω) (continuous_const.sub continuous_id) T
  have iY := fun T => cdInt_sq φ hφ V (fun ω => Δ + ω) (continuous_const.add continuous_id) T
  have hsplit : ∀ T : ℝ, (1 / T) * ∫ ω, φ ω *
      (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
        ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) =
      (1 / T) * (∫ ω, φ ω *
        ‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) -
      (1 / T) * (∫ ω, φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2) -
      (1 / T) * (∫ ω, φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) := by
    intro T
    have hfun : (fun ω => φ ω *
        (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
          ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2)) =
        fun ω => φ ω *
          ‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
          φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 -
          φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 := by
      funext ω; ring
    have i1 : Integrable fun ω => φ ω *
        ‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
        φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 := (iS T).sub (iX T)
    rw [hfun, integral_sub i1 (iY T), integral_sub (iS T) (iX T)]
    ring
  rcases eq_or_ne Δ 0 with hΔ | hΔ
  · subst hΔ
    have hS := cdLineZero φ hφ hφc hφ0 V
    have := (hS.sub hA).sub hB
    rw [neg_zero, show 2 * (2 * Real.pi * ‖V‖ ^ 2 * φ 0) - 2 * Real.pi * ‖V‖ ^ 2 * φ 0 -
      2 * Real.pi * ‖V‖ ^ 2 * φ 0 = 0 by ring] at this
    exact this.congr fun T => (hsplit T).symm
  · set b : ℝ := ‖V‖ * (2 / |Δ|) with hb
    have hb0 : 0 ≤ b := by positivity
    have hΔpos : 0 < |Δ| := abs_pos.2 hΔ
    have hmin : ∀ ω T : ℝ, ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ≤ b ∨
        ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ≤ b := by
      intro ω T
      have hsum : 2 * |Δ| ≤ |Δ - ω| + |Δ + ω| := by
        have := abs_add_le (Δ - ω) (Δ + ω)
        rw [show Δ - ω + (Δ + ω) = 2 * Δ by ring, abs_mul, abs_two] at this
        linarith
      by_cases h1 : |Δ| ≤ |Δ - ω|
      · left
        have hne : Δ - ω ≠ 0 := by
          intro h; rw [h, abs_zero] at h1; linarith
        refine (cdAmp_le V hne T).trans ?_
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hΔpos h1)
          (norm_nonneg _)
      · right
        have h2 : |Δ| ≤ |Δ + ω| := by linarith
        have hne : Δ + ω ≠ 0 := by
          intro h; rw [h, abs_zero] at h2; linarith
        refine (cdAmp_le V hne T).trans ?_
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hΔpos h2)
          (norm_nonneg _)
    have hinv : Tendsto (fun T : ℝ => 1 / Real.sqrt T) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr fun T => ?_
      show (Real.sqrt T)⁻¹ = 1 / Real.sqrt T
      rw [one_div]
    have hlim : Tendsto (fun T : ℝ =>
        b * (1 / Real.sqrt T) * ((1 / T) * ∫ ω, φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2) +
        b * (1 / Real.sqrt T) * ((1 / T) * ∫ ω, φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) +
        2 * b * (1 / Real.sqrt T) * ∫ ω, φ ω) atTop (𝓝 0) := by
      have := ((((tendsto_const_nhds (x := b)).mul hinv).mul hA).add
        (((tendsto_const_nhds (x := b)).mul hinv).mul hB)).add
        (((tendsto_const_nhds (x := 2 * b)).mul hinv).mul (tendsto_const_nhds (x := ∫ ω, φ ω)))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    set s := Real.sqrt T with hsdef
    have hs : 0 < s := Real.sqrt_pos.2 hT
    have hsT : s * s = T := Real.mul_self_sqrt hT.le
    have i1 : Integrable fun ω => b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2) :=
      (iX T).const_mul _
    have i2 : Integrable fun ω => b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) :=
      (iY T).const_mul _
    have i3 : Integrable fun ω => 2 * b * s * φ ω := hφ.const_mul _
    have i12 : Integrable fun ω =>
        b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2) +
        b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) := i1.add i2
    have hg : Integrable fun ω =>
        b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2) +
        b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) + 2 * b * s * φ ω := i12.add i3
    have hpt : ∀ ω, ‖φ ω *
        (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
          ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2)‖ ≤
        b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2) +
        b / s * (φ ω * ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) + 2 * b * s * φ ω := by
      intro ω
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφ0 ω)]
      have hc := (cdNormSq_cross (firstOrderAmplitude 1 V (Δ - ω) T)
        (firstOrderAmplitude 1 V (Δ + ω) T)).trans
        (cdCross_le _ _ b s (norm_nonneg _) (norm_nonneg _) hb0 hs (hmin ω T))
      have := mul_le_mul_of_nonneg_left hc (hφ0 ω)
      nlinarith
    have hI := norm_integral_le_of_norm_le hg (Eventually.of_forall hpt)
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul] at hI
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / T),
      ← cdAlg T s _ _ _ b hs hsT]
    exact mul_le_mul_of_nonneg_left hI (by positivity)

/-- Full line limit: the two squared components survive, the interference does not. -/
private lemma cdLineFull (φ : ℝ → ℝ) (hφ : Integrable φ) (hφc : Continuous φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (V : ℂ) (Δ : ℝ) : Tendsto (fun T : ℝ =>
      (1 / T) * ∫ ω, φ ω *
        ‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2)
      atTop (𝓝 (2 * Real.pi * ‖V‖ ^ 2 * (φ Δ + φ (-Δ)))) := by
  have h := ((cosLine_interference_vanishes φ hφ hφc hφ0 V Δ).add
    (cdLine φ hφ hφc hφ0 V Δ)).add (cdLinePlus φ hφ hφc hφ0 V Δ)
  rw [show 0 + 2 * Real.pi * ‖V‖ ^ 2 * φ Δ + 2 * Real.pi * ‖V‖ ^ 2 * φ (-Δ) =
    2 * Real.pi * ‖V‖ ^ 2 * (φ Δ + φ (-Δ)) by ring] at h
  refine h.congr fun T => ?_
  have iS := cdInt_sum φ hφ V Δ T
  have iX := cdInt_sq φ hφ V (fun ω => Δ - ω) (continuous_const.sub continuous_id) T
  have iY := cdInt_sq φ hφ V (fun ω => Δ + ω) (continuous_const.add continuous_id) T
  have iD : Integrable fun ω => φ ω *
      (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
        ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) :=
    ((iS.sub iX).sub iY).congr (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
  have iDX : Integrable fun ω => φ ω *
      (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
        ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2) +
      φ ω * ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 := iD.add iX
  rw [← mul_add, ← mul_add, ← integral_add iD iX, ← integral_add iDX iY]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  ring

end GoldenRule

section GoldenRuleBasis
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

/-- **SP-13.24 · Window-averaged golden rule for the physical drive `F cos(ωt) μ`.** For a
Hermitian `μ`, a real amplitude `F` and a nonnegative, integrable, continuous probe profile `φ`,
`T⁻¹ ∫ φ(ω) P_cos(ω, T) dω → (π F² / 2) (∫ φ dS + ∫ φ(-ν) dS(ν))`, where `S` is the spectral
measure of the thermal dipole correlation (SP-13.16). The absorptive half `e^{-iωt}` contributes
`2π (F/2)² ∫ φ dS` (SP-13.20 at amplitude `F/2`), the emissive half `e^{+iωt}` contributes the
same with the reflected profile, and their interference averages out (SP-13.23). -/
theorem cosTransition_goldenRule (hμ : μ.IsHermitian) (F : ℝ) (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφc : Continuous φ) (hφ0 : ∀ ω, 0 ≤ φ ω) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, φ ω * cosTransitionProbability β H μ F ω T)
      atTop (𝓝 (Real.pi * F ^ 2 / 2 *
        ((∫ ν, φ ν ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U))) +
          ∫ ν, φ (-ν) ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U))))) := by
  set M := Uᴴ * μ * U with hMdef
  have hM : M.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul U hμ
    simpa [hMdef] using this
  have hsplit : ∀ T : ℝ, ∫ ω, φ ω * cosTransitionProbability β H μ F ω T =
      ∑ a, ∑ b, boltzmannWeight β E a * ∫ ω, φ ω *
        ‖firstOrderAmplitude 1 ((F : ℂ) / 2 * M b a) ((E b - E a) - ω) T +
          firstOrderAmplitude 1 ((F : ℂ) / 2 * M b a) ((E b - E a) + ω) T‖ ^ 2 := by
    intro T
    have hfun : (fun ω => φ ω * cosTransitionProbability β H μ F ω T) =
        fun ω => ∑ a, ∑ b, boltzmannWeight β E a * (φ ω *
          ‖firstOrderAmplitude 1 ((F : ℂ) / 2 * M b a) ((E b - E a) - ω) T +
            firstOrderAmplitude 1 ((F : ℂ) / 2 * M b a) ((E b - E a) + ω) T‖ ^ 2) := by
      funext ω
      rw [cosTransitionProbability_eq_sum β H μ U hU E hH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfun, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (cdInt_sum φ hφ _ _ T).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (cdInt_sum φ hφ _ _ T).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
  have hlim := tendsto_finsetSum (Finset.univ : Finset n) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset n) fun b _ =>
      (cdLineFull φ hφ hφc hφ0 ((F : ℂ) / 2 * M b a) (E b - E a)).const_mul
        (boltzmannWeight β E a)
  have hL : Real.pi * F ^ 2 / 2 *
      ((∫ ν, φ ν ∂(dipoleSpectralMeasure β E M)) +
        ∫ ν, φ (-ν) ∂(dipoleSpectralMeasure β E M)) =
      ∑ a, ∑ b, boltzmannWeight β E a * (2 * Real.pi * ‖(F : ℂ) / 2 * M b a‖ ^ 2 *
        (φ (E b - E a) + φ (-(E b - E a)))) := by
    rw [cdIntegral_spectral_real β E M φ, cdIntegral_spectral_real β E M (fun ν => φ (-ν)),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hF : ‖(F : ℂ) / 2‖ ^ 2 = F ^ 2 / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
      norm_num
    rw [norm_mul, mul_pow, hF, ← hM.apply a b, norm_star]
    ring
  rw [hL]
  refine hlim.congr fun T => ?_
  rw [hsplit T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end GoldenRuleBasis

end Coelestis.Spectroscopy
