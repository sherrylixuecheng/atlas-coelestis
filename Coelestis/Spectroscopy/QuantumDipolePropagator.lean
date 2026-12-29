import Coelestis.Spectroscopy.QuantumDipoleKMSDyson
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SP-13 · Existence and uniqueness of the rotating-wave driven propagator (proof)

**Theory.** The driven Schrödinger equation `U'(t) = -i (H + F e^{-iωt} μ) U(t)`, `U(0) = 1`
(ħ = 1), is linear with a continuous coefficient whose operator norm is bounded by
`‖H‖ + |F| ‖μ‖` for all times. It therefore has a solution on every interval `[0, T]`, and the
solution is unique there (Picard–Lindelöf / Cauchy–Lipschitz with a global Lipschitz constant).
With existence in hand, the Dyson bounds `dysonRemainder_le`/`dysonRemainder_le_sq` hold for the propagator itself, with no
hypothesis that a solution exists.

**Setting and assumptions.** `n` is a finite index type, `H μ : Matrix n n ℂ`, `F : ℂ`, `ω : ℝ`,
the drive is `rwaDrivenHamiltonian H μ F ω t = H + F e^{-iωt} μ` of `interactionPropagator_hasDerivAt`, `dysonRemainder_le`, `dysonRemainder_le_sq`. Existence
(`rwaPropagator_exists`) and uniqueness (`rwaPropagator_unique`) need no hypothesis on `H`, `μ`, `F`, `ω` or `T` (for `T < 0`
the interval is empty). The Dyson corollaries `exists_propagator_dysonRemainder_le`/`exists_propagator_dysonRemainder_le_sq` keep the hypotheses of `dysonRemainder_le`/`dysonRemainder_le_sq`
other than existence: `H` Hermitian and `T ≥ 0`; norms are `matrixOpNorm`.

**Which version.** Existence and uniqueness on the closed interval `[0, T]` for each `T`, with a
two-sided derivative at every point of `[0, T]` (the form assumed by `dysonRemainder_le`/`dysonRemainder_le_sq`). The solution
is not claimed to be unitary: `F e^{-iωt} μ` is not Hermitian for complex `F e^{-iωt}`, and the
test file gives a Hermitian `H`, `μ` for which `U(1)` is not unitary.

**Not covered.** A single solution on all of `ℝ` (each `T` gets its own solution; by `rwaPropagator_unique`
they agree on common intervals), unitarity for a Hermitian (e.g. `F cos(ωt) μ`) drive, Dyson
orders two and higher, infinite-dimensional Hamiltonians.

**Proof sketch.** On the Banach algebra `𝔸 = L(ℂⁿ)` (Euclidean norm), the field
`v(t, X) = B(t) X`, `B(t) = toEuclideanCLM(-i (H + F e^{-iωt} μ))`, is `K`-Lipschitz in `X` with
`K = ‖H‖ + |F| ‖μ‖`, continuous in `t`, and `v(t, 0) = 0`, so `‖v(t, X)‖ ≤ K ‖X‖`. Mathlib's
Picard–Lindelöf theorem (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) on the
ball of radius `‖x‖ + 1` gives a local solution through any `(s, x)` on `(s - 2h, s + 2h)` with
`h = 1/(4(K + 1))`, independent of `x`. Induction on `k` glues the solution on `(-h, (k+1)h)` with
the local solution through `(kh, α(kh))`: the glued curve has the same one-sided derivatives at
`kh` (`HasDerivWithinAt.union` on `Iic ∪ Ici`). Taking `(k+1)h > T` gives existence on `[0, T]`.
The operator solution is pulled back to matrices entrywise through the real-linear entry
functionals. Uniqueness is Mathlib's `ODE_solution_unique_of_mem_Icc_right` for the transferred
curves and injectivity of `toEuclideanCLM`. `exists_propagator_dysonRemainder_le`/`exists_propagator_dysonRemainder_le_sq` combine `rwaPropagator_exists` with `dysonRemainder_le`/`dysonRemainder_le_sq`.

Catalogue id SP-13 (propositions `rwaPropagator_exists`, `rwaPropagator_unique`, `exists_propagator_dysonRemainder_le`, `exists_propagator_dysonRemainder_le_sq`).
-/

set_option autoImplicit false

open Filter Matrix Set Metric
open scoped Topology NNReal

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma linear_local_exists (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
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

/-- Global existence on `[0, T]` for a linear (globally Lipschitz, vanishing at `0`) field. -/
private lemma linear_global_exists (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hzero : ∀ t, v t 0 = 0) (x₀ : E) (T : ℝ) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt α (v t (α t)) t := by
  set h : ℝ := 1 / (4 * ((K : ℝ) + 1)) with hh
  have hpos : 0 < h := by positivity
  have step : ∀ k : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-h) (((k : ℝ) + 1) * h), HasDerivAt α (v t (α t)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨α, h0, hα⟩ := linear_local_exists v K hLip hcont hzero 0 x₀
      refine ⟨α, h0, fun t ht => hα t ⟨?_, ?_⟩⟩
      · have := ht.1; rw [← hh]; linarith
      · have := ht.2; rw [← hh]; push_cast at this; linarith
    | succ k ih =>
      obtain ⟨α, h0, hα⟩ := ih
      set s : ℝ := (k : ℝ) * h with hs
      have hs0 : 0 ≤ s := by positivity
      obtain ⟨β, hβs, hβ⟩ := linear_local_exists v K hLip hcont hzero s (α s)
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

section MatrixODE

/-- Entry `(i, j)` of an operator on `ℂⁿ`, as a real-linear continuous functional. -/
private noncomputable def entryCLM (i j : n) :
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℝ] ℂ where
  toFun X := (X (WithLp.toLp 2 (Pi.single j (1 : ℂ)))).ofLp i
  map_add' X Y := by simp
  map_smul' c X := by simp
  cont := by fun_prop

private lemma entryCLM_toEuclideanCLM (M : Matrix n n ℂ) (i j : n) :
    entryCLM i j (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) = M i j := by
  simp [entryCLM]

private lemma toEuclideanCLM_generator (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • rwaDrivenHamiltonian H μ F ω t) =
      (-Complex.I) • (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H +
        (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))) •
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ) := by
  simp only [rwaDrivenHamiltonian, map_smul, map_add]

private lemma norm_generator_le (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • rwaDrivenHamiltonian H μ F ω t)‖ ≤
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ +
        ‖F‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖ := by
  have hc : ‖F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))‖ = ‖F‖ := by
    rw [norm_mul, Complex.norm_exp]; simp
  rw [toEuclideanCLM_generator, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, hc]

private lemma generator_lipschitz (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) :
    LipschitzWith (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖₊ +
        ‖F‖₊ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖₊)
      (fun X : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n =>
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • rwaDrivenHamiltonian H μ F ω t) *
          X) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  push_cast
  exact norm_generator_le H μ F ω t

private lemma generator_continuous (H μ : Matrix n n ℂ) (F : ℂ) (ω : ℝ)
    (X : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    Continuous fun t : ℝ =>
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • rwaDrivenHamiltonian H μ F ω t) *
        X := by
  simp only [toEuclideanCLM_generator]
  fun_prop

private lemma toEuclideanCLM_drive_mul (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) (M : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * M)) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • rwaDrivenHamiltonian H μ F ω t) *
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M := by
  rw [← map_mul, smul_mul_assoc]

/-- **Existence of the driven propagator.** For any `H μ : Matrix n n ℂ`, `F : ℂ`,
`ω : ℝ` and `T : ℝ` there is `U : ℝ → Matrix n n ℂ` with `U(0) = 1` that solves the Schrödinger
equation `U'(t) = -i (H + F e^{-iωt} μ) U(t)` (a two-sided derivative) at every `t ∈ [0, T]`. -/
theorem rwaPropagator_exists (H μ : Matrix n n ℂ) (F : ℂ) (ω T : ℝ) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t := by
  obtain ⟨W, hW0, hW⟩ := linear_global_exists _ _ (generator_lipschitz H μ F ω)
    (generator_continuous H μ F ω) (fun _ => mul_zero _) 1 T
  refine ⟨fun t => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W t), by simp [hW0],
    fun t ht => ?_⟩
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  have hd := (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hW t ht)
  have hfun : (fun s => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W s) i j) =
      (entryCLM i j) ∘ W := by
    funext s
    rw [Function.comp_apply,
      ← entryCLM_toEuclideanCLM ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W s)) i j,
      StarAlgEquiv.apply_symm_apply]
  rw [hfun]
  convert hd using 1
  set M := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (W t) with hMdef
  have hM : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M = W t := StarAlgEquiv.apply_symm_apply _ _
  rw [← hM, ← toEuclideanCLM_drive_mul, entryCLM_toEuclideanCLM]

/-- **Uniqueness of the driven propagator.** Two solutions of
`U' = -i (H + F e^{-iωt} μ) U` on `[0, T]` with the same value at `0` agree on `[0, T]`. -/
theorem rwaPropagator_unique (H μ : Matrix n n ℂ) (F : ℂ) (ω : ℝ) (U V : ℝ → Matrix n n ℂ)
    {T : ℝ} (h0 : U 0 = V 0)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * V t)) t) :
    ∀ t ∈ Icc 0 T, U t = V t := by
  have lift : ∀ Y : ℝ → Matrix n n ℂ,
      (∀ t ∈ Icc 0 T, HasDerivAt Y ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * Y t)) t) →
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Y s))
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((-Complex.I) • rwaDrivenHamiltonian H μ F ω t) *
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Y t)) t := fun Y hY t ht =>
    (toEuclideanCLM_hasDerivAt Y _ t (hY t ht)).congr_deriv (toEuclideanCLM_drive_mul ..)
  have hU' := lift U hU
  have hV' := lift V hV
  have heq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t _ => (generator_lipschitz H μ F ω t).lipschitzOnWith)
    (fun t ht => (hU' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hU' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (hV' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hV' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (congrArg _ h0)
  exact fun t ht => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective (heq ht)

end MatrixODE

/-- **Dyson remainder of the driven propagator, Grönwall form.** For Hermitian `H`,
any `μ`, `F`, `ω` and `T ≥ 0`, there is a solution `U` of `U' = -i (H + F e^{-iωt} μ) U` on
`[0, T]` with `U(0) = 1` (unique on `[0, T]` by `rwaPropagator_unique`), and its interaction-picture remainder
satisfies `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT`, `a = |F| ‖μ‖`. -/
theorem exists_propagator_dysonRemainder_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ)
    (ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) ∧
      matrixOpNorm (dysonRemainder H μ F ω U T) ≤
        Real.exp (‖F‖ * matrixOpNorm μ * T) - 1 - ‖F‖ * matrixOpNorm μ * T := by
  obtain ⟨U, hU0, hU⟩ := rwaPropagator_exists H μ F ω T
  exact ⟨U, hU0, hU, dysonRemainder_le H μ hH F ω U hU0 hT hU⟩

/-- **The Dyson remainder of the driven propagator is second order in the drive.**
Under the hypotheses of `exists_propagator_dysonRemainder_le`, the propagator satisfies
`‖e^{iTH} U(T) - 1 - K(T)‖ ≤ (|F| ‖μ‖ T)² e^{|F| ‖μ‖ T} / 2`. -/
theorem exists_propagator_dysonRemainder_le_sq (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ)
    (ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) ∧
      matrixOpNorm (dysonRemainder H μ F ω U T) ≤
        (‖F‖ * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (‖F‖ * matrixOpNorm μ * T) := by
  obtain ⟨U, hU0, hU⟩ := rwaPropagator_exists H μ F ω T
  exact ⟨U, hU0, hU, dysonRemainder_le_sq H μ hH F ω U hU0 hT hU⟩

end Coelestis.Spectroscopy
