import Coelestis.Response.Polarizability

/-!
# AM-23 · Kramers–Heisenberg dispersion formula (proof)

Proofs of the statements in `CoelestisStatements/AMOPhysics/KramersHeisenberg.lean`, under the
same names; definitions, setting and conventions (`ħ = 1`, eigenbasis of `H₀`, absorption vertex
`D`, emission vertex `D'`) are documented there.

**Proof sketch.**
1. `z • 1 − diagonal e = diagonal (z − e n)`; off resonance every entry is nonzero, so
   `diagonal (z − e n)⁻¹` is a right inverse and hence (finite matrices) the inverse
   (`Matrix.inv_eq_right_inv`). Expanding `(A · diagonal d · B) f i = Σ_n A f n · d n · B n i` and
   `1 / (E_n − E_i − ω) = −1 / ((E_i + ω) − E_n)` gives AM-23.2.
2. Energy conservation rewrites the second denominator: `E_n − E_i + ω' = E_n − E_f + ω` (AM-23.3);
   with `f = i` the amplitude is the dynamic polarizability (AM-23.4).
3. The two `n = i` terms are `D'_ii D_ii / (−ω) + D_ii D'_ii / ω = 0` (AM-23.5).
4. For `D' = D` swapping `ω ↦ −ω` exchanges the two terms (AM-23.6); Hermiticity gives
   `D_in D_ni = |D_ni|²` and `1/(a − ω) + 1/(a + ω) = 2a/(a² − ω²)` (AM-23.7).
5. At `ω = 0`, `D'_in D_ni + D_in D'_ni = w + conj w = 2 Re w` for Hermitian `D, D'`, which is the
   RS-02 sum-over-states entry (AM-23.8, AM-23.9).
6. The reduced sum is a finite sum of `x / (a − ω) + y / (a + ω)` with nonzero denominators,
   continuous in `ω` (AM-23.10), and at `ω = 0` its value is AM-23.8 (AM-23.11).

Catalogue id AM-23 (propositions AM-23.1–AM-23.11).
-/

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The resolvent `G(z) = (z − H₀)⁻¹` of `H₀ = diagonal e`, as Mathlib's matrix inverse. -/
noncomputable def khResolvent (e : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  (z • (1 : Matrix ι ι ℂ) - diagonal fun n => (e n : ℂ))⁻¹

/-- The Kramers–Heisenberg amplitude `M_fi(ω, ω')`. -/
noncomputable def kramersHeisenberg (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ) : ℂ :=
  ∑ n, (D' f n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D f n * D' n i / ((e n - e i + ω' : ℝ) : ℂ))

/-- The dynamic (Kramers–Heisenberg) polarizability `α_{D'D}(ω)` of level `i`. -/
noncomputable def khPolarizability (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) : ℂ :=
  ∑ n, (D' i n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D i n * D' n i / ((e n - e i + ω : ℝ) : ℂ))

omit [Fintype ι] in
private theorem khShift_eq_diagonal (e : ι → ℝ) (z : ℂ) :
    z • (1 : Matrix ι ι ℂ) - diagonal (fun n => (e n : ℂ)) = diagonal fun n => z - e n := by
  ext a b; by_cases hab : a = b <;> simp [hab, diagonal]

/-- **AM-23.1 · Spectral form of the resolvent off resonance.** If `z ≠ E_n` for every `n`, the
resolvent `(z − H₀)⁻¹` is diagonal in the eigenbasis with entries `(z − E_n)⁻¹`. -/
theorem khResolvent_eq_diagonal (e : ι → ℝ) (z : ℂ) (hNonRes : ∀ n, z ≠ e n) :
    khResolvent e z = diagonal fun n => (z - e n)⁻¹ := by
  rw [khResolvent, khShift_eq_diagonal]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext n
  exact mul_inv_cancel₀ (sub_ne_zero.mpr (hNonRes n))

/-- **AM-23.2 · The amplitude as a second-order resolvent matrix element.** Off resonance,
`M_fi(ω, ω') = −⟨f| D' G(E_i + ω) D + D G(E_i − ω') D' |i⟩` with `G(z) = (z − H₀)⁻¹`. -/
theorem kramersHeisenberg_eq_resolvent (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ)
    (hNonResAbs : ∀ n, e i + ω ≠ e n) (hNonResEm : ∀ n, e i - ω' ≠ e n) :
    kramersHeisenberg e D D' i f ω ω' =
      -((D' * khResolvent e ((e i + ω : ℝ) : ℂ) * D +
          D * khResolvent e ((e i - ω' : ℝ) : ℂ) * D') f i) := by
  have hm : ∀ (A B : Matrix ι ι ℂ) (d : ι → ℂ),
      (A * diagonal d * B) f i = ∑ n, A f n * d n * B n i := by
    intro A B d; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
  rw [khResolvent_eq_diagonal e _ fun n => by exact_mod_cast hNonResAbs n,
    khResolvent_eq_diagonal e _ fun n => by exact_mod_cast hNonResEm n, Matrix.add_apply, hm, hm,
    neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, kramersHeisenberg,
    Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_
  · have : ((e n - e i - ω : ℝ) : ℂ) = -(((e i + ω : ℝ) : ℂ) - e n) := by push_cast; ring
    rw [this, div_neg, div_eq_mul_inv]; ring
  · have : ((e n - e i + ω' : ℝ) : ℂ) = -(((e i - ω' : ℝ) : ℂ) - e n) := by push_cast; ring
    rw [this, div_neg, div_eq_mul_inv]; ring

omit [DecidableEq ι] in
/-- **AM-23.3 · On-shell (Raman) form under energy conservation.** If `ω' = ω + E_i − E_f`,
`M_fi = Σ_n [D'_fn D_ni / (E_n − E_i − ω) + D_fn D'_ni / (E_n − E_f + ω)]`. -/
theorem kramersHeisenberg_onShell (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ)
    (hEnergy : ω' = ω + e i - e f) :
    kramersHeisenberg e D D' i f ω ω' =
      ∑ n, (D' f n * D n i / ((e n - e i - ω : ℝ) : ℂ) +
        D f n * D' n i / ((e n - e f + ω : ℝ) : ℂ)) := by
  subst hEnergy
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 3; ring

omit [DecidableEq ι] in
/-- **AM-23.4 · Rayleigh scattering is the dynamic polarizability.** For `f = i` (so `ω' = ω`)
the amplitude is `α_{D'D}(ω)`. -/
theorem kramersHeisenberg_rayleigh (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    kramersHeisenberg e D D' i i ω ω = khPolarizability e D D' i ω := rfl

/-- **AM-23.5 · The permanent-dipole terms cancel.** The two `n = i` terms of `α_{D'D}(ω)` sum to
zero (exactly for `ω ≠ 0`; by Lean's `x / 0 = 0` at `ω = 0`), so `α` is a sum over `n ≠ i`. -/
theorem khPolarizability_eq_sum_erase (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    khPolarizability e D D' i ω = ∑ n ∈ Finset.univ.erase i,
      (D' i n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D i n * D' n i / ((e n - e i + ω : ℝ) : ℂ)) := by
  rw [khPolarizability, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : D' i i * D i i / ((e i - e i - ω : ℝ) : ℂ) + D i i * D' i i / ((e i - e i + ω : ℝ) : ℂ)
      = 0 := by
    simp only [sub_self, zero_sub, zero_add, Complex.ofReal_neg, div_neg]
    ring
  rw [this, zero_add]

omit [DecidableEq ι] in
/-- **AM-23.6 · The polarizability is even in the frequency.** For `D' = D`, `α(−ω) = α(ω)`. -/
theorem khPolarizability_neg (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    khPolarizability e D D i (-ω) = khPolarizability e D D i ω := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [add_comm]; congr 3; ring

/-- **AM-23.7 · Real two-pole form for a Hermitian dipole.** For Hermitian `D` and
`(E_n − E_i)² ≠ ω²` for `n ≠ i`, `α(ω) = Σ_n 2 (E_n − E_i) |⟨n|D|i⟩|² / ((E_n − E_i)² − ω²)`. -/
theorem khPolarizability_eq_real (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι) (ω : ℝ)
    (hHerm : D.IsHermitian) (hNonRes : ∀ n, n ≠ i → (e n - e i) ^ 2 ≠ ω ^ 2) :
    khPolarizability e D D i ω =
      ((∑ n, 2 * (e n - e i) * Complex.normSq (D n i) / ((e n - e i) ^ 2 - ω ^ 2) : ℝ) : ℂ) := by
  rw [khPolarizability_eq_sum_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_mul, zero_div, zero_add, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hni : n ≠ i := Finset.ne_of_mem_erase hn
  have hns : D i n * D n i = (Complex.normSq (D n i) : ℂ) := by
    rw [← hHerm.apply i n, Complex.normSq_eq_conj_mul_self]; rfl
  have h1 : ((e n - e i - ω : ℝ) : ℂ) ≠ 0 := by
    norm_cast; intro h; apply hNonRes n hni; rw [show e n - e i = ω by linarith]
  have h2 : ((e n - e i + ω : ℝ) : ℂ) ≠ 0 := by
    norm_cast; intro h; apply hNonRes n hni; rw [show e n - e i = -ω by linarith]; ring
  have h3 : (((e n - e i) ^ 2 - ω ^ 2 : ℝ) : ℂ) ≠ 0 := by
    norm_cast; exact sub_ne_zero.mpr (hNonRes n hni)
  rw [hns]
  rw [div_add_div _ _ h1 h2, Complex.ofReal_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  push_cast; ring

/-- **AM-23.8 · Static value: twice the sum over states.** For Hermitian `D`,
`α(0) = 2 Σ_{n≠i} |⟨n|D|i⟩|² / (E_n − E_i)`. -/
theorem khPolarizability_zero_self (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι)
    (hHerm : D.IsHermitian) :
    khPolarizability e D D i 0 =
      ((2 * ∑ n ∈ Finset.univ.erase i, Complex.normSq (D n i) / (e n - e i) : ℝ) : ℂ) := by
  rw [khPolarizability_eq_sum_erase]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hns : D i n * D n i = (Complex.normSq (D n i) : ℂ) := by
    rw [← hHerm.apply i n, Complex.normSq_eq_conj_mul_self]; rfl
  rw [hns, sub_zero, add_zero]; ring

/-- **AM-23.9 · Static tensor is RS-02's sum-over-states polarizability.** For Hermitian dipole
components `μ_a`, `α_{μ_a μ_b}(0) = α^SOS_ab = 2 Σ_{n≠i} Re(⟨i|μ_a|n⟩⟨n|μ_b|i⟩) / (E_n − E_i)`. -/
theorem khPolarizability_zero_eq_sosPolarizability {κ : Type*} (e : ι → ℝ)
    (μ : κ → Matrix ι ι ℂ) (i : ι) (hHerm : ∀ a, (μ a).IsHermitian) (a b : κ) :
    khPolarizability e (μ b) (μ a) i 0 = (Response.sosPolarizability e μ i a b : ℂ) := by
  rw [khPolarizability_eq_sum_erase]
  simp only [Response.sosPolarizability, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : μ b i n * μ a n i = (starRingEnd ℂ) (μ a i n * μ b n i) := by
    rw [map_mul, ← hHerm a |>.apply n i, ← hHerm b |>.apply i n]
    simp [mul_comm]
  rw [hc, sub_zero, add_zero, ← add_div, Complex.add_conj]
  push_cast; ring

private theorem khTerm_continuousAt (E ω₀ : ℝ) (hNonRes : E ^ 2 ≠ ω₀ ^ 2) (x y : ℂ) :
    ContinuousAt (fun ω : ℝ => x / ((E - ω : ℝ) : ℂ) + y / ((E + ω : ℝ) : ℂ)) ω₀ := by
  have h1 : ((E - ω₀ : ℝ) : ℂ) ≠ 0 := by
    norm_cast; intro h; apply hNonRes; rw [show E = ω₀ by linarith]
  have h2 : ((E + ω₀ : ℝ) : ℂ) ≠ 0 := by
    norm_cast; intro h; apply hNonRes; rw [show E = -ω₀ by linarith]; ring
  have hc1 : Continuous fun ω : ℝ => ((E - ω : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
  have hc2 : Continuous fun ω : ℝ => ((E + ω : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
  exact (ContinuousAt.div₀ continuousAt_const hc1.continuousAt h1).add
    (ContinuousAt.div₀ continuousAt_const hc2.continuousAt h2)

/-- **AM-23.10 · Continuity away from resonances.** `α_{D'D}` is continuous at every `ω₀` with
`(E_n − E_i)² ≠ ω₀²` for all `n ≠ i` (the `n = i` terms having cancelled). -/
theorem khPolarizability_continuousAt (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω₀ : ℝ)
    (hNonRes : ∀ n, n ≠ i → (e n - e i) ^ 2 ≠ ω₀ ^ 2) :
    ContinuousAt (khPolarizability e D D' i) ω₀ := by
  have hfun : khPolarizability e D D' i = fun ω => ∑ n ∈ Finset.univ.erase i,
      (D' i n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D i n * D' n i / ((e n - e i + ω : ℝ) : ℂ)) :=
    funext (khPolarizability_eq_sum_erase e D D' i)
  rw [hfun]
  exact tendsto_finsetSum _ fun n hn =>
    khTerm_continuousAt (e n - e i) ω₀ (hNonRes n (Finset.ne_of_mem_erase hn)) _ _

/-- **AM-23.11 · Static limit.** For a non-degenerate level `i` and Hermitian `μ_a`,
`α_{μ_a μ_b}(ω) → α^SOS_ab` (RS-02) as `ω → 0`. -/
theorem tendsto_khPolarizability_static {κ : Type*} (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (i : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hNondeg : ∀ n, n ≠ i → e n ≠ e i) (a b : κ) :
    Tendsto (khPolarizability e (μ b) (μ a) i) (𝓝 0)
      (𝓝 (Response.sosPolarizability e μ i a b : ℂ)) := by
  rw [← khPolarizability_zero_eq_sosPolarizability e μ i hHerm a b]
  refine khPolarizability_continuousAt e _ _ i 0 fun n hni => ?_
  rw [ne_eq, sq_eq_sq_iff_abs_eq_abs]; simpa [sub_eq_zero] using hNondeg n hni

end Coelestis.AMOPhysics
