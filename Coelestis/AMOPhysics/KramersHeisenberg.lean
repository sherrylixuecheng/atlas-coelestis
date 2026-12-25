import Coelestis.Response.Polarizability
import Coelestis.QuantumDynamics.DysonAbsoluteConvergence

/-!
# AM-22 · Kramers–Heisenberg dispersion formula (proof)

Proofs of the statements in `CoelestisStatements/AMOPhysics/KramersHeisenberg.lean`, under the
same names; definitions, setting and conventions (`ħ = 1`, eigenbasis of `H₀`, absorption vertex
`D`, emission vertex `D'`) are documented there.

**Proof sketch.**
1. `z • 1 − diagonal e = diagonal (z − e n)`; off resonance every entry is nonzero, so
   `diagonal (z − e n)⁻¹` is a right inverse and hence (finite matrices) the inverse
   (`Matrix.inv_eq_right_inv`). Expanding `(A · diagonal d · B) f i = Σ_n A f n · d n · B n i` and
   `1 / (E_n − E_i − ω) = −1 / ((E_i + ω) − E_n)` gives AM-22.2.
2. Energy conservation rewrites the second denominator: `E_n − E_i + ω' = E_n − E_f + ω` (AM-22.3);
   with `f = i` the amplitude is the dynamic polarizability (AM-22.4).
3. The two `n = i` terms are `D'_ii D_ii / (−ω) + D_ii D'_ii / ω = 0` (AM-22.4).
4. For `D' = D` swapping `ω ↦ −ω` exchanges the two terms (AM-22.5); Hermiticity gives
   `D_in D_ni = |D_ni|²` and `1/(a − ω) + 1/(a + ω) = 2a/(a² − ω²)` (AM-22.6).
5. At `ω = 0`, `D'_in D_ni + D_in D'_ni = w + conj w = 2 Re w` for Hermitian `D, D'`, which is the
   RS-02 sum-over-states entry (AM-22.7, AM-22.8).
6. The reduced sum is a finite sum of `x / (a − ω) + y / (a + ω)` with nonzero denominators,
   continuous in `ω` (AM-22.9), and at `ω = 0` its value is AM-22.7 (AM-22.10).
7. Hermiticity of the coupling is a check of the sixteen occupation patterns (AM-22.11).
8. Entries commute with interval integrals of continuous matrix paths (a continuous linear
   functional), so the Dyson entry is `Σ_r ∫₀ᵗ A_{Fr}(s) ∫₀ˢ A_{rI}(u) du ds`. On shell
   `E_F = E_I`, and each path is `V_{Fr} V_{rI} K(E_r − E_I, t)` with
   `K(b, t) = (i/b)(t − (e^{−ibt} − 1)/(−ib))` (`integral_exp_mul_complex`). Paths with
   `V_{Fr} V_{rI} ≠ 0` are `(n,0,0)` and `(n,1,1)`, whose gaps are nonzero off resonance, and
   `K(b, t)/t → i/b`. Summing over the two families gives `i M_fi` (AM-22.12).

Catalogue id AM-22 (propositions AM-22.1–AM-22.12).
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

/-- **AM-22.1 · Spectral form of the resolvent off resonance.** If `z ≠ E_n` for every `n`, the
resolvent `(z − H₀)⁻¹` is diagonal in the eigenbasis with entries `(z − E_n)⁻¹`. -/
theorem khResolvent_eq_diagonal (e : ι → ℝ) (z : ℂ) (hNonRes : ∀ n, z ≠ e n) :
    khResolvent e z = diagonal fun n => (z - e n)⁻¹ := by
  rw [khResolvent, khShift_eq_diagonal]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext n
  exact mul_inv_cancel₀ (sub_ne_zero.mpr (hNonRes n))

/-- **AM-22.2 · The amplitude as a second-order resolvent matrix element.** Off resonance,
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
/-- **AM-22.3 · On-shell (Raman) form under energy conservation.** If `ω' = ω + E_i − E_f`,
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
/-- **AM-22.4 · Rayleigh scattering is the dynamic polarizability.** For `f = i` (so `ω' = ω`)
the amplitude is `α_{D'D}(ω)`. -/
theorem kramersHeisenberg_rayleigh (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    kramersHeisenberg e D D' i i ω ω = khPolarizability e D D' i ω := rfl

/-- **AM-22.4 · The permanent-dipole terms cancel.** The two `n = i` terms of `α_{D'D}(ω)` sum to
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
/-- **AM-22.5 · The polarizability is even in the frequency.** For `D' = D`, `α(−ω) = α(ω)`. -/
theorem khPolarizability_neg (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    khPolarizability e D D i (-ω) = khPolarizability e D D i ω := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [add_comm]; congr 3; ring

/-- **AM-22.6 · Real two-pole form for a Hermitian dipole.** For Hermitian `D` and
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

/-- **AM-22.7 · Static value: twice the sum over states.** For Hermitian `D`,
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

/-- **AM-22.8 · Static tensor is RS-02's sum-over-states polarizability.** For Hermitian dipole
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

/-- **AM-22.9 · Continuity away from resonances.** `α_{D'D}` is continuous at every `ω₀` with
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

/-- **AM-22.10 · Static limit.** For a non-degenerate level `i` and Hermitian `μ_a`,
`α_{μ_a μ_b}(ω) → α^SOS_ab` (RS-02) as `ω → 0`. -/
theorem tendsto_khPolarizability_static {κ : Type*} (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (i : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hNondeg : ∀ n, n ≠ i → e n ≠ e i) (a b : κ) :
    Tendsto (khPolarizability e (μ b) (μ a) i) (𝓝 0)
      (𝓝 (Response.sosPolarizability e μ i a b : ℂ)) := by
  rw [← khPolarizability_zero_eq_sosPolarizability e μ i hHerm a b]
  refine khPolarizability_continuousAt e _ _ i 0 fun n hni => ?_
  rw [ne_eq, sq_eq_sq_iff_abs_eq_abs]; simpa [sub_eq_zero] using hNondeg n hni

section Amplitude

open scoped Matrix.Norms.Operator

/-- Atom level, occupation of the incoming mode, occupation of the outgoing mode. -/
abbrev KHState (ι : Type*) := ι × Bool × Bool

/-- Energy `E_n + a ω + b ω'` of the uncoupled atom and photon modes, `ħ = 1`. -/
noncomputable def khFreeEnergy (e : ι → ℝ) (ω ω' : ℝ) (s : KHState ι) : ℝ :=
  e s.1 + (if s.2.1 then ω else 0) + (if s.2.2 then ω' else 0)

/-- Dipole coupling `D a + D† a† + D' a'† + D'† a'` between occupations `0` and `1`: `D` absorbs
the incoming photon, `D'` emits the outgoing one. It contains the rotating and the counter-rotating
terms. -/
noncomputable def khPhotonCoupling (D D' : Matrix ι ι ℂ) : Matrix (KHState ι) (KHState ι) ℂ :=
  Matrix.of fun s t => match s, t with
    | (m, false, q), (n, true, q') => if q = q' then D m n else 0
    | (m, true, q), (n, false, q') => if q = q' then star (D n m) else 0
    | (m, _, true), (n, _, false) => D' m n
    | (m, _, false), (n, _, true) => star (D' n m)
    | _, _ => 0

omit [Fintype ι] [DecidableEq ι] in
/-- **AM-22.11 · The two-mode dipole coupling is Hermitian.** -/
theorem khPhotonCoupling_isHermitian (D D' : Matrix ι ι ℂ) :
    (khPhotonCoupling D D').IsHermitian := by
  ext ⟨m, a, b⟩ ⟨n, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [khPhotonCoupling, Matrix.conjTranspose_apply]

/-- Generator `−i V_I(t)` of the interaction picture, `V_I(t)_{sr} = e^{i(E_s − E_r)t} V_{sr}`. -/
noncomputable def khInteraction (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (ω ω' t : ℝ) :
    Matrix (KHState ι) (KHState ι) ℂ :=
  Matrix.of fun s r => -Complex.I *
    Complex.exp (Complex.I * (((khFreeEnergy e ω ω' s - khFreeEnergy e ω ω' r) * t : ℝ) : ℂ)) *
    khPhotonCoupling D D' s r

/-- Second-order time-ordered kernel for one intermediate state with gap `b`. -/
private noncomputable def khKernel (b t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (-Complex.I * Complex.exp (Complex.I * ((-b * s : ℝ) : ℂ))) *
    ∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ)))

private theorem khKernel_eq (b t : ℝ) (hb : b ≠ 0) :
    khKernel b t = Complex.I / b *
      (t - (Complex.exp (-Complex.I * b * t) - 1) / (-Complex.I * b)) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hIb : Complex.I * b ≠ 0 := mul_ne_zero Complex.I_ne_zero hb'
  have hIb' : -Complex.I * b ≠ 0 := by simpa [neg_mul] using hIb
  have hinner : ∀ s : ℝ, (∫ r in (0 : ℝ)..s,
      (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ)))) =
      -Complex.I * ((Complex.exp (Complex.I * b * s) - 1) / (Complex.I * b)) := by
    intro s
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := integral_exp_mul_complex (a := 0) (b := s) hIb
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Complex.ofReal_mul]
    ring_nf
  have hpt : ∀ s : ℝ, (-Complex.I * Complex.exp (Complex.I * ((-b * s : ℝ) : ℂ))) *
      (∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ)))) =
      Complex.I / b * (1 - Complex.exp (-Complex.I * b * s)) := by
    intro s
    rw [hinner s]
    have hexp : Complex.exp (Complex.I * ((-b * s : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * b * s) := by
      congr 1; push_cast; ring
    have hmul : Complex.exp (-Complex.I * b * s) * Complex.exp (Complex.I * b * s) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * b * s + Complex.I * b * s = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [hexp]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -Complex.I * Complex.exp (-Complex.I * b * s) *
          (-Complex.I * ((Complex.exp (Complex.I * b * s) - 1) / (Complex.I * b)))
        = (Complex.I * Complex.I) * (Complex.exp (-Complex.I * b * s) *
            Complex.exp (Complex.I * b * s) - Complex.exp (-Complex.I * b * s)) /
            (Complex.I * b) := by ring
      _ = Complex.I / b * (1 - Complex.exp (-Complex.I * b * s)) := by
          rw [hmul, hI2]
          field_simp
          ring_nf
          rw [Complex.I_sq]
          ring
  unfold khKernel
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const ((by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (-Complex.I * b * s)).intervalIntegrable 0 t)]
  rw [integral_exp_mul_complex hIb']
  simp

private theorem tendsto_khKernel_div (b : ℝ) (hb : b ≠ 0) :
    Tendsto (fun t : ℝ => khKernel b t / t) atTop (𝓝 (Complex.I / b)) := by
  have hev : (fun t : ℝ => Complex.I / b * (1 - (Complex.exp (-Complex.I * b * t) - 1) /
      (-Complex.I * b) * (t : ℂ)⁻¹)) =ᶠ[atTop] fun t : ℝ => khKernel b t / t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [khKernel_eq b t hb, mul_div_assoc]
    congr 1
    rw [sub_div (t : ℂ), div_self ht', div_eq_mul_inv _ (t : ℂ)]
  have hbound : Tendsto (fun t : ℝ => (Complex.exp (-Complex.I * b * t) - 1) /
      (-Complex.I * b) * (t : ℂ)⁻¹) atTop (𝓝 0) := by
    have hnorm : ∀ t : ℝ, 0 < t → ‖(Complex.exp (-Complex.I * b * t) - 1) /
        (-Complex.I * b) * (t : ℂ)⁻¹‖ ≤ (2 / |b|) / t := by
      intro t ht
      have hexp : ‖Complex.exp (-Complex.I * b * t)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hnum : ‖Complex.exp (-Complex.I * b * t) - 1‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (-Complex.I * b * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hexp]; norm_num
      have hden : ‖-Complex.I * (b : ℂ)‖ = |b| := by simp
      rw [norm_mul, norm_div, norm_inv, hden, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        div_eq_mul_inv _ t]
      gcongr
    have hc : Tendsto (fun t : ℝ => (2 / |b|) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact hnorm t ht
  have hlim := (tendsto_const_nhds (x := (1 : ℂ))).sub hbound |>.const_mul (Complex.I / b)
  rw [sub_zero, mul_one] at hlim
  exact hlim.congr' hev

private theorem khEntry_intervalIntegral {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℝ → Matrix κ κ ℂ) (hM : Continuous M) (a b : ℝ) (x y : κ) :
    (∫ s in a..b, M s) x y = ∫ s in a..b, M s x y := by
  let L₀ : Matrix κ κ ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun N => N x y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (LinearMap.toContinuousLinearMap L₀).intervalIntegral_comp_comm
    (hM.intervalIntegrable (μ := MeasureTheory.volume) a b)
  exact h.symm

private theorem khPair (x y : ℂ) (β γ t : ℝ) (h : β = -γ) :
    (∫ s in (0 : ℝ)..t, (-Complex.I * Complex.exp (Complex.I * ((β * s : ℝ) : ℂ)) * x) *
      ∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ)) * y)) =
      x * y * khKernel γ t := by
  subst h
  unfold khKernel
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [intervalIntegral.integral_mul_const]
  ring

/-- **AM-22.12 · Kramers–Heisenberg sum as the second-order scattering amplitude.** On the energy
shell `ω' = ω + E_i − E_f` and off resonance, the second-order time-ordered Dyson amplitude for
`|i; one photon ω⟩ → |f; one photon ω'⟩`, divided by `t`, tends to `i M_fi(ω, ω')` as `t → ∞`. -/
theorem tendsto_secondOrderAmplitude_kramersHeisenberg (e : ι → ℝ) (D D' : Matrix ι ι ℂ)
    (i f : ι) (ω ω' : ℝ) (hEnergy : ω' = ω + e i - e f)
    (hNonResAbs : ∀ n, e i + ω ≠ e n) (hNonResEm : ∀ n, e i - ω' ≠ e n) :
    Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
          (f, false, true) (i, true, false) / (t : ℂ)) atTop
      (𝓝 (Complex.I * kramersHeisenberg e D D' i f ω ω')) := by
  set E := khFreeEnergy e ω ω' with hE
  set V := khPhotonCoupling D D' with hV
  set A := khInteraction e D D' ω ω' with hA
  have hAentry : ∀ s u v, A s u v = -Complex.I *
      Complex.exp (Complex.I * (((E u - E v) * s : ℝ) : ℂ)) * V u v := fun _ _ _ => rfl
  have hAcont : Continuous A := by
    refine continuous_matrix fun u v => ?_
    simp only [hAentry]
    fun_prop
  have hFI : E (f, false, true) = E (i, true, false) := by
    simp only [hE, khFreeEnergy]; simp; rw [hEnergy]; ring
  have h1 : ∀ s, QuantumDynamics.dysonOrderedTerm A 1 s = ∫ r in (0 : ℝ)..s, A r := by
    intro s; simp [QuantumDynamics.dysonOrderedTerm]
  have hD1 := QuantumDynamics.continuous_dysonOrderedTerm A hAcont 1
  have hc2 : ∀ t : ℝ, QuantumDynamics.dysonOrderedTerm A 2 t (f, false, true) (i, true, false) =
      ∑ r, V (f, false, true) r * V r (i, true, false) * khKernel (E r - E (i, true, false)) t := by
    intro t
    change (∫ s in (0 : ℝ)..t, A s * QuantumDynamics.dysonOrderedTerm A 1 s)
      (f, false, true) (i, true, false) = _
    rw [khEntry_intervalIntegral (fun s => A s * QuantumDynamics.dysonOrderedTerm A 1 s)
      (hAcont.mul hD1)]
    simp_rw [Matrix.mul_apply]
    have hint : ∀ r ∈ (Finset.univ : Finset (KHState ι)), IntervalIntegrable
        (fun s => A s (f, false, true) r * QuantumDynamics.dysonOrderedTerm A 1 s r
          (i, true, false)) MeasureTheory.volume 0 t := fun r _ =>
      (Continuous.mul (hAcont.matrix_elem (f, false, true) r)
        (hD1.matrix_elem r (i, true, false))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [h1, khEntry_intervalIntegral _ hAcont, hAentry]
    exact khPair _ _ _ _ t (by rw [hFI]; ring)
  have hgap : ∀ r, V (f, false, true) r * V r (i, true, false) ≠ 0 →
      E r - E (i, true, false) ≠ 0 := by
    rintro ⟨n, a, b⟩ hz
    cases a <;> cases b <;> simp [hV, khPhotonCoupling] at hz ⊢
    · simp only [hE, khFreeEnergy]; simp
      intro h; exact hNonResAbs n (by linarith)
    · simp only [hE, khFreeEnergy]; simp
      intro h; exact hNonResEm n (by linarith)
  have hterm : ∀ r, Tendsto (fun t : ℝ =>
      V (f, false, true) r * V r (i, true, false) * khKernel (E r - E (i, true, false)) t / t)
      atTop (𝓝 (V (f, false, true) r * V r (i, true, false) *
        (Complex.I / ((E r - E (i, true, false) : ℝ) : ℂ)))) := by
    intro r
    by_cases hz : V (f, false, true) r * V r (i, true, false) = 0
    · simp [hz]
    · simpa [mul_div_assoc] using
        (tendsto_khKernel_div _ (hgap r hz)).const_mul (V (f, false, true) r * V r (i, true, false))
  have hsum := tendsto_finsetSum Finset.univ fun r _ => hterm r
  have hfun : (fun t : ℝ => QuantumDynamics.dysonOrderedTerm A 2 t (f, false, true)
      (i, true, false) / (t : ℂ)) = fun t : ℝ => ∑ r, V (f, false, true) r * V r (i, true, false) *
        khKernel (E r - E (i, true, false)) t / t := by
    funext t; rw [hc2, Finset.sum_div]
  rw [hfun]
  convert hsum using 2
  rw [kramersHeisenberg, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Fintype.sum_prod_type, hV, khPhotonCoupling, hE, khFreeEnergy]
  ring_nf

end Amplitude

end Coelestis.AMOPhysics
