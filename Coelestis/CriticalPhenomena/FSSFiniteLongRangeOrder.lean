import Mathlib
import Coelestis.CriticalPhenomena.FSSFourierInfrared

/-!
# CP-18 · Finite-volume long-range order from the Fourier infrared bound

**Theory.** Fröhlich–Simon–Spencer long-range order in finite volume. On the periodic box
`V = (ZMod L)^d`, the Fourier characters `x ↦ exp(iθ_p(x))` are orthogonal, so the Plancherel
identity `Σ_p Σ_k |Σ_x e^{iθ_p(x)} φ_x^k|² = |V| Σ_x Σ_k (φ_x^k)²` holds for every field
`φ : V → ℝ^N`; for unit spins the right side is `|V|²`. Taking the Gibbs expectation,
splitting off the zero mode `p = 0` and bounding every nonzero mode by the Fourier infrared
bound (CP-62) gives a lower bound on the squared magnetisation:
`E[Σ_k (Σ_x σ_x^k)²] / |V|² ≥ 1 - (N/|V|) Σ_{p ≠ 0} (2/β)/λ_p`.

**Setting and assumptions.** Vertex set `V = (ZMod L)^d` with `L` even and nonzero;
coupling `fssLROTorusCoupling β` (`β` on nearest-neighbour pairs, `0` otherwise) with
`β > 0`; a single-spin space `S` with a finite nonzero a priori measure `μ₀`; a measurable
spin map `σ : S → ℝ^N` taking values on the unit sphere, `Σ_k (σ s k)² = 1` for every `s`
(explicit hypothesis `hUnit`). The definitions `fssLROGibbsIntegral`, `fssLROTorusCoupling`,
`fssLROGibbsMeasure`, `fssLROPairing`, `fssLROAngle` and `fssLROEigenvalue` repeat, under new
names and with identical bodies, those of `FSSFourierInfrared` (CP-62). The phase is
`θ_p(x) = 2π ⟨p, x⟩.val / L` with `⟨p, x⟩ = Σ_j p_j x_j ∈ ZMod L`.

**Results.**
* `fssLRO_characterSum`: `Σ_p exp(iθ_p(z)) = |V|` if `z = 0` and `0` otherwise.
* `fssLRO_plancherel`: the Plancherel identity for a vector-valued field.
* `fssLRO_plancherel_unit`: for unit-length fields the Plancherel sum is `|V|²`.
* `fssTorusGibbs_magnetisation_lower`: `|V|² - N |V| Σ_{p≠0} (2/β)/λ_p ≤ E[Σ_k (Σ_x σ_x^k)²]`.
* `fssTorusGibbs_longRangeOrder`: the same bound divided by `|V|²`.
* `fssLRO_rhs_pos`: the right side `1 - (N/|V|) Σ_{p≠0} (2/β)/λ_p` is positive as soon as
  `β > 2N (1/|V|) Σ_{p≠0} 1/λ_p`.

**Proof sketch.** `exp(iθ(a))` is Mathlib's standard additive character `ZMod.stdAddChar`;
`p ↦ exp(iθ_p(z))` is an additive character of `(ZMod L)^d`, nontrivial for `z ≠ 0`, so its
sum vanishes. Expanding `|S_p|² = S_p conj S_p` and summing over `p` gives Plancherel. The
long-range order bound integrates Plancherel against the (probability) Gibbs measure,
isolates `p = 0`, and applies the CP-62 bound `E|Ŝ_p^k|² ≤ (2/β)/λ_p |V|` for `p ≠ 0`.

**Not covered.** The thermodynamic limit (uniformity of `(1/|V|) Σ_{p≠0} 1/λ_p` in `L` for
`d ≥ 3`, its convergence to a lattice Green's-function integral, and the existence of an
infinite-volume Gibbs state with spontaneous magnetisation), odd `L`, and spins off the unit
sphere.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Inhomogeneous Gibbs integral, identical to `fssFIGibbsIntegral`. -/
noncomputable def fssLROGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on `(ZMod L)^d`, identical to `fssFITorusCoupling`. -/
noncomputable def fssLROTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Normalised Gibbs measure, identical to `fssFIGibbsMeasure`. -/
noncomputable def fssLROGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssLROGibbsIntegral μ₀ σ J 0)

/-- The pairing `⟨p, x⟩ = Σ_j p_j x_j` in `ZMod L`, identical to `fssFIPairing`. -/
def fssLROPairing (p x : Fin d → ZMod L) : ZMod L := ∑ j, p j * x j

/-- The angle `2π a.val / L`, identical to `fssFIAngle`. -/
noncomputable def fssLROAngle (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / L

open Classical in
/-- Eigenvalue of the oriented-bond Laplacian at momentum `p`, identical to
`fssFIEigenvalue`. -/
noncomputable def fssLROEigenvalue [NeZero L] (p : Fin d → ZMod L) : ℝ :=
  ∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
    2 * (1 - Real.cos (fssLROAngle (fssLROPairing p z))) else 0

private theorem fssLRO_exp_eq [NeZero L] (a : ZMod L) :
    Complex.exp (↑(fssLROAngle a) * Complex.I) = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, fssLROAngle]
  congr 1
  push_cast
  ring

private theorem fssLRO_exp_mul_conj [NeZero L] (a b : ZMod L) :
    Complex.exp (↑(fssLROAngle a) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp (↑(fssLROAngle b) * Complex.I)) =
      Complex.exp (↑(fssLROAngle (a - b)) * Complex.I) := by
  rw [fssLRO_exp_eq, fssLRO_exp_eq, fssLRO_exp_eq, ZMod.stdAddChar_apply,
    ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- The pairing `p ↦ ⟨p, z⟩` as an additive homomorphism. -/
private def fssLROPairingHom (z : Fin d → ZMod L) : (Fin d → ZMod L) →+ ZMod L where
  toFun p := fssLROPairing p z
  map_zero' := by simp [fssLROPairing]
  map_add' p q := by simp [fssLROPairing, add_mul, Finset.sum_add_distrib]

private theorem fssLRO_pairing_sub (p x y : Fin d → ZMod L) :
    fssLROPairing p x - fssLROPairing p y = fssLROPairing p (x - y) := by
  simp [fssLROPairing, mul_sub, Finset.sum_sub_distrib]

/-- Orthogonality of characters: `Σ_p exp(iθ_p(z)) = |V|·[z = 0]`. -/
theorem fssLRO_characterSum [NeZero L] (z : Fin d → ZMod L) :
    (∑ p : Fin d → ZMod L, Complex.exp (↑(fssLROAngle (fssLROPairing p z)) * Complex.I)) =
      if z = 0 then (Fintype.card (Fin d → ZMod L) : ℂ) else 0 := by
  classical
  simp_rw [fssLRO_exp_eq]
  let ψ : AddChar (Fin d → ZMod L) ℂ := ZMod.stdAddChar.compAddMonoidHom (fssLROPairingHom z)
  have hψ : ∀ p, ψ p = ZMod.stdAddChar (fssLROPairing p z) := fun p => rfl
  simp_rw [← hψ]
  split_ifs with hz
  · subst hz
    have h1 : ∀ p, ψ p = 1 := fun p => by rw [hψ]; simp [fssLROPairing]
    simp [h1]
  · obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz (funext hcon)
    apply AddChar.sum_eq_zero_of_ne_one
    intro h1
    have h2 := DFunLike.congr_fun h1 (Pi.single j 1)
    rw [hψ, one_apply] at h2
    have hp : fssLROPairing (Pi.single j 1) z = z j := by
      simp [fssLROPairing, Pi.single_apply]
    rw [hp, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := L))] at h2
    exact hj (ZMod.injective_stdAddChar h2)

/-- Plancherel identity on the torus for a field `φ : V → ℝ^N`:
`Σ_p Σ_k |Σ_x e^{iθ_p(x)} φ_x^k|² = |V| Σ_x Σ_k (φ_x^k)²`. -/
theorem fssLRO_plancherel [NeZero L] {N : ℕ} (φ : (Fin d → ZMod L) → Fin N → ℝ) :
    (∑ p : Fin d → ZMod L, ∑ k, ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) *
        Complex.I) * (φ x k : ℂ)‖ ^ 2) =
      Fintype.card (Fin d → ZMod L) * ∑ x, ∑ k, φ x k ^ 2 := by
  classical
  have hscalar : ∀ ψ : (Fin d → ZMod L) → ℝ,
      (∑ p : Fin d → ZMod L, ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) *
        Complex.I) * (ψ x : ℂ)‖ ^ 2) = Fintype.card (Fin d → ZMod L) * ∑ x, ψ x ^ 2 := by
    intro ψ
    apply Complex.ofReal_injective
    have hns : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
      intro w
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexp : ∀ p : Fin d → ZMod L,
        ((‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) * Complex.I) * (ψ x : ℂ)‖ ^ 2
          : ℝ) : ℂ) = ∑ x, ∑ y, (ψ x : ℂ) * ψ y *
            Complex.exp (↑(fssLROAngle (fssLROPairing p (x - y))) * Complex.I) := by
      intro p
      rw [hns, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← fssLRO_pairing_sub, ← fssLRO_exp_mul_conj]
      ring
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun p _ => hexp p]
    calc _ = ∑ x : Fin d → ZMod L, ∑ y : Fin d → ZMod L, (ψ x : ℂ) * ψ y *
          ∑ p : Fin d → ZMod L,
            Complex.exp (↑(fssLROAngle (fssLROPairing p (x - y))) * Complex.I) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ x : Fin d → ZMod L, (ψ x : ℂ) * ψ x * Fintype.card (Fin d → ZMod L) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [fssLRO_characterSum, sub_eq_zero]
          simp
      _ = _ := by
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  calc _ = ∑ k, ∑ p : Fin d → ZMod L, ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) *
        Complex.I) * (φ x k : ℂ)‖ ^ 2 := Finset.sum_comm
    _ = ∑ k, (Fintype.card (Fin d → ZMod L) : ℝ) * ∑ x, φ x k ^ 2 :=
        Finset.sum_congr rfl fun k _ => hscalar fun x => φ x k
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- Sum rule for unit-length fields: the Plancherel sum equals `|V|²`. -/
theorem fssLRO_plancherel_unit [NeZero L] {N : ℕ} (φ : (Fin d → ZMod L) → Fin N → ℝ)
    (hUnit : ∀ x, ∑ k, φ x k ^ 2 = 1) :
    (∑ p : Fin d → ZMod L, ∑ k, ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) *
        Complex.I) * (φ x k : ℂ)‖ ^ 2) =
      (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  rw [fssLRO_plancherel, Finset.sum_congr rfl fun x _ => hUnit x]
  simp [sq]

/-- Finite-volume long-range order, unnormalised:
`|V|² - N |V| Σ_{p≠0} (2/β)/λ_p ≤ E[Σ_k (Σ_x σ_x^k)²]` for unit spins. -/
theorem fssTorusGibbs_magnetisation_lower [NeZero L] (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 - N * Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p ≤
      ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂(fssLROGibbsMeasure μ₀ σ (fssLROTorusCoupling β)) := by
  classical
  set V := Fintype.card (Fin d → ZMod L) with hV
  set μ := fssLROGibbsMeasure μ₀ σ (fssLROTorusCoupling (d := d) (L := L) β) with hμ
  have hJ : ∀ x y : Fin d → ZMod L, 0 ≤ fssGDTorusCoupling β x y := by
    intro x y; unfold fssGDTorusCoupling; split_ifs <;> linarith
  have : IsProbabilityMeasure μ := fssGDGibbsMeasure_isProbability μ₀ hσm _ hJ
  have hσb : ∃ c, ∀ s k, |σ s k| ≤ c := ⟨1, fun s k => by
    rw [← sq_le_one_iff_abs_le_one]
    calc σ s k ^ 2 ≤ ∑ k', σ s k' ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (σ s i)) (Finset.mem_univ k)
      _ = 1 := hUnit s⟩
  let F : (Fin d → ZMod L) → Fin N → ((Fin d → ZMod L) → S) → ℝ := fun p k ω =>
    ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) * Complex.I) * (σ (ω x) k : ℂ)‖ ^ 2
  have hpt : ∀ ω, ∑ p, ∑ k, F p k ω = (V : ℝ) ^ 2 := fun ω =>
    fssLRO_plancherel_unit (fun x k => σ (ω x) k) fun x => hUnit _
  have hF0 : ∀ p k ω, 0 ≤ F p k ω := fun p k ω => sq_nonneg _
  have hmx : ∀ x k, Measurable fun ω : (Fin d → ZMod L) → S => σ (ω x) k := fun x k =>
    (measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply x))
  have hint : ∀ p k, Integrable (F p k) μ := by
    intro p k
    have hmeas : Measurable (F p k) := by
      have := fun x => Complex.measurable_ofReal.comp (hmx x k)
      simp only [F]
      fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((V : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 p k ω), ← hpt ω]
    calc F p k ω ≤ ∑ k', F p k' ω :=
          Finset.single_le_sum (fun i _ => hF0 p i ω) (Finset.mem_univ k)
      _ ≤ ∑ p', ∑ k', F p' k' ω :=
          Finset.single_le_sum (f := fun p' => ∑ k', F p' k' ω)
            (fun i _ => Finset.sum_nonneg fun j _ => hF0 i j ω) (Finset.mem_univ p)
  have hzero : ∀ k ω, F 0 k ω = (∑ x, σ (ω x) k) ^ 2 := by
    intro k ω
    simp only [F, fssLROPairing, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    simp [fssLROAngle, ← Complex.ofReal_sum, Complex.norm_real]
  have htot : ∑ p, ∑ k, ∫ ω, F p k ω ∂μ = (V : ℝ) ^ 2 := by
    calc _ = ∑ p, ∫ ω, ∑ k, F p k ω ∂μ :=
          Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun k _ => hint p k).symm
      _ = ∫ ω, ∑ p, ∑ k, F p k ω ∂μ := (integral_finsetSum _ fun p _ =>
          integrable_finsetSum _ fun k _ => hint p k).symm
      _ = _ := by simp_rw [hpt]; simp
  have hir : ∀ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), ∀ k,
      ∫ ω, F p k ω ∂μ ≤ 2 / β / fssLROEigenvalue p * V := fun p hp k =>
    fssTorusGibbs_fourierSecondMoment_le hEven μ₀ hσm hσb hβ k (Finset.ne_of_mem_erase hp)
  have hrest : ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), ∑ k, ∫ ω, F p k ω ∂μ ≤
      N * V * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    refine (Finset.sum_le_sum fun k _ => hir p hp k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hz : ∑ k, ∫ ω, F 0 k ω ∂μ = ∫ ω, ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun k _ => hint 0 k]
    simp_rw [hzero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at htot
  linarith

/-- Finite-volume long-range order:
`E[Σ_k (Σ_x σ_x^k)²] / |V|² ≥ 1 - (N/|V|) Σ_{p≠0} (2/β)/λ_p` for unit spins. -/
theorem fssTorusGibbs_longRangeOrder [NeZero L] (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    1 - N / Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂(fssLROGibbsMeasure μ₀ σ (fssLROTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  have hV : (0 : ℝ) < (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
    have := Fintype.card_pos (α := Fin d → ZMod L)
    positivity
  have hlow := fssTorusGibbs_magnetisation_lower (d := d) hEven μ₀ hσm hUnit hβ
  rw [le_div_iff₀ hV]
  have hV0 : (Fintype.card (Fin d → ZMod L) : ℝ) ≠ 0 := by positivity
  calc _ = (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 - N * Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p := by
        field_simp
    _ ≤ _ := hlow

/-- The long-range order bound is nontrivial for large `β`: if
`β > 2N (1/|V|) Σ_{p≠0} 1/λ_p` then `1 - (N/|V|) Σ_{p≠0} (2/β)/λ_p > 0`. -/
theorem fssLRO_rhs_pos [NeZero L] {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hLarge : 2 * N / Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssLROEigenvalue p < β) :
    0 < 1 - N / Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p := by
  have hsum : (∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p) =
      2 / β * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssLROEigenvalue p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hrw : (N : ℝ) / Fintype.card (Fin d → ZMod L) *
      ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p =
      2 * N / Fintype.card (Fin d → ZMod L) *
        (∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssLROEigenvalue p) / β := by
    rw [hsum]; ring
  rw [hrw, sub_pos, div_lt_one hβ]
  exact hLarge

end Coelestis.CriticalPhenomena
