import CoelestisShared.RealElementary
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# BS-18 · Dirac points of the nearest-neighbour honeycomb tight-binding model (proof)

Proofs of the statements in `CoelestisStatements/SolidElectronic/GrapheneDiracPoints.lean`, under
the same names. Catalogue id BS-18.

**Theory.** Wallace's nearest-neighbour tight-binding model of a graphite (graphene) sheet. The
honeycomb lattice has two carbon sites A and B per cell; each A site has three B neighbours at

  `δ₁ = a(1/2, √3/2)`, `δ₂ = a(1/2, −√3/2)`, `δ₃ = a(−1, 0)`,

with `a` the carbon–carbon distance. With one π orbital per site, hopping `t` between nearest
neighbours and zero on-site energy, the Bloch Hamiltonian on the (A, B) orbitals is

  `H(k) = [[0, t f(k)], [t conj f(k), 0]]`,   `f(k) = ∑ⱼ exp(i k·δⱼ)`,

whose eigenvalues are `E±(k) = ±t |f(k)|`. The two bands touch exactly where `f(k) = 0`, which
happens exactly at the Brillouin-zone corners `K = (2π/(3a), 2π/(3√3 a))` and
`K' = (2π/(3a), −2π/(3√3 a))` modulo the reciprocal lattice `Λ* = ℤb₁ + ℤb₂`,
`b₁ = (2π/(3a), 2π/(√3 a))`, `b₂ = (2π/(3a), −2π/(√3 a))`. Near either corner
`|f(K + q)| = (3a/2)|q| + O(|q|²)`, so the bands form Dirac cones `E± ≈ ±(3ta/2)|q|` with velocity
`v = 3ta/2` (in units `ħ = 1`).

**Setting and conventions.** Wavevectors are coordinate pairs `k = (k₁, k₂) : ℝ × ℝ` (Cartesian
components; `k·δ = k₁δ₁ + k₂δ₂`), and `|q|` is written out as `√(q₁² + q₂²)` (we do not use the
sup norm of `ℝ × ℝ`). Units `ħ = 1`. Hopping `t` is real; the sign convention is `H_AB = +t f`.
Assumptions are explicit hypotheses: `t > 0` where the bands are compared (for `t = 0` they touch
everywhere), `a ≠ 0` for the location of the zeros and `a > 0`, `t ≥ 0` for the dispersion bounds.
The eigenvalues are stated through the characteristic polynomial and `det (H − μ)`, as in BS-03,
rather than Mathlib's unordered `Matrix.IsHermitian.eigenvalues`.

**Results.**
* `H(k)` is Hermitian, `charpoly H(k) = (X + t|f(k)|)(X − t|f(k)|)`, and `det (H(k) − μ) = 0` iff
  `μ = ±t|f(k)|`; for `t > 0` the bands touch iff `f(k) = 0`.
* `f(K) = f(K') = 0`, and `f(k) = 0` iff `k − K ∈ Λ*` or `k − K' ∈ Λ*` (the zeros are exactly
  the zone corners); hence the bands touch exactly there.
* Explicit linear-dispersion bounds `| |f(K + q)| − (3a/2)|q| | ≤ 3a²|q|²` and the same at `K'`;
  for the upper band `| E₊(K + q) − (3ta/2)|q| | ≤ 3ta²|q|²` (the lower band is `−E₊`).

**Not covered here.** Next-nearest-neighbour hopping `t'` and overlap (which break the
electron–hole symmetry), the Berry phase `±π` of the Dirac cones, the Dirac (Weyl) effective
Hamiltonian `v σ·q` as an operator statement, the interlayer coupling of three-dimensional
graphite, the derivation of the Bloch block from the lattice Hamiltonian
(SS-04 is a conceptual dependency only), and spin or spin–orbit coupling.

**Proof sketch.** `H(k)` has trace `0` and determinant `−t² f conj f = −t²|f|²`, so its
characteristic polynomial is `X² − t²|f|²`. Factoring out `exp(i k·δ₃)` gives
`f(k) = exp(i k·δ₃) (1 + e^{iα} + e^{iβ})` with `α = k·(δ₁ − δ₃)`, `β = k·(δ₂ − δ₃)`. Three unit
complex numbers `1, z, w` sum to zero only if `Re z = −1/2`, hence `{z, w} = {ω, conj ω}` with
`ω = e^{2πi/3}`; so `f(k) = 0` iff `(α, β) ≡ (2π/3, 4π/3)` or `(4π/3, 2π/3)` mod `2π`. Since
`bᵢ·aⱼ = 2π δᵢⱼ` for the lattice vectors `a₁ = δ₁ − δ₃`, `a₂ = δ₂ − δ₃`, these are exactly
`k ∈ K' + Λ*` and `k ∈ K + Λ*`. For the cone, `exp(iK·δⱼ) = (ω, 1, conj ω)` and
`ω + 1 + conj ω = 0`, so `f(K + q) − i(ω x₁ + x₂ + conj ω x₃) = ∑ⱼ cⱼ (e^{ixⱼ} − 1 − ixⱼ)` with
`xⱼ = q·δⱼ`; each term is at most `2xⱼ²` and `∑ xⱼ² = (3a²/2)|q|²`, while the linear term has
modulus `(3a/2)|q|`. The `K'` case follows from the reflection `f(k₁, −k₂) = f(k₁, k₂)`.
-/

namespace Coelestis.SolidElectronic

open Complex Polynomial

/-- The three nearest-neighbour vectors `δ₁ = a(1/2, √3/2)`, `δ₂ = a(1/2, −√3/2)`,
`δ₃ = a(−1, 0)` from an A site to its B neighbours; `a` is the carbon–carbon distance. -/
noncomputable def honeycombBondVector (a : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(a / 2, Real.sqrt 3 * a / 2), (a / 2, -(Real.sqrt 3 * a / 2)), (-a, 0)]

/-- The structure factor `f(k) = ∑ⱼ exp(i k·δⱼ)` of the three nearest-neighbour bonds. -/
noncomputable def honeycombStructureFactor (a : ℝ) (k : ℝ × ℝ) : ℂ :=
  ∑ j, exp (I * ((k.1 * (honeycombBondVector a j).1 + k.2 * (honeycombBondVector a j).2 : ℝ) : ℂ))

/-- The nearest-neighbour Bloch Hamiltonian `H(k) = [[0, t f(k)], [t conj f(k), 0]]` on the two
sublattice orbitals (A, B), with real hopping `t` and zero on-site energy. -/
noncomputable def honeycombHamiltonian (t a : ℝ) (k : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (t : ℂ) * honeycombStructureFactor a k; (t : ℂ) * star (honeycombStructureFactor a k), 0]

/-- The upper (π*) band `E₊(k) = t |f(k)|`. -/
noncomputable def honeycombUpperBand (t a : ℝ) (k : ℝ × ℝ) : ℝ :=
  t * ‖honeycombStructureFactor a k‖

/-- The lower (π) band `E₋(k) = −t |f(k)|`. -/
noncomputable def honeycombLowerBand (t a : ℝ) (k : ℝ × ℝ) : ℝ :=
  -(t * ‖honeycombStructureFactor a k‖)

/-- The zone corner `K = (2π/(3a), 2π/(3√3 a))`. -/
noncomputable def diracK (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), 2 * Real.pi / (3 * Real.sqrt 3 * a))

/-- The zone corner `K' = (2π/(3a), −2π/(3√3 a))`. -/
noncomputable def diracK' (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), -(2 * Real.pi / (3 * Real.sqrt 3 * a)))

/-- The reciprocal primitive vector `b₁ = (2π/(3a), 2π/(√3 a))`, dual to the lattice vectors
`a₁ = δ₁ − δ₃ = a(3/2, √3/2)` and `a₂ = δ₂ − δ₃ = a(3/2, −√3/2)`: `b₁·a₁ = 2π`, `b₁·a₂ = 0`. -/
noncomputable def honeycombReciprocalVector₁ (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), 2 * Real.pi / (Real.sqrt 3 * a))

/-- The reciprocal primitive vector `b₂ = (2π/(3a), −2π/(√3 a))`: `b₂·a₁ = 0`, `b₂·a₂ = 2π`. -/
noncomputable def honeycombReciprocalVector₂ (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), -(2 * Real.pi / (Real.sqrt 3 * a)))

/-- The reciprocal lattice `{m b₁ + n b₂ | m, n ∈ ℤ}`. -/
def honeycombReciprocalLattice (a : ℝ) : Set (ℝ × ℝ) :=
  {G | ∃ m n : ℤ,
    G = (m : ℝ) • honeycombReciprocalVector₁ a + (n : ℝ) • honeycombReciprocalVector₂ a}

/-! ### Auxiliary lemmas -/

/-- `ω = exp(2πi/3) = −1/2 + i√3/2`. -/
private noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

private theorem exp_two_pi_div_three : exp (I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = ω := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin, h, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [ω]

private theorem exp_four_pi_div_three : exp (I * ((4 * Real.pi / 3 : ℝ) : ℂ)) = star ω := by
  have h : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
  rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin, h, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [ω]

private theorem exp_neg_two_pi_div_three : exp (I * ((-(2 * Real.pi / 3) : ℝ) : ℂ)) = star ω := by
  have h : (-(2 * Real.pi / 3) : ℝ) = (4 * Real.pi / 3) - 2 * Real.pi := by ring
  rw [h, ofReal_sub, mul_sub, exp_sub, exp_four_pi_div_three]
  have : exp (I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm]; push_cast; exact exp_two_pi_mul_I
  rw [this, div_one]

private theorem norm_ω : ‖ω‖ = 1 := by
  rw [← exp_two_pi_div_three, norm_exp_I_mul_ofReal]

private theorem one_add_ω_add_star : 1 + ω + star ω = 0 := by
  apply Complex.ext <;> norm_num [ω]

private theorem exp_I_eq_exp_I_iff (α γ : ℝ) :
    exp (I * (α : ℂ)) = exp (I * (γ : ℂ)) ↔ ∃ n : ℤ, α = γ + 2 * Real.pi * n := by
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

private theorem unit_triangle {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    1 + z + w = 0 ↔ (z = ω ∧ w = star ω) ∨ (z = star ω ∧ w = ω) := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hz; simp only [Complex.sq_norm, normSq_apply] at this; nlinarith
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw; simp only [Complex.sq_norm, normSq_apply] at this; nlinarith
  have h3 := CoelestisShared.RealElementary.sqrt_three_sq
  constructor
  · intro h
    have hre : 1 + z.re + w.re = 0 := by simpa using congrArg Complex.re h
    have him : z.im + w.im = 0 := by simpa using congrArg Complex.im h
    have hwr : w.re = -1 - z.re := by linarith
    have hwi : w.im = -z.im := by linarith
    rw [hwr, hwi] at hw2
    have hzr : z.re = -1/2 := by nlinarith
    have hzi : (z.im - Real.sqrt 3 / 2) * (z.im + Real.sqrt 3 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hzi with hi | hi
    · left
      constructor <;> apply Complex.ext <;> simp [ω] <;> linarith
    · right
      constructor <;> apply Complex.ext <;> simp [ω] <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> apply Complex.ext <;> norm_num [ω]

/-- Phase differences α = k·(δ₁ − δ₃), β = k·(δ₂ − δ₃). -/
private noncomputable def phaseα (a : ℝ) (k : ℝ × ℝ) : ℝ :=
  a * (3 * k.1 / 2 + Real.sqrt 3 * k.2 / 2)
private noncomputable def phaseβ (a : ℝ) (k : ℝ × ℝ) : ℝ :=
  a * (3 * k.1 / 2 - Real.sqrt 3 * k.2 / 2)

private theorem structureFactor_eq (a : ℝ) (k : ℝ × ℝ) :
    honeycombStructureFactor a k =
      exp (I * ((-(a * k.1) : ℝ) : ℂ)) *
        (1 + exp (I * (phaseα a k : ℂ)) + exp (I * (phaseβ a k : ℂ))) := by
  simp only [honeycombStructureFactor, Fin.sum_univ_three, honeycombBondVector,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [mul_add, mul_add, mul_one, ← exp_add, ← exp_add]
  have e1 : I * ((k.1 * (a / 2) + k.2 * (Real.sqrt 3 * a / 2) : ℝ) : ℂ) =
      I * ((-(a * k.1) : ℝ) : ℂ) + I * (phaseα a k : ℂ) := by
    simp only [phaseα]; push_cast; ring
  have e2 : I * ((k.1 * (a / 2) + k.2 * -(Real.sqrt 3 * a / 2) : ℝ) : ℂ) =
      I * ((-(a * k.1) : ℝ) : ℂ) + I * (phaseβ a k : ℂ) := by
    simp only [phaseβ]; push_cast; ring
  have e3 : ((k.1 * -a + k.2 * 0 : ℝ) : ℂ) = ((-(a * k.1) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3]; ring

private theorem structureFactor_eq_zero_iff_phases (a : ℝ) (k : ℝ × ℝ) :
    honeycombStructureFactor a k = 0 ↔
      (exp (I * (phaseα a k : ℂ)) = ω ∧ exp (I * (phaseβ a k : ℂ)) = star ω) ∨
      (exp (I * (phaseα a k : ℂ)) = star ω ∧ exp (I * (phaseβ a k : ℂ)) = ω) := by
  rw [structureFactor_eq, mul_eq_zero, or_iff_right (exp_ne_zero _)]
  exact unit_triangle (norm_exp_I_mul_ofReal _) (norm_exp_I_mul_ofReal _)

private theorem phaseα_diracK {a : ℝ} (ha : a ≠ 0) : phaseα a (diracK a) = 4 * Real.pi / 3 := by
  simp only [phaseα, diracK]; field_simp; ring_nf
private theorem phaseβ_diracK {a : ℝ} (ha : a ≠ 0) : phaseβ a (diracK a) = 2 * Real.pi / 3 := by
  simp only [phaseβ, diracK]; field_simp; ring_nf
private theorem phaseα_diracK' {a : ℝ} (ha : a ≠ 0) : phaseα a (diracK' a) = 2 * Real.pi / 3 := by
  simp only [phaseα, diracK']; field_simp; ring_nf
private theorem phaseβ_diracK' {a : ℝ} (ha : a ≠ 0) : phaseβ a (diracK' a) = 4 * Real.pi / 3 := by
  simp only [phaseβ, diracK']; field_simp; ring_nf

/-- `k − P` is a reciprocal-lattice vector iff both phase differences of `k` and `P` agree
modulo `2π`. -/
private theorem sub_mem_reciprocal_iff {a : ℝ} (ha : a ≠ 0) (k P : ℝ × ℝ) :
    k - P ∈ honeycombReciprocalLattice a ↔
      exp (I * (phaseα a k : ℂ)) = exp (I * (phaseα a P : ℂ)) ∧
      exp (I * (phaseβ a k : ℂ)) = exp (I * (phaseβ a P : ℂ)) := by
  rw [exp_I_eq_exp_I_iff, exp_I_eq_exp_I_iff]
  have h3 := CoelestisShared.RealElementary.sqrt_three_sq
  have hs := sqrt3_ne
  constructor
  · rintro ⟨m, n, hG⟩
    have hk : k = P + ((m : ℝ) • honeycombReciprocalVector₁ a +
        (n : ℝ) • honeycombReciprocalVector₂ a) := by rw [← hG]; abel
    subst hk
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩ <;>
      simp only [phaseα, phaseβ, honeycombReciprocalVector₁, honeycombReciprocalVector₂,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring_nf
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    simp only [phaseα, phaseβ] at hm hn
    ext
    · simp only [honeycombReciprocalVector₁, honeycombReciprocalVector₂, Prod.fst_sub,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      linear_combination hm + hn
    · simp only [honeycombReciprocalVector₁, honeycombReciprocalVector₂, Prod.snd_sub,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination hm - hn

/-- **Zeros of `f` are exactly the zone corners.** `f(k) = 0` iff `k ∈ K + Λ*` or `k ∈ K' + Λ*`,
with `Λ*` the reciprocal lattice. -/
theorem honeycombStructureFactor_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (k : ℝ × ℝ) :
    honeycombStructureFactor a k = 0 ↔
      k - diracK a ∈ honeycombReciprocalLattice a ∨
        k - diracK' a ∈ honeycombReciprocalLattice a := by
  rw [structureFactor_eq_zero_iff_phases, sub_mem_reciprocal_iff ha, sub_mem_reciprocal_iff ha,
    phaseα_diracK ha, phaseβ_diracK ha, phaseα_diracK' ha, phaseβ_diracK' ha,
    exp_two_pi_div_three, exp_four_pi_div_three, or_comm]

/-- `f(K) = 0`. -/
theorem honeycombStructureFactor_diracK {a : ℝ} (ha : a ≠ 0) :
    honeycombStructureFactor a (diracK a) = 0 :=
  (honeycombStructureFactor_eq_zero_iff ha _).mpr (Or.inl ⟨0, 0, by simp⟩)

/-- `f(K') = 0`. -/
theorem honeycombStructureFactor_diracK' {a : ℝ} (ha : a ≠ 0) :
    honeycombStructureFactor a (diracK' a) = 0 :=
  (honeycombStructureFactor_eq_zero_iff ha _).mpr (Or.inr ⟨0, 0, by simp⟩)

/-- The Bloch Hamiltonian is Hermitian. -/
theorem honeycombHamiltonian_isHermitian (t a : ℝ) (k : ℝ × ℝ) :
    (honeycombHamiltonian t a k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [honeycombHamiltonian]

private theorem lower_upper_ℂ (t a : ℝ) (k : ℝ × ℝ) :
    ((honeycombLowerBand t a k : ℝ) : ℂ) + ((honeycombUpperBand t a k : ℝ) : ℂ) = 0 ∧
    ((honeycombLowerBand t a k : ℝ) : ℂ) * ((honeycombUpperBand t a k : ℝ) : ℂ) =
      -(((t : ℂ) * honeycombStructureFactor a k) *
        ((t : ℂ) * star (honeycombStructureFactor a k))) := by
  have hf : honeycombStructureFactor a k * star (honeycombStructureFactor a k) =
      ((‖honeycombStructureFactor a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · simp [honeycombLowerBand, honeycombUpperBand]
  · simp only [honeycombLowerBand, honeycombUpperBand]
    push_cast at hf ⊢
    linear_combination (t : ℂ) ^ 2 * hf

/-- **Bands.** The characteristic polynomial of `H(k)` is `(X − E₋(k))(X − E₊(k))`, i.e. the
eigenvalues are `±t |f(k)|`. -/
theorem honeycombHamiltonian_charpoly (t a : ℝ) (k : ℝ × ℝ) :
    (honeycombHamiltonian t a k).charpoly =
      (X - C ((honeycombLowerBand t a k : ℝ) : ℂ)) *
        (X - C ((honeycombUpperBand t a k : ℝ) : ℂ)) := by
  obtain ⟨hsum, hprod⟩ := lower_upper_ℂ t a k
  have htr : (honeycombHamiltonian t a k).trace =
      ((honeycombLowerBand t a k : ℝ) : ℂ) + ((honeycombUpperBand t a k : ℝ) : ℂ) := by
    rw [hsum, Matrix.trace_fin_two]; simp [honeycombHamiltonian]
  have hdet : (honeycombHamiltonian t a k).det =
      ((honeycombLowerBand t a k : ℝ) : ℂ) * ((honeycombUpperBand t a k : ℝ) : ℂ) := by
    rw [hprod, honeycombHamiltonian, Matrix.det_fin_two_of]; ring
  rw [Matrix.charpoly_fin_two, htr, hdet, C_add, C_mul]
  ring

/-- **Bands, determinant form.** `det (H(k) − μ) = 0` exactly when `μ = −t|f(k)|` or
`μ = t|f(k)|`. -/
theorem honeycomb_det_sub_eq_zero_iff (t a : ℝ) (k : ℝ × ℝ) (μ : ℂ) :
    (honeycombHamiltonian t a k - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      μ = ((honeycombLowerBand t a k : ℝ) : ℂ) ∨ μ = ((honeycombUpperBand t a k : ℝ) : ℂ) := by
  obtain ⟨hsum, hprod⟩ := lower_upper_ℂ t a k
  have hdet : (honeycombHamiltonian t a k - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (μ - ((honeycombLowerBand t a k : ℝ) : ℂ)) * (μ - ((honeycombUpperBand t a k : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp only [honeycombHamiltonian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    simp only [Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero, one_ne_zero,
      zero_ne_one]
    linear_combination μ * hsum - hprod
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `t > 0` the two bands touch at `k` exactly when `f(k) = 0`. -/
theorem honeycombUpperBand_eq_lowerBand_iff {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℝ × ℝ) :
    honeycombUpperBand t a k = honeycombLowerBand t a k ↔ honeycombStructureFactor a k = 0 := by
  simp only [honeycombUpperBand, honeycombLowerBand]
  constructor
  · intro h
    have : t * ‖honeycombStructureFactor a k‖ = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ht.ne'
    · exact norm_eq_zero.mp h0
  · intro h; simp [h]

/-- **Dirac points.** For `t > 0` and `a ≠ 0` the bands touch exactly at the zone corners
`K + Λ*` and `K' + Λ*`. -/
theorem honeycombBands_touch_iff {t a : ℝ} (ht : 0 < t) (ha : a ≠ 0) (k : ℝ × ℝ) :
    honeycombUpperBand t a k = honeycombLowerBand t a k ↔
      k - diracK a ∈ honeycombReciprocalLattice a ∨
        k - diracK' a ∈ honeycombReciprocalLattice a := by
  rw [honeycombUpperBand_eq_lowerBand_iff ht, honeycombStructureFactor_eq_zero_iff ha]

private theorem norm_exp_sub_one_sub_le (x : ℝ) :
    ‖exp (I * (x : ℂ)) - 1 - I * (x : ℂ)‖ ≤ 2 * x ^ 2 := by
  have hIx : ‖I * (x : ℂ)‖ = |x| := by simp
  rcases le_or_gt |x| 1 with hx | hx
  · have := Complex.norm_exp_sub_one_sub_id_le (x := I * (x : ℂ)) (by rw [hIx]; exact hx)
    rw [hIx, sq_abs] at this
    nlinarith [sq_nonneg x]
  · calc ‖exp (I * (x : ℂ)) - 1 - I * (x : ℂ)‖
        ≤ ‖exp (I * (x : ℂ)) - 1‖ + ‖I * (x : ℂ)‖ := norm_sub_le _ _
      _ ≤ |x| + |x| := by
          rw [hIx]; gcongr
          simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
      _ ≤ 2 * x ^ 2 := by rw [← sq_abs]; nlinarith

/-- Remainder of the three-phase sum around a zero `ω + 1 + ω̄ = 0`. -/
private theorem three_phase_remainder (x₁ x₂ x₃ : ℝ) :
    ‖(ω * exp (I * (x₁ : ℂ)) + exp (I * (x₂ : ℂ)) + star ω * exp (I * (x₃ : ℂ))) -
        I * (ω * x₁ + x₂ + star ω * x₃)‖ ≤ 2 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
  have hsplit : (ω * exp (I * (x₁ : ℂ)) + exp (I * (x₂ : ℂ)) + star ω * exp (I * (x₃ : ℂ))) -
        I * (ω * x₁ + x₂ + star ω * x₃) =
      ω * (exp (I * (x₁ : ℂ)) - 1 - I * (x₁ : ℂ)) + (exp (I * (x₂ : ℂ)) - 1 - I * (x₂ : ℂ)) +
        star ω * (exp (I * (x₃ : ℂ)) - 1 - I * (x₃ : ℂ)) := by
    linear_combination one_add_ω_add_star
  rw [hsplit]
  have hn : ‖star ω‖ = 1 := by rw [norm_star, norm_ω]
  calc _ ≤ ‖ω * (exp (I * (x₁ : ℂ)) - 1 - I * (x₁ : ℂ))‖ + ‖exp (I * (x₂ : ℂ)) - 1 - I * (x₂ : ℂ)‖ +
        ‖star ω * (exp (I * (x₃ : ℂ)) - 1 - I * (x₃ : ℂ))‖ := norm_add₃_le
    _ ≤ 2 * x₁ ^ 2 + 2 * x₂ ^ 2 + 2 * x₃ ^ 2 := by
        rw [norm_mul, norm_mul, norm_ω, hn, one_mul, one_mul]
        gcongr <;> exact norm_exp_sub_one_sub_le _
    _ = _ := by ring

private theorem structureFactor_diracK_add {a : ℝ} (ha : a ≠ 0) (q : ℝ × ℝ) :
    honeycombStructureFactor a (diracK a + q) =
      ω * exp (I * ((q.1 * (a / 2) + q.2 * (Real.sqrt 3 * a / 2) : ℝ) : ℂ)) +
        exp (I * ((q.1 * (a / 2) + q.2 * -(Real.sqrt 3 * a / 2) : ℝ) : ℂ)) +
        star ω * exp (I * ((q.1 * -a + q.2 * 0 : ℝ) : ℂ)) := by
  have h3 := CoelestisShared.RealElementary.sqrt_three_sq
  have hs := sqrt3_ne
  simp only [honeycombStructureFactor, Fin.sum_univ_three, honeycombBondVector,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.fst_add, Prod.snd_add]
  have e1 : ((diracK a).1 + q.1) * (a / 2) + ((diracK a).2 + q.2) * (Real.sqrt 3 * a / 2) =
      2 * Real.pi / 3 + (q.1 * (a / 2) + q.2 * (Real.sqrt 3 * a / 2)) := by
    simp only [diracK]; field_simp; ring_nf
  have e2 : ((diracK a).1 + q.1) * (a / 2) + ((diracK a).2 + q.2) * -(Real.sqrt 3 * a / 2) =
      0 + (q.1 * (a / 2) + q.2 * -(Real.sqrt 3 * a / 2)) := by
    simp only [diracK]; field_simp; ring_nf
  have e3 : ((diracK a).1 + q.1) * -a + ((diracK a).2 + q.2) * 0 =
      -(2 * Real.pi / 3) + (q.1 * -a + q.2 * 0) := by
    simp only [diracK]; field_simp; ring_nf
  rw [e1, e2, e3]
  simp only [ofReal_add, mul_add, exp_add, exp_two_pi_div_three, exp_neg_two_pi_div_three,
    ofReal_zero, mul_zero, exp_zero, one_mul]

private theorem norm_linear_term {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    ‖I * (ω * ((q.1 * (a / 2) + q.2 * (Real.sqrt 3 * a / 2) : ℝ) : ℂ) +
        ((q.1 * (a / 2) + q.2 * -(Real.sqrt 3 * a / 2) : ℝ) : ℂ) +
        star ω * ((q.1 * -a + q.2 * 0 : ℝ) : ℂ))‖ =
      3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
  have h3 := CoelestisShared.RealElementary.sqrt_three_sq
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, Complex.sq_norm,
    normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
  simp [ω]
  generalize Real.sqrt 3 = s at h3 ⊢
  have h4 : s ^ 4 = 9 := by nlinarith
  have h3' : s ^ 3 = 3 * s := by nlinarith
  ring_nf
  simp only [h3, h4, h3']
  ring_nf

private theorem bond_sq_sum (a : ℝ) (q : ℝ × ℝ) :
    (q.1 * (a / 2) + q.2 * (Real.sqrt 3 * a / 2)) ^ 2 +
        (q.1 * (a / 2) + q.2 * -(Real.sqrt 3 * a / 2)) ^ 2 + (q.1 * -a + q.2 * 0) ^ 2 =
      3 * a ^ 2 / 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  have h3 := CoelestisShared.RealElementary.sqrt_three_sq
  generalize Real.sqrt 3 = s at h3 ⊢
  linear_combination (a ^ 2 * q.2 ^ 2 / 2) * h3

/-- **Linear dispersion of `|f|` at `K`.** `| |f(K + q)| − (3a/2)|q| | ≤ 3a²|q|²`, where
`|q| = √(q₁² + q₂²)`. -/
theorem honeycombStructureFactor_diracK_linear {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    |‖honeycombStructureFactor a (diracK a + q)‖ - 3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  rw [structureFactor_diracK_add ha.ne', ← norm_linear_term ha q]
  calc _ ≤ ‖_ - _‖ := abs_norm_sub_norm_le _ _
    _ ≤ 2 * (_ ^ 2 + _ ^ 2 + _ ^ 2) := three_phase_remainder _ _ _
    _ = _ := by rw [bond_sq_sum]; ring

private theorem structureFactor_reflect (a : ℝ) (k : ℝ × ℝ) :
    honeycombStructureFactor a (k.1, -k.2) = honeycombStructureFactor a k := by
  have hα : phaseα a (k.1, -k.2) = phaseβ a k := by simp only [phaseα, phaseβ]; ring
  have hβ : phaseβ a (k.1, -k.2) = phaseα a k := by simp only [phaseα, phaseβ]; ring
  rw [structureFactor_eq, structureFactor_eq, hα, hβ]
  ring

/-- **Linear dispersion of `|f|` at `K'`.** `| |f(K' + q)| − (3a/2)|q| | ≤ 3a²|q|²`. -/
theorem honeycombStructureFactor_diracK'_linear {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    |‖honeycombStructureFactor a (diracK' a + q)‖ - 3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  have hK : diracK' a + q = ((diracK a + (q.1, -q.2)).1, -(diracK a + (q.1, -q.2)).2) := by
    ext <;> simp [diracK, diracK'] ; ring
  rw [hK, structureFactor_reflect]
  simpa [neg_sq] using honeycombStructureFactor_diracK_linear ha (q.1, -q.2)

/-- **Dirac cone at `K` with velocity `3ta/2`.** `| E₊(K + q) − (3ta/2)|q| | ≤ 3ta²|q|²`. -/
theorem honeycombUpperBand_diracK_linear {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (q : ℝ × ℝ) :
    |honeycombUpperBand t a (diracK a + q) - 3 * t * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * t * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  have h := honeycombStructureFactor_diracK_linear ha q
  have he : honeycombUpperBand t a (diracK a + q) - 3 * t * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) =
      t * (‖honeycombStructureFactor a (diracK a + q)‖ -
        3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by
    unfold honeycombUpperBand; ring
  rw [he, abs_mul, abs_of_nonneg ht]
  calc _ ≤ t * (3 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2)) := mul_le_mul_of_nonneg_left h ht
    _ = _ := by ring

/-- **Dirac cone at `K'` with velocity `3ta/2`.** `| E₊(K' + q) − (3ta/2)|q| | ≤ 3ta²|q|²`. -/
theorem honeycombUpperBand_diracK'_linear {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (q : ℝ × ℝ) :
    |honeycombUpperBand t a (diracK' a + q) - 3 * t * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * t * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  have h := honeycombStructureFactor_diracK'_linear ha q
  have he : honeycombUpperBand t a (diracK' a + q) - 3 * t * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) =
      t * (‖honeycombStructureFactor a (diracK' a + q)‖ -
        3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by
    unfold honeycombUpperBand; ring
  rw [he, abs_mul, abs_of_nonneg ht]
  calc _ ≤ t * (3 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2)) := mul_le_mul_of_nonneg_left h ht
    _ = _ := by ring

/-- `f(0) = 3`: all three bond phases are `1` at the zone centre. -/
theorem honeycombStructureFactor_zero (a : ℝ) : honeycombStructureFactor a (0, 0) = 3 := by
  simp [honeycombStructureFactor]

/-- At the zone-edge midpoint, `|f(M)| = 1` at `M = (2π/(3a), 0)`. -/
theorem norm_honeycombStructureFactor_M {a : ℝ} (ha : a ≠ 0) :
    ‖honeycombStructureFactor a (2 * Real.pi / (3 * a), 0)‖ = 1 := by
  have hf : honeycombStructureFactor a (2 * Real.pi / (3 * a), 0) =
      exp (I * ((Real.pi / 3 : ℝ) : ℂ)) * (2 + exp (I * ((-Real.pi : ℝ) : ℂ))) := by
    simp only [honeycombStructureFactor, Fin.sum_univ_three, honeycombBondVector,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have e1 : 2 * Real.pi / (3 * a) * (a / 2) + 0 * (Real.sqrt 3 * a / 2) = Real.pi / 3 := by
      field_simp; ring
    have e2 : 2 * Real.pi / (3 * a) * (a / 2) + 0 * -(Real.sqrt 3 * a / 2) = Real.pi / 3 := by
      field_simp; ring
    have e3 : 2 * Real.pi / (3 * a) * -a + 0 * 0 = Real.pi / 3 + -Real.pi := by
      field_simp; ring
    rw [e1, e2, e3, ofReal_add, mul_add, exp_add]
    ring
  have hpi : exp (I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi, Real.sin_pi]
    simp
  rw [hf, hpi, norm_mul, norm_exp_I_mul_ofReal]
  norm_num

end Coelestis.SolidElectronic
