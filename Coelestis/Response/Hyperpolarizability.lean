import Coelestis.Response.Polarizability
import Coelestis.Response.EnergyDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# RS-10 · Static hyperpolarizability from third-order perturbation theory (proof)

Proofs of the statements in `CoelestisStatements/Response/Hyperpolarizability.lean`, under the
same names; definitions, conventions and the setting are documented there. Definitions reused:
RS-02's `IsSimpleGround`, `dipoleCoupling`, `sosPolarizability`, `secondOrderFieldEnergy` and
`secondOrderFieldEnergy_eq` (RS-02.1); RS-04's `fieldHamiltonian` and `permanentDipole`; Mathlib's
`iteratedDeriv` and its Leibniz rule `iteratedDeriv_fun_mul`.

Proof sketch:
1. *Algebra (RS-10.1–10.3).* The Orr–Ward term `T(A,B,C)` is linear in each argument, so for
   `M = Σ_a u_a μ_a` it expands as `Σ_abc u_a u_b u_c T(μ_a,μ_b,μ_c)`; each of the six permuted terms
   of `β_abc` contracts to the same sum, giving `Σ β_abc u_a u_b u_c = 6 Re T(M,M,M)` (RS-10.3). For
   `V = −M` the textbook `E⁽³⁾` equals `−T(M,M,M)` (the renormalization term is the `m = n`
   part of `μ̄`), and `T(M,M,M)` is real for Hermitian `M` (exchange `m ↔ n` under complex
   conjugation), which gives RS-10.1. Symmetry (RS-10.2) is a rearrangement of the six terms.
2. *Eigenvalue branch (RS-10.4–10.7).* The `g` component of `H(t)ψ(t) = E(t)ψ(t)` with `ψ_g = 1`
   gives `E(t) = e_g − t w(t)`, `w(t) = Σ_k M_gk ψ_k(t)`; the `n ≠ g` components give
   `(e_n − e_g)ψ_n + t w ψ_n = t (Mψ)_n`. Differentiating these identities of `C³` functions at
   `t = 0` (with `d^{j+1}/dt^{j+1}[t f] = (j+1) f^{(j)}` at `0` and the Leibniz rule) yields
   `ψ_n(0) = 0`, `ψ_n'(0) = M_ng/(e_n − e_g)`,
   `(e_n − e_g) ψ_n''(0) = 2 Σ_k M_nk ψ_k'(0) − 2 M_gg ψ_n'(0)`, and
   `E^{(j+1)}(0) = −(j+1) Re w^{(j)}(0)`. Substituting gives `E'(0) = −Re M_gg`,
   `E''(0) = −2 Re Σ_{n≠g} M_gn M_ng/(e_n − e_g) = −uᵀαu` and
   `E'''(0) = −6 Re T(M,M,M) = −Σ β_abc u_a u_b u_c`.
3. RS-10.8 and RS-10.9 combine 2 with RS-02.1 and RS-10.1 at `F = t u`.

Catalogue id RS-10 (propositions RS-10.1–RS-10.9).
-/

namespace Coelestis.Response

open Matrix Filter Finset
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The Orr–Ward static three-state term for dipole matrices `A`, `B`, `C` (eigenbasis entries)
and reference level `g`:
`T(A,B,C) = Σ_{m≠g} Σ_{n≠g} ⟨g|A|m⟩ ⟨m|B̄|n⟩ ⟨n|C|g⟩ / ((e m − e g)(e n − e g))`, with the
fluctuation `B̄ = B − ⟨g|B|g⟩` (that is, `⟨m|B̄|n⟩ = B m n − δ_mn B g g`). -/
noncomputable def orrWardTerm (e : ι → ℝ) (g : ι) (A B C : Matrix ι ι ℂ) : ℂ :=
  ∑ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
    A g m * (B m n - if m = n then B g g else 0) * C n g /
      (((e m - e g) * (e n - e g) : ℝ) : ℂ)

/-- The static sum-over-states first hyperpolarizability (Orr–Ward, zero frequency):
`β_abc = Σ_P Re T(μ_{P a}, μ_{P b}, μ_{P c})`, the sum over the six permutations `P` of the field
indices `(a, b, c)`. For one field component this is `β = 6 Re T(μ, μ, μ)`. -/
noncomputable def sosHyperpolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (a b c : κ) : ℝ :=
  (orrWardTerm e g (μ a) (μ b) (μ c) + orrWardTerm e g (μ a) (μ c) (μ b) +
    orrWardTerm e g (μ b) (μ a) (μ c) + orrWardTerm e g (μ b) (μ c) (μ a) +
    orrWardTerm e g (μ c) (μ a) (μ b) + orrWardTerm e g (μ c) (μ b) (μ a)).re

/-- The third-order Rayleigh–Schrödinger energy of the non-degenerate level `g` of
`H₀ = diagonal e` under the perturbation `V`:
`E⁽³⁾ = Σ_{m,n≠g} V_gm V_mn V_ng / ((e g − e m)(e g − e n)) − V_gg Σ_{n≠g} |V_ng|² / (e g − e n)²`
(written with `V_gn V_ng`, which is `|V_ng|²` for Hermitian `V`). -/
noncomputable def thirdOrderShift (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) : ℂ :=
  ∑ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
      V g m * V m n * V n g / (((e g - e m) * (e g - e n) : ℝ) : ℂ) -
    V g g * ∑ n ∈ Finset.univ.erase g, V g n * V n g / (((e g - e n) ^ 2 : ℝ) : ℂ)

/-- `(E, ψ)` is an eigenpair branch of `H(t u) = H₀ − t Σ_a u_a μ_a` near zero field, for the
field direction `u`: `ψ` is three times continuously differentiable, and for all `t` near `0`,
`H(t u) ψ(t) = E(t) ψ(t)` with the intermediate normalization `⟨g|ψ(t)⟩ = 1`. -/
def IsFieldEigenBranch (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) : Prop :=
  ContDiff ℝ 3 ψ ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), fieldHamiltonian e μ (t • u) *ᵥ ψ t = (E t : ℂ) • ψ t ∧ ψ t g = 1

/-- The third-order Rayleigh–Schrödinger energy of level `g` in the static field `F`:
`thirdOrderShift` for `V(F) = dipoleCoupling μ F = −Σ_a F_a μ_a`. -/
noncomputable def thirdOrderFieldEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (F : κ → ℝ) : ℂ :=
  thirdOrderShift e (dipoleCoupling μ F) g

section Algebra

private lemma orrWardTerm_sum_left (e : ι → ℝ) (g : ι) (c : κ → ℂ) (A : κ → Matrix ι ι ℂ)
    (B C : Matrix ι ι ℂ) :
    orrWardTerm e g (∑ a, c a • A a) B C = ∑ a, c a * orrWardTerm e g (A a) B C := by
  unfold orrWardTerm
  have key : ∀ m n, (∑ a, c a • A a) g m * (B m n - if m = n then B g g else 0) * C n g /
      (((e m - e g) * (e n - e g) : ℝ) : ℂ) = ∑ a, c a * (A a g m *
        (B m n - if m = n then B g g else 0) * C n g / (((e m - e g) * (e n - e g) : ℝ) : ℂ)) := by
    intro m n
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [key, Finset.mul_sum]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma orrWardTerm_sum_mid (e : ι → ℝ) (g : ι) (c : κ → ℂ) (B : κ → Matrix ι ι ℂ)
    (A C : Matrix ι ι ℂ) :
    orrWardTerm e g A (∑ a, c a • B a) C = ∑ a, c a * orrWardTerm e g A (B a) C := by
  unfold orrWardTerm
  have key : ∀ m n, A g m * ((∑ a, c a • B a) m n - if m = n then (∑ a, c a • B a) g g else 0) *
      C n g / (((e m - e g) * (e n - e g) : ℝ) : ℂ) = ∑ a, c a * (A g m *
        (B a m n - if m = n then B a g g else 0) * C n g /
          (((e m - e g) * (e n - e g) : ℝ) : ℂ)) := by
    intro m n
    split_ifs <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_zero, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_div] <;>
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [key, Finset.mul_sum]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma orrWardTerm_sum_right (e : ι → ℝ) (g : ι) (c : κ → ℂ) (C : κ → Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) :
    orrWardTerm e g A B (∑ a, c a • C a) = ∑ a, c a * orrWardTerm e g A B (C a) := by
  unfold orrWardTerm
  have key : ∀ m n, A g m * (B m n - if m = n then B g g else 0) * (∑ a, c a • C a) n g /
      (((e m - e g) * (e n - e g) : ℝ) : ℂ) = ∑ a, c a * (A g m *
        (B m n - if m = n then B g g else 0) * C a n g / (((e m - e g) * (e n - e g) : ℝ) : ℂ)) := by
    intro m n
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [key, Finset.mul_sum]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Trilinear expansion of the Orr–Ward term of `M = Σ_a u_a μ_a`. -/
private lemma orrWardTerm_contract (e : ι → ℝ) (g : ι) (u : κ → ℝ) (μ : κ → Matrix ι ι ℂ) :
    orrWardTerm e g (∑ a, (u a : ℂ) • μ a) (∑ a, (u a : ℂ) • μ a) (∑ a, (u a : ℂ) • μ a) =
      ∑ a, ∑ b, ∑ c, ((u a * u b * u c : ℝ) : ℂ) * orrWardTerm e g (μ a) (μ b) (μ c) := by
  rw [orrWardTerm_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [orrWardTerm_sum_mid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [orrWardTerm_sum_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast; ring

omit [Fintype ι] [DecidableEq ι] in
private lemma triple_swap12 (u : κ → ℝ) (f : κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, f b a c * (u a * u b * u c) = ∑ a, ∑ b, ∑ c, f a b c * (u a * u b * u c) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma triple_swap23 (u : κ → ℝ) (f : κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a c b * (u a * u b * u c) = ∑ a, ∑ b, ∑ c, f a b c * (u a * u b * u c) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- **RS-10.3 · Orr–Ward formula along one field direction.** Contracting `β` with a direction `u`
gives six times the Orr–Ward term of the dipole component `M = Σ_a u_a μ_a`:
`Σ_abc β_abc u_a u_b u_c = 6 Re Σ_{m,n≠g} M_gm M̄_mn M_ng / ((e m − e g)(e n − e g))`. -/
theorem sosHyperpolarizability_contract (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) :
    ∑ a, ∑ b, ∑ c, sosHyperpolarizability e μ g a b c * u a * u b * u c =
      6 * (orrWardTerm e g (∑ a, (u a : ℂ) • μ a) (∑ a, (u a : ℂ) • μ a)
        (∑ a, (u a : ℂ) • μ a)).re := by
  set R : κ → κ → κ → ℝ := fun a b c => (orrWardTerm e g (μ a) (μ b) (μ c)).re with hR
  have hsplit : ∀ a b c, sosHyperpolarizability e μ g a b c * u a * u b * u c =
      R a b c * (u a * u b * u c) + R a c b * (u a * u b * u c) + R b a c * (u a * u b * u c) +
      R b c a * (u a * u b * u c) + R c a b * (u a * u b * u c) +
      R c b a * (u a * u b * u c) := by
    intro a b c
    simp only [hR, sosHyperpolarizability, Complex.add_re]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h2 := triple_swap23 u R
  have h3 := triple_swap12 u R
  have h4 : ∑ a, ∑ b, ∑ c, R b c a * (u a * u b * u c) =
      ∑ a, ∑ b, ∑ c, R a b c * (u a * u b * u c) :=
    (triple_swap12 u fun a b c => R a c b).trans h2
  have h5 : ∑ a, ∑ b, ∑ c, R c a b * (u a * u b * u c) =
      ∑ a, ∑ b, ∑ c, R a b c * (u a * u b * u c) :=
    (triple_swap23 u fun a b c => R b a c).trans h3
  have h6 : ∑ a, ∑ b, ∑ c, R c b a * (u a * u b * u c) =
      ∑ a, ∑ b, ∑ c, R a b c * (u a * u b * u c) :=
    (triple_swap23 u fun a b c => R b c a).trans h4
  rw [h2, h3, h4, h5, h6, orrWardTerm_contract]
  simp only [hR, Complex.re_sum, Complex.re_ofReal_mul]
  ring_nf
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- For Hermitian `A`, `B` the Orr–Ward term `T(A, B, A)` is real. -/
private lemma orrWardTerm_conj (e : ι → ℝ) (g : ι) (A B : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : starRingEnd ℂ (orrWardTerm e g A B A) = orrWardTerm e g A B A := by
  unfold orrWardTerm
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAc : ∀ i j, starRingEnd ℂ (A i j) = A j i := fun i j => hA.apply j i
  have hBc : ∀ i j, starRingEnd ℂ (B i j) = B j i := fun i j => hB.apply j i
  by_cases h : m = n
  · subst h
    simp only [↓reduceIte, map_div₀, map_mul, map_sub, Complex.conj_ofReal, hAc, hBc]
    ring
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_div₀, map_mul, map_sub, map_zero,
      Complex.conj_ofReal, hAc, hBc]
    push_cast; ring

/-- The third-order Rayleigh–Schrödinger energy for `V = −M` is minus the Orr–Ward term. -/
private lemma thirdOrderShift_neg (e : ι → ℝ) (g : ι) (M : Matrix ι ι ℂ) :
    thirdOrderShift e (-M) g = -orrWardTerm e g M M M := by
  unfold thirdOrderShift orrWardTerm
  have h1 : ∀ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
      M g m * (M m n - if m = n then M g g else 0) * M n g /
        (((e m - e g) * (e n - e g) : ℝ) : ℂ) =
      ∑ n ∈ Finset.univ.erase g, M g m * M m n * M n g / (((e m - e g) * (e n - e g) : ℝ) : ℂ) -
        M g g * (M g m * M m g / (((e g - e m) ^ 2 : ℝ) : ℂ)) := by
    intro m hm
    have : ∀ n, M g m * (M m n - if m = n then M g g else 0) * M n g /
        (((e m - e g) * (e n - e g) : ℝ) : ℂ) =
        M g m * M m n * M n g / (((e m - e g) * (e n - e g) : ℝ) : ℂ) -
          if m = n then M g g * (M g m * M m g / (((e g - e m) ^ 2 : ℝ) : ℂ)) else 0 := by
      intro n
      split_ifs with h
      · subst h; push_cast; ring
      · ring
    rw [Finset.sum_congr rfl fun n _ => this n, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left hm]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Matrix.neg_apply]
  have hD : ∀ m n, (((e g - e m) * (e g - e n) : ℝ) : ℂ) = (((e m - e g) * (e n - e g) : ℝ) : ℂ) :=
    fun m n => by push_cast; ring
  simp only [hD, neg_mul, mul_neg, neg_neg, neg_div, Finset.sum_neg_distrib]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The dipole component along a real field, `M_F = Σ_a F_a μ_a`, is Hermitian. -/
private lemma isHermitian_fieldDipole (μ : κ → Matrix ι ι ℂ) (hHerm : ∀ a, (μ a).IsHermitian)
    (F : κ → ℝ) : (∑ a, (F a : ℂ) • μ a).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (hHerm a).eq, Complex.star_def, Complex.conj_ofReal]

end Algebra

/-- **RS-10.1 · Third-order Stark energy as a sum over states.** For Hermitian dipole components,
the third-order Rayleigh–Schrödinger energy in the field `F` is
`E⁽³⁾(F) = −(1/6) Σ_abc β_abc F_a F_b F_c` with the Orr–Ward sum-over-states `β`; in particular
it is real. -/
theorem thirdOrderFieldEnergy_eq (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    thirdOrderFieldEnergy e μ g F =
      ((-(1 / 6) * ∑ a, ∑ b, ∑ c, sosHyperpolarizability e μ g a b c * F a * F b * F c : ℝ) :
        ℂ) := by
  set M := ∑ a, (F a : ℂ) • μ a with hM
  have hMH : M.IsHermitian := isHermitian_fieldDipole μ hHerm F
  have hreal : ((orrWardTerm e g M M M).re : ℂ) = orrWardTerm e g M M M :=
    Complex.conj_eq_iff_re.mp (orrWardTerm_conj e g M M hMH hMH)
  rw [sosHyperpolarizability_contract, ← hM]
  unfold thirdOrderFieldEnergy dipoleCoupling
  rw [← hM, thirdOrderShift_neg]
  conv_lhs => rw [← hreal]
  push_cast; ring

omit [Fintype κ] in
/-- **RS-10.2 · Permutation symmetry.** `β_bac = β_abc` and `β_acb = β_abc`; these two
transpositions generate all permutations of the three indices. -/
theorem sosHyperpolarizability_symm (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (a b c : κ) :
    sosHyperpolarizability e μ g b a c = sosHyperpolarizability e μ g a b c ∧
      sosHyperpolarizability e μ g a c b = sosHyperpolarizability e μ g a b c := by
  constructor <;> simp only [sosHyperpolarizability, Complex.add_re] <;> ring

section Calculus

private lemma iteratedDeriv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ → F} (hf : ContDiff ℝ 3 f)
    {i : ℕ} (hi : i ≤ 3) (x : ℝ) :
    iteratedDeriv i (fun t => L (f t)) x = L (iteratedDeriv i f x) := by
  have := L.iteratedFDeriv_comp_left (hf.contDiffAt (x := x)) (i := i) (by exact_mod_cast hi)
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ i (L ∘ f) x (fun _ => 1) = _
  rw [this]
  rfl

private lemma iteratedDeriv_ofReal_zero {i : ℕ} (hi : i ≤ 3) :
    iteratedDeriv i (fun t : ℝ => (t : ℂ)) 0 = if i = 1 then 1 else 0 := by
  have h := iteratedDeriv_clm_comp Complex.ofRealCLM (f := fun t : ℝ => t) contDiff_id hi 0
  simp only [Complex.ofRealCLM_apply] at h
  rw [h, iteratedDeriv_fun_id_zero]
  split_ifs <;> simp

/-- `dʲ⁺¹/dtʲ⁺¹ [t f(t)]` at `0` is `(j+1) f⁽ʲ⁾(0)`, complex-valued version. -/
private lemma iteratedDeriv_ofReal_mul {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) {j : ℕ} (hj : j ≤ 2) :
    iteratedDeriv (j + 1) (fun t : ℝ => (t : ℂ) * f t) 0 = (j + 1) * iteratedDeriv j f 0 := by
  have h1 : ContDiffAt ℝ (j + 1 : ℕ) (fun t : ℝ => (t : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ (j + 1 : ℕ) f 0 := hf.contDiffAt.of_le (by exact_mod_cast (by omega))
  rw [iteratedDeriv_fun_mul h1 h2, Finset.sum_eq_single 1]
  · rw [iteratedDeriv_ofReal_zero (by omega)]
    simp [Nat.choose_one_right]
  · intro i hi hi1
    rw [iteratedDeriv_ofReal_zero (by simp at hi; omega), ite_eq_right hi1]
    simp
  · intro h; simp at h

/-- Real-valued version of `iteratedDeriv_ofReal_mul`. -/
private lemma iteratedDeriv_id_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {j : ℕ} (hj : j ≤ 2) :
    iteratedDeriv (j + 1) (fun t => t * f t) 0 = (j + 1) * iteratedDeriv j f 0 := by
  have h1 : ContDiffAt ℝ (j + 1 : ℕ) (fun t : ℝ => t) 0 := contDiff_id.contDiffAt
  have h2 : ContDiffAt ℝ (j + 1 : ℕ) f 0 := hf.contDiffAt.of_le (by exact_mod_cast (by omega))
  rw [iteratedDeriv_fun_mul h1 h2, Finset.sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero]
    simp [Nat.choose_one_right]
  · intro i _ hi1
    rw [iteratedDeriv_fun_id_zero, ite_eq_right hi1]
    simp
  · intro h; simp at h

end Calculus

section Branch

omit [Fintype ι] in
private lemma fieldHamiltonian_smul_mulVec_apply [Fintype ι] (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ)
    (u : κ → ℝ) (t : ℝ) (v : ι → ℂ) (n : ι) :
    (fieldHamiltonian e μ (t • u) *ᵥ v) n =
      e n * v n - t * ∑ k, (∑ a, (u a : ℂ) • μ a) n k * v k := by
  have hM : (∑ a, ((((t • u) a : ℝ)) : ℂ) • μ a) = (t : ℂ) • ∑ a, (u a : ℂ) • μ a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  unfold fieldHamiltonian dipoleCoupling
  rw [hM, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
  rfl

/-- Derivative data of an intermediate-normalized eigenvector branch at zero field. -/
private lemma branch_data (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g) (hB : IsFieldEigenBranch e μ g u E ψ)
    (M : Matrix ι ι ℂ) (hM : M = ∑ a, (u a : ℂ) • μ a) :
    (E =ᶠ[𝓝 0] fun t => e g - t * (∑ k, M g k * ψ t k).re) ∧
    (∀ k, ψ 0 k = if k = g then 1 else 0) ∧
    (∀ k, iteratedDeriv 1 (fun t => ψ t k) 0 =
      if k = g then 0 else M k g / ((e k - e g : ℝ) : ℂ)) ∧
    iteratedDeriv 2 (fun t => ψ t g) 0 = 0 ∧
    (∀ n, n ≠ g → ((e n - e g : ℝ) : ℂ) * iteratedDeriv 2 (fun t => ψ t n) 0 =
      2 * ∑ k, M n k * iteratedDeriv 1 (fun t => ψ t k) 0 -
        2 * (M g g * iteratedDeriv 1 (fun t => ψ t n) 0)) := by
  obtain ⟨hψ, hev⟩ := hB
  have hφ : ∀ k, ContDiff ℝ 3 (fun t => ψ t k) := fun k => contDiff_pi.1 hψ k
  set z : ι → ℝ → ℂ := fun n t => ∑ k, M n k * ψ t k with hzdef
  have hz : ∀ n, ContDiff ℝ 3 (z n) := fun n =>
    ContDiff.sum fun k _ => contDiff_const.mul (hφ k)
  have hcomp : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ n, (e n : ℂ) * ψ t n - t * z n t = E t * ψ t n) ∧ ψ t g = 1 := by
    filter_upwards [hev] with t ht
    refine ⟨fun n => ?_, ht.2⟩
    have := congrFun ht.1 n
    rw [fieldHamiltonian_smul_mulVec_apply, ← hM] at this
    simpa using this
  have hE : ∀ᶠ t in 𝓝 (0 : ℝ), (E t : ℂ) = e g - t * z g t := by
    filter_upwards [hcomp] with t ht
    have := ht.1 g
    rw [ht.2] at this
    linear_combination -this
  have hn : ∀ n, n ≠ g → (fun t : ℝ => ((e n - e g : ℝ) : ℂ) * ψ t n + (t : ℂ) * (z g t * ψ t n))
      =ᶠ[𝓝 0] fun t => (t : ℂ) * z n t := by
    intro n _
    filter_upwards [hcomp, hE] with t ht hEt
    have := ht.1 n
    rw [hEt] at this
    push_cast
    linear_combination this
  have hg : (fun t => ψ t g) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [hcomp] with t ht using ht.2
  have hΔ : ∀ n, n ≠ g → ((e n - e g : ℝ) : ℂ) ≠ 0 := fun n hng => by
    exact_mod_cast sub_ne_zero.2 (hGround n hng).ne'
  have h0 : ∀ k, ψ 0 k = if k = g then 1 else 0 := by
    intro k
    split_ifs with hk
    · subst hk; exact hg.self_of_nhds
    · have := (hn k hk).self_of_nhds
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hΔ k hk)
  have hz0 : ∀ n, z n 0 = M n g := by
    intro n
    simp only [hzdef, h0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have cd : ∀ {f : ℝ → ℂ}, ContDiff ℝ 3 f → ∀ j : ℕ, j ≤ 3 → ContDiffAt ℝ j f 0 :=
    fun hf j hj => hf.contDiffAt.of_le (by exact_mod_cast hj)
  have hofmul : ∀ {f : ℝ → ℂ}, ContDiff ℝ 3 f → ContDiff ℝ 3 (fun t : ℝ => (t : ℂ) * f t) :=
    fun hf => Complex.ofRealCLM.contDiff.mul hf
  have hzD : ∀ n, iteratedDeriv 1 (z n) 0 = ∑ k, M n k * iteratedDeriv 1 (fun t => ψ t k) 0 := by
    intro n
    rw [iteratedDeriv_fun_sum fun k _ => cd (contDiff_const.mul (hφ k)) 1 (by norm_num)]
    exact Finset.sum_congr rfl fun k _ => iteratedDeriv_const_mul_field _ _
  have hD1 : ∀ k, iteratedDeriv 1 (fun t => ψ t k) 0 =
      if k = g then 0 else M k g / ((e k - e g : ℝ) : ℂ) := by
    intro k
    split_ifs with hk
    · subst hk; rw [hg.iteratedDeriv_eq 1, iteratedDeriv_const]; simp
    · have h := (hn k hk).iteratedDeriv_eq 1
      have d1 := iteratedDeriv_ofReal_mul ((hz g).mul (hφ k)) (j := 0) (by norm_num)
      have d2 := iteratedDeriv_ofReal_mul (hz k) (j := 0) (by norm_num)
      simp only [zero_add, Nat.cast_zero, iteratedDeriv_zero, one_mul] at d1 d2
      rw [iteratedDeriv_fun_add (cd (contDiff_const.mul (hφ k)) 1 (by norm_num))
        (cd (hofmul ((hz g).mul (hφ k))) 1 (by norm_num)), iteratedDeriv_const_mul_field, d1, d2,
        hz0, hz0, h0, ite_eq_right hk, mul_zero, add_zero] at h
      rw [eq_div_iff (hΔ k hk), mul_comm, h]
  refine ⟨?_, h0, hD1, ?_, ?_⟩
  · filter_upwards [hE] with t ht
    have := congrArg Complex.re ht
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.re_ofReal_mul] at this
    exact this
  · rw [hg.iteratedDeriv_eq 2, iteratedDeriv_const]; simp
  · intro n hng
    have h := (hn n hng).iteratedDeriv_eq 2
    have d1 := iteratedDeriv_ofReal_mul ((hz g).mul (hφ n)) (j := 1) (by norm_num)
    have d2 := iteratedDeriv_ofReal_mul (hz n) (j := 1) (by norm_num)
    have d3 : iteratedDeriv 1 (fun t => z g t * ψ t n) 0 =
        M g g * iteratedDeriv 1 (fun t => ψ t n) 0 := by
      rw [iteratedDeriv_fun_mul (cd (hz g) 1 (by norm_num)) (cd (hφ n) 1 (by norm_num))]
      simp [Finset.sum_range_succ, hz0, h0, hng]
    simp only [Nat.cast_one, one_add_one_eq_two] at d1 d2
    rw [iteratedDeriv_fun_add (cd (contDiff_const.mul (hφ n)) 2 (by norm_num))
      (cd (hofmul ((hz g).mul (hφ n))) 2 (by norm_num)), iteratedDeriv_const_mul_field, d1, d2,
      d3, hzD] at h
    linear_combination h

private lemma branch_energy_deriv (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) (M : Matrix ι ι ℂ) (hM : M = ∑ a, (u a : ℂ) • μ a)
    {j : ℕ} (hj : j ≤ 2) :
    iteratedDeriv (j + 1) E 0 =
      -((j + 1) * (∑ k, M g k * iteratedDeriv j (fun t => ψ t k) 0).re) := by
  obtain ⟨hEq, -⟩ := branch_data e μ g u E ψ hGround hB M hM
  have hφ : ∀ k, ContDiff ℝ 3 (fun t => ψ t k) := fun k => contDiff_pi.1 hB.1 k
  have hw : ContDiff ℝ 3 (fun t => ∑ k, M g k * ψ t k) :=
    ContDiff.sum fun k _ => contDiff_const.mul (hφ k)
  have hwr : ContDiff ℝ 3 (fun t => (∑ k, M g k * ψ t k).re) := Complex.reCLM.contDiff.comp hw
  rw [hEq.iteratedDeriv_eq, iteratedDeriv_const_sub (Nat.succ_pos j), iteratedDeriv_neg,
    iteratedDeriv_id_mul hwr hj]
  have hre := iteratedDeriv_clm_comp Complex.reCLM hw (i := j) (by omega) 0
  simp only [Complex.reCLM_apply] at hre
  rw [hre, iteratedDeriv_fun_sum fun k _ =>
    (contDiff_const.mul (hφ k)).contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 3))]
  simp only [iteratedDeriv_const_mul_field]

omit [Fintype κ] in
/-- The polarizability form in terms of the dipole component along `u`. -/
private lemma sosPolarizability_contract (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    [Fintype κ] :
    u ⬝ᵥ sosPolarizability e μ g *ᵥ u = 2 * (∑ n ∈ Finset.univ.erase g,
      (∑ a, (u a : ℂ) • μ a) g n * (∑ a, (u a : ℂ) • μ a) n g / ((e n - e g : ℝ) : ℂ)).re := by
  simp only [dotProduct, mulVec, sosPolarizability, of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Complex.div_ofReal_re,
    Finset.sum_div]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a => ∑ n ∈ _, _)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun n _ => ?_
  rw [show (u b : ℂ) * μ b g n * ((u a : ℂ) * μ a n g) = ((u b * u a : ℝ) : ℂ) * (μ b g n * μ a n g)
    by push_cast; ring, Complex.re_ofReal_mul]
  ring

/-- Splitting off the reference level from a sum weighted by the first-order response. -/
private lemma sum_firstResponse (e : ι → ℝ) (g : ι) (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ k, x k * (if k = g then 0 else M k g / ((e k - e g : ℝ) : ℂ)) =
      ∑ k ∈ Finset.univ.erase g, x k * M k g / ((e k - e g : ℝ) : ℂ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), ite_eq_left rfl, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk), mul_div_assoc]

end Branch

/-- **RS-10.4 · Zero-field value of the branch.** An intermediate-normalized eigenvalue branch
through `g` starts at `E(0) = e g`. -/
theorem branchEnergy_zero (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) (hB : IsFieldEigenBranch e μ g u E ψ) : E 0 = e g := by
  obtain ⟨h1, h2⟩ := hB.2.self_of_nhds
  have := congrFun h1 g
  rw [fieldHamiltonian_smul_mulVec_apply, h2] at this
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, mul_one, Pi.smul_apply, smul_eq_mul,
    h2] at this
  exact_mod_cast this.symm

/-- **RS-10.5 · First derivative: the permanent dipole.** For a non-degenerate ground level,
`dE/dt (0) = −d·u` with `d_a = Re ⟨g|μ_a|g⟩` (Hellmann–Feynman). -/
theorem deriv_branchEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g) (hB : IsFieldEigenBranch e μ g u E ψ) :
    deriv E 0 = -(permanentDipole μ g ⬝ᵥ u) := by
  have h := branch_energy_deriv e μ g u E ψ hGround hB _ rfl (j := 0) (by norm_num)
  obtain ⟨-, h0, -⟩ := branch_data e μ g u E ψ hGround hB _ rfl
  rw [← iteratedDeriv_one, h]
  simp only [iteratedDeriv_zero, h0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Nat.cast_zero, zero_add, one_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, dotProduct,
    permanentDipole]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **RS-10.6 · Second derivative: the sum-over-states polarizability.** For a non-degenerate
ground level, `d²E/dt² (0) = −uᵀ α u` with RS-02's `α_ab = 2 Σ_{n≠g} Re(μ_a,gn μ_b,ng)/(e n − e g)`. -/
theorem iteratedDeriv_two_branchEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) :
    iteratedDeriv 2 E 0 = -(u ⬝ᵥ sosPolarizability e μ g *ᵥ u) := by
  have h := branch_energy_deriv e μ g u E ψ hGround hB _ rfl (j := 1) (by norm_num)
  obtain ⟨-, -, hD1, -⟩ := branch_data e μ g u E ψ hGround hB _ rfl
  simp only [Nat.cast_one, one_add_one_eq_two] at h
  rw [h, sosPolarizability_contract]
  simp only [hD1, sum_firstResponse]

/-- **RS-10.7 · Third derivative: the Orr–Ward static first hyperpolarizability.** For a
non-degenerate ground level, `d³E/dt³ (0) = −Σ_abc β_abc u_a u_b u_c`; for a single field component
(`u = e_a`) this is `−d³E/dF³ = β_aaa = 6 Σ_{m,n≠g} μ_gm μ̄_mn μ_ng / ((E_m − E_g)(E_n − E_g))`. -/
theorem iteratedDeriv_three_branchEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) :
    iteratedDeriv 3 E 0 = -∑ a, ∑ b, ∑ c, sosHyperpolarizability e μ g a b c * u a * u b * u c := by
  set M := ∑ a, (u a : ℂ) • μ a with hM
  have h := branch_energy_deriv e μ g u E ψ hGround hB M hM (j := 2) (by norm_num)
  obtain ⟨-, -, hD1, hD2g, hD2⟩ := branch_data e μ g u E ψ hGround hB M hM
  have hΔ : ∀ n, n ≠ g → ((e n - e g : ℝ) : ℂ) ≠ 0 := fun n hng => by
    exact_mod_cast sub_ne_zero.2 (hGround n hng).ne'
  have key : ∀ m ∈ Finset.univ.erase g, M g m * iteratedDeriv 2 (fun t => ψ t m) 0 =
      2 * ∑ n ∈ Finset.univ.erase g, M g m * (M m n - if m = n then M g g else 0) * M n g /
        (((e m - e g) * (e n - e g) : ℝ) : ℂ) := by
    intro m hm
    have hmg := Finset.ne_of_mem_erase hm
    have hD2m := eq_div_of_mul_eq (hΔ m hmg) ((mul_comm _ _).trans (hD2 m hmg))
    rw [hD2m, hD1 m, ite_eq_right hmg]
    simp only [hD1, sum_firstResponse]
    have hsplit : ∀ n, M g m * (M m n - if m = n then M g g else 0) * M n g /
        (((e m - e g) * (e n - e g) : ℝ) : ℂ) =
        M g m * M m n * M n g / (((e m - e g) * (e n - e g) : ℝ) : ℂ) -
          if m = n then M g m * M g g * M m g / (((e m - e g) * (e m - e g) : ℝ) : ℂ) else 0 := by
      intro n
      split_ifs with hmn
      · subst hmn; ring
      · ring
    rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left hm]
    have hs : ∑ x ∈ Finset.univ.erase g, M g m * M m x * M x g / (((e m - e g) * (e x - e g) : ℝ) : ℂ)
        = M g m * (∑ i ∈ Finset.univ.erase g, M m i * M i g / ((e i - e g : ℝ) : ℂ)) /
          ((e m - e g : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]; ring
    rw [hs, Complex.ofReal_mul]
    ring
  have hsum : ∑ k, M g k * iteratedDeriv 2 (fun t => ψ t k) 0 = 2 * orrWardTerm e g M M M := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), hD2g, mul_zero, zero_add,
      Finset.sum_congr rfl key, ← Finset.mul_sum]
    rfl
  show iteratedDeriv (2 + 1) E 0 = _
  rw [h, hsum, sosHyperpolarizability_contract, ← hM]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  norm_num
  ring

/-- **RS-10.8 · The quadratic Taylor term of the branch is the second-order Rayleigh–Schrödinger
energy.** For Hermitian dipole components, `E''(0) t²/2 = E⁽²⁾(t u)` (RS-02's
`secondOrderFieldEnergy`). -/
theorem branchEnergy_taylor_two (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) (t : ℝ) :
    iteratedDeriv 2 E 0 / 2 * t ^ 2 = secondOrderFieldEnergy e μ g (t • u) := by
  rw [iteratedDeriv_two_branchEnergy e μ g u E ψ hGround hB, secondOrderFieldEnergy_eq e μ g hHerm,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- **RS-10.9 · The cubic Taylor term of the branch is the third-order Rayleigh–Schrödinger
energy.** For Hermitian dipole components, `E'''(0) t³/6 = E⁽³⁾(t u)`. -/
theorem branchEnergy_taylor_three (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) (t : ℝ) :
    ((iteratedDeriv 3 E 0 / 6 * t ^ 3 : ℝ) : ℂ) = thirdOrderFieldEnergy e μ g (t • u) := by
  rw [iteratedDeriv_three_branchEnergy e μ g u E ψ hGround hB, thirdOrderFieldEnergy_eq e μ g hHerm]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, neg_mul, neg_div, Finset.sum_div,
    Finset.sum_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring)

end Coelestis.Response
