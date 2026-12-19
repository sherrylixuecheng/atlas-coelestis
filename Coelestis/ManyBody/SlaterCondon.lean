import QM.ManyBody.Wavefunction.Brillouin
import Coelestis.Correlation.MollerPlesset

/-!
# MB-32 · Slater–Condon discharge of the Møller–Plesset hypotheses (proof)

Proofs of the statements in `CoelestisStatements/ManyBody/SlaterCondon.lean`, under the same
names. The definitions, setting, assumptions and what is not covered are documented there.
Catalogue id MB-32; the upstream lean_dft rules are MB-31.

**Proof sketch.**
* Rules (items 1–4). `hamDet` is a submatrix of lean_dft's `ham h V`. Given `g \ s = {i}` and
  `s \ g = {a}`, `s = insert a (g.erase i)`, and for doubles
  `s = insert a (insert b ((g.erase i).erase j))`. These follow from finset extensionality and
  propositional reasoning. lean_dft `ham_apply_single` and `ham_apply_double` then give the
  element, and the single-substitution bracket is `fockMatrix` by definition.
  For three or more substitutions, `|s \ g| = |g \ s|` for equal-size sets, and lean_dft
  `ham_apply_eq_zero` applies.
* CR-04 hypotheses (items 6–8). `mpHamiltonian (detEnergy ε) (H − diagonal) = H`. Brillouin
  follows from item 2 and `hFockBlock`. Truncation is item 4. For doubles `s ≠ g`, so
  `W_sg = H_sg = ± ⟨ab||ij⟩`, and `|doubleSign|² = 1` because each Jordan–Wigner sign is `(−1)^k`.
* Items 9–10. Apply CR-04 `mp2_spinOrbital` and `moller_plesset`. `W` is Hermitian as a principal
  submatrix of the Hermitian `ham h V` minus a real diagonal. `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩ = H_gg`
  by item 1.
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody Coelestis.Correlation Coelestis.QuantumFoundations

variable {M N : ℕ}

/-- The second-quantized Hamiltonian `H = Σ h_pq c†_p c_q + ½ Σ V_{pq,rs} c†_p c†_q c_s c_r`
(lean_dft `ham h V`) restricted to the `N`-electron determinants: `⟨Φ_s|H|Φ_t⟩`. -/
noncomputable def hamDet (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    Matrix (Determinant (Fin M) N) (Determinant (Fin M) N) ℂ :=
  (ham h V).submatrix Subtype.val Subtype.val

/-- The Møller–Plesset fluctuation potential `W = H − F` in the determinant basis, with
`F = diagonal (Σ_{p ∈ s} ε_p)` the unperturbed operator `Σ_p ε_p c†_p c_p`. -/
noncomputable def mpFluctuation (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) :
    Matrix (Determinant (Fin M) N) (Determinant (Fin M) N) ℂ :=
  hamDet h V - Matrix.diagonal (fun s => (detEnergy ε s : ℂ))

/-- The antisymmetrized two-electron integral of a double substitution `ij → ab`,
`½ (V_{ab,ij} − V_{ab,ji} − V_{ba,ij} + V_{ba,ji})`. For a tensor with the pair symmetry
`V_{ab,ij} = V_{ba,ji}` this is `⟨ab||ij⟩ = V_{ab,ij} − V_{ab,ji}`. -/
noncomputable def antisymmetrizedIntegral (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) : ℂ :=
  2⁻¹ * (V (a, b) (i, j) - V (a, b) (j, i) - V (b, a) (i, j) + V (b, a) (j, i))

/-! ### Auxiliary lemmas -/

/-- Two `N`-electron determinants differ by equally many orbitals in each direction. -/
private theorem det_card_sdiff_comm (g s : Determinant (Fin M) N) :
    (s.val \ g.val).card = (g.val \ s.val).card := by
  have h1 := Finset.card_sdiff_add_card_inter s.val g.val
  have h2 := Finset.card_sdiff_add_card_inter g.val s.val
  rw [Finset.inter_comm] at h2
  rw [s.2] at h1
  rw [g.2] at h2
  omega

private theorem normSq_jwSign (i : Fin M) (t : Finset (Fin M)) :
    Complex.normSq (jwSign i t) = 1 := by
  rw [jwSign, map_pow, Complex.normSq_neg, map_one, one_pow]

private theorem normSq_doubleSign (S : Finset (Fin M)) (i j a b : Fin M) :
    Complex.normSq (doubleSign S i j a b) = 1 := by
  simp only [doubleSign, map_mul, normSq_jwSign, mul_one]

private theorem star_pi_single_one {ι : Type*} [DecidableEq ι] (g : ι) :
    star (Pi.single g (1 : ℂ) : ι → ℂ) = Pi.single g 1 := by
  funext t
  by_cases ht : t = g
  · subst ht; simp
  · simp [ht]

private theorem mpFluctuation_apply_ne (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ)
    {s t : Determinant (Fin M) N} (hst : s ≠ t) :
    mpFluctuation h V ε s t = hamDet h V s t := by
  rw [mpFluctuation, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hst, sub_zero]

/-! ### The Slater–Condon rules on `N`-electron determinants -/

/-- **MB-32.1 · Diagonal rule.**
`⟨Φ_g|H|Φ_g⟩ = Σ_{i ∈ g} h_ii + ½ Σ_{i,j ∈ g} (V_{ij,ij} − V_{ij,ji})`. -/
theorem hamDet_diag (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g : Determinant (Fin M) N) :
    hamDet h V g g =
      ∑ i ∈ g.val, h i i + 2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) := by
  exact ham_apply_diag h V g.val

/-- **MB-32.2 · Single-substitution rule.** If `s` replaces `i ∈ g` by `a ∉ g`
(`g \ s = {i}`, `s \ g = {a}`), then `⟨Φ_s|H|Φ_g⟩ = ± F_ai`, with `F` the Fock matrix of `Φ_g`
(lean_dft `fockMatrix`) and the CAR sign `singleSign g i a`. -/
theorem hamDet_single (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g s : Determinant (Fin M) N) (i a : Fin M)
    (hocc : g.val \ s.val = {i}) (hvirt : s.val \ g.val = {a}) :
    hamDet h V s g = singleSign g.val i a * fockMatrix h V g.val a i := by
  have hi : i ∈ g.val \ s.val := by rw [hocc]; exact Finset.mem_singleton_self i
  have ha : a ∈ s.val \ g.val := by rw [hvirt]; exact Finset.mem_singleton_self a
  have hset : s.val = insert a (g.val.erase i) := by
    ext x
    have h1 := Finset.ext_iff.mp hocc x
    have h2 := Finset.ext_iff.mp hvirt x
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  show ham h V s.val g.val = _
  rw [hset, ham_apply_single h V (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp ha).2]
  rfl

/-- **MB-32.3 · Double-substitution rule.** If `s` replaces `i, j ∈ g` by `a, b ∉ g`
(`g \ s = {i, j}`, `s \ g = {a, b}`), then `⟨Φ_s|H|Φ_g⟩ = ± ⟨ab||ij⟩`, with the CAR sign
`doubleSign g i j a b`. -/
theorem hamDet_double (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g s : Determinant (Fin M) N)
    (i j a b : Fin M) (hij : i ≠ j) (hab : a ≠ b)
    (hocc : g.val \ s.val = {i, j}) (hvirt : s.val \ g.val = {a, b}) :
    hamDet h V s g = doubleSign g.val i j a b * antisymmetrizedIntegral V i j a b := by
  have hi : i ∈ g.val \ s.val := by rw [hocc]; simp
  have hj : j ∈ g.val \ s.val := by rw [hocc]; simp
  have ha : a ∈ s.val \ g.val := by rw [hvirt]; simp
  have hb : b ∈ s.val \ g.val := by rw [hvirt]; simp
  have hset : s.val = insert a (insert b ((g.val.erase i).erase j)) := by
    ext x
    have h1 := Finset.ext_iff.mp hocc x
    have h2 := Finset.ext_iff.mp hvirt x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  show ham h V s.val g.val = _
  rw [hset, ham_apply_double h V (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 hij
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).2 hab]
  rfl

/-- **MB-32.4 · Three or more substitutions.** If `s` differs from `g` by more than two
orbitals, `⟨Φ_s|H|Φ_g⟩ = 0`. -/
theorem hamDet_eq_zero_of_two_lt (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g s : Determinant (Fin M) N)
    (hrank : 2 < excitationRank g s) :
    hamDet h V s g = 0 := by
  have hrank' : 2 < (s.val \ g.val).card := hrank
  have hcard := det_card_sdiff_comm g s
  show ham h V s.val g.val = 0
  exact ham_apply_eq_zero h V (by omega)

/-- **MB-32.5 · Antisymmetry of `⟨ab||ij⟩` in the occupied pair.** -/
theorem antisymmetrizedIntegral_swap_occ (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) :
    antisymmetrizedIntegral V j i a b = -antisymmetrizedIntegral V i j a b := by
  unfold antisymmetrizedIntegral
  ring

/-- **MB-32.6 · Antisymmetry of `⟨ab||ij⟩` in the virtual pair.** -/
theorem antisymmetrizedIntegral_swap_virt (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) :
    antisymmetrizedIntegral V i j b a = -antisymmetrizedIntegral V i j a b := by
  unfold antisymmetrizedIntegral
  ring

/-! ### Discharging the hypotheses of CR-04.8 and CR-04.9 -/

/-- The Møller–Plesset split `F + W` of the determinant Hamiltonian returns `H`. -/
theorem mpHamiltonian_mpFluctuation (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) :
    mpHamiltonian (detEnergy ε) (mpFluctuation (N := N) h V ε) = hamDet h V := by
  unfold mpHamiltonian mpFluctuation
  abel

/-- The fluctuation potential is Hermitian when `H` is. -/
theorem mpFluctuation_isHermitian (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ)
    (hHerm : (ham h V).IsHermitian) :
    (mpFluctuation (N := N) h V ε).IsHermitian := by
  have hD : (Matrix.diagonal (fun s : Determinant (Fin M) N => (detEnergy ε s : ℂ))).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    show star _ = _
    funext s
    simp [Complex.star_def]
  unfold mpFluctuation hamDet
  exact (hHerm.submatrix Subtype.val).sub hD

/-- **MB-32.7 · Brillouin hypothesis of CR-04.8/.9.** If the Fock matrix of `Φ_g` has no
occupied–virtual block (`F_ai = 0`, which lean_dft `fockMatrix_eq_zero` derives for a
Hartree–Fock stationary determinant), `H` does not couple `Φ_g` to single substitutions. -/
theorem brillouin_singles (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0) :
    ∀ s, excitationRank g s = 1 → mpHamiltonian (detEnergy ε) (mpFluctuation h V ε) s g = 0 := by
  intro s hs
  rw [mpHamiltonian_mpFluctuation]
  have hs1 : (s.val \ g.val).card = 1 := hs
  have hs2 : (g.val \ s.val).card = 1 := by rw [← det_card_sdiff_comm g s]; exact hs1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs1
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs2
  have hiS : i ∈ g.val \ s.val := by rw [hi]; exact Finset.mem_singleton_self i
  have haS : a ∈ s.val \ g.val := by rw [ha]; exact Finset.mem_singleton_self a
  rw [hamDet_single h V g s i a hi ha,
    hFockBlock i (Finset.mem_sdiff.mp hiS).1 a (Finset.mem_sdiff.mp haS).2, mul_zero]

/-- **MB-32.8 · Two-body truncation hypothesis of CR-04.8/.9.** -/
theorem twoBody_truncation (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N) :
    ∀ s, 2 < excitationRank g s → mpHamiltonian (detEnergy ε) (mpFluctuation h V ε) s g = 0 := by
  intro s hs
  rw [mpHamiltonian_mpFluctuation]
  exact hamDet_eq_zero_of_two_lt h V g s hs

/-- **MB-32.9 · Slater–Condon doubles hypothesis of CR-04.8/.9.**
`|⟨Φ_{ij}^{ab}|W|Φ_g⟩|² = |⟨ab||ij⟩|²`. -/
theorem doubles_normSq (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N) :
    ∀ (s : Determinant (Fin M) N) (i j a b : Fin M), i ≠ j → a ≠ b →
      g.val \ s.val = {i, j} → s.val \ g.val = {a, b} →
      Complex.normSq (mpFluctuation h V ε s g) =
        Complex.normSq (antisymmetrizedIntegral V i j a b) := by
  intro s i j a b hij hab hocc hvirt
  have hi : i ∈ g.val \ s.val := by rw [hocc]; simp
  have hsg : s ≠ g := by
    intro he
    subst s
    simpa using hi
  rw [mpFluctuation_apply_ne h V ε hsg, hamDet_double h V g s i j a b hij hab hocc hvirt,
    Complex.normSq_mul, normSq_doubleSign, one_mul]

/-- **MB-32.12 · Spin-orbital MP2 from the second-quantized Hamiltonian.** For the lean_dft
one- plus two-body Hamiltonian, any orbital energies `ε` and a reference determinant whose Fock
matrix has no occupied–virtual block, the MP2 sum of CR-04 equals
`¼ Σ_{i,j ∈ occ} Σ_{a,b ∉ occ} |⟨ab||ij⟩|² / (ε_i + ε_j − ε_a − ε_b)`. -/
theorem mp2_spinOrbital_of_slaterCondon (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0) :
    mp2Energy (detEnergy ε) (mpFluctuation h V ε) g =
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) := by
  exact mp2_spinOrbital ε (mpFluctuation h V ε) g (antisymmetrizedIntegral V)
    (antisymmetrizedIntegral_swap_occ V) (antisymmetrizedIntegral_swap_virt V)
    (brillouin_singles h V ε g hFockBlock) (twoBody_truncation h V ε g) (doubles_normSq h V ε g)

/-- **MB-32.13 · Møller–Plesset through second order from the second-quantized Hamiltonian.**
For a Hermitian lean_dft Hamiltonian, an aufbau reference whose Fock matrix has no
occupied–virtual block, and any solution of the Rayleigh–Schrödinger equations for `F + W`:
`E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`; `E⁽⁰⁾ + E⁽¹⁾` is the Slater–Condon diagonal element (the Hartree–Fock
energy); `E⁽²⁾` is the spin-orbital MP2 formula; and it is `≤ 0`. -/
theorem moller_plesset_of_slaterCondon (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0)
    (ψ : ℕ → Determinant (Fin M) N → ℂ) (E : ℕ → ℂ)
    (hRS : RSEquations (detEnergy ε) (mpFluctuation h V ε) g ψ E) :
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      E 2 = (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 := by
  obtain ⟨hE0, hE1, hE2, hneg⟩ := moller_plesset ε (mpFluctuation h V ε) g haufbau
    (mpFluctuation_isHermitian h V ε hHerm) (antisymmetrizedIntegral V)
    (antisymmetrizedIntegral_swap_occ V) (antisymmetrizedIntegral_swap_virt V)
    (brillouin_singles h V ε g hFockBlock) (twoBody_truncation h V ε g) (doubles_normSq h V ε g)
    ψ E hRS
  refine ⟨hE0, ?_, hE2, hneg⟩
  rw [hE1, mpHamiltonian_mpFluctuation, hRS.reference, star_pi_single_one, single_one_dotProduct,
    Matrix.mulVec_single_one]
  exact hamDet_diag h V g

end Coelestis.ManyBody
