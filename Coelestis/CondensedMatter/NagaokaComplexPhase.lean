import Coelestis.CondensedMatter.NagaokaOneHole

/-!
# CD-11 · Nagaoka's theorem for one hole at U = ∞: uniqueness up to a complex phase

Theory: in the Tasaki form of Nagaoka's theorem (CD-55), the ground state of the U = ∞
one-hole Hubbard Hamiltonian in a connected fixed-population sector is unique. CD-55.2 states
this among real amplitudes in the hole gauge, i.e. up to a real factor. Quantum states are
complex vectors; this module extends the result to every complex amplitude on the sector: the
minimal energy is still `−k‖ψ‖²` and it is attained exactly by complex multiples of the Perron
lift, so the ground state is unique up to a complex factor (a phase after normalization).

Setting: as in `NagaokaOneHole`: sites `Fin sites`, spin orbitals `Fin modes` labelled by
`e : Fin modes ≃ Fin sites × Bool`, site-major order `horder`, finite CAR matrices, hopping
`T` symmetric, nonnegative, zero on the diagonal, the projected Hamiltonian
`nagaokaHamiltonian e T`. A complex amplitude `w` on the sector with `r` spins `true` gives
the CAR vector `nagaokaStateC e w` with basis phase `(-1)^hole`; for real `w` it is
`nagaokaState e w`.

Assumptions (explicit hypotheses, the same as CD-55.2): `horder`; `T` symmetric,
nonnegative, zero diagonal; the site graph and the fixed-population configuration graph are
connected; the sector is nonempty.

Results:
* `nagaoka_stateC_energy`: the CAR energy of `nagaokaStateC e w` is
  `−∑ₓ∑ᵧ W(x,y) wₓ conj(w_y)`.
* `nagaoka_stateC_norm_sq`: the CAR norm is `∑ₓ |wₓ|²`.
* `nagaoka_one_hole_ground_state_complex` (headline): there are `k` and a positive Perron
  vector `p` of `T` such that for every complex amplitude the energy is real, at least
  `−k‖ψ‖²`, and equal to it exactly when `w` is a complex multiple of the lift of `p`.

Proof sketch: expand the energy as in `nagaoka_state_energy` with complex amplitudes. By the symmetry of the
configuration weight its imaginary part cancels and its real part is the sum of the real
energies of `Re w` and `Im w`, as is the norm. Apply CD-55.2 to both real parts with the same
`k` and `p`; equality forces both to be real multiples of the lift of `p`.

Not covered: identification of the fiber spin operator with the CAR total-spin operator,
vectors outside the one-hole fixed-population subspace, connectivity for specific lattices
other than complete graphs, two or more holes.

Catalogue: CD-103 (CD-103.1; the norm and energy identities are unnumbered helpers),
crosslisted under CD-11. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open scoped BigOperators Matrix ComplexConjugate

namespace Coelestis.CondensedMatter

open QM.ManyBody

variable {sites modes : ℕ}

/-- The CAR vector of a complex sector amplitude, with phase `(-1)^hole`. -/
noncomputable def nagaokaStateC (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (w : OneHoleDownSector (ι := Fin sites) r → ℂ) : Finset (Fin modes) → ℂ := by
  classical
  exact fun s => ∑ x, if oneHoleOccupation e ⟨x.1, x.2.val⟩ = s then
    (-1 : ℂ) ^ (x.1 : ℕ) * w x else 0

/-- For a real amplitude the complex state is the real state of CD-55. -/
theorem nagaokaStateC_ofReal (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    nagaokaStateC e (fun x => (v x : ℂ)) = nagaokaState e v := by
  funext s
  simp only [nagaokaStateC, nagaokaState]

/-- Reindexing a sum through a pushforward (proof-only copy of the private helper of
`NagaokaOneHole`). -/
private theorem ncp_sum_pushforward {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [NonUnitalNonAssocSemiring R] (o : α → β) (c : α → R) (G : β → R) :
    ∑ s, (∑ x, if o x = s then c x else 0) * G s = ∑ x, c x * G (o x) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **Energy of a complex sector state.** -/
theorem nagaoka_stateC_energy (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) {r : ℕ} (w : OneHoleDownSector (ι := Fin sites) r → ℂ) :
    star (nagaokaStateC e w) ⬝ᵥ (nagaokaHamiltonian e T *ᵥ nagaokaStateC e w) =
      -∑ x, ∑ y, (oneHoleSectorWeight T x y : ℂ) * w x * conj (w y) := by
  classical
  let o : OneHoleDownSector (ι := Fin sites) r → Finset (Fin modes) :=
    fun x => oneHoleOccupation e ⟨x.1, x.2.val⟩
  let c : OneHoleDownSector (ι := Fin sites) r → ℂ := fun x => (-1 : ℂ) ^ (x.1 : ℕ) * w x
  have hψ : nagaokaStateC e w = fun s => ∑ x, if o x = s then c x else 0 := by
    funext s
    unfold nagaokaStateC
    congr 1
  have hstar : star (nagaokaStateC e w) = fun s => ∑ x, if o x = s then star (c x) else 0 := by
    rw [hψ]
    funext s
    simp only [Pi.star_apply, star_sum]
    congr 1
    funext x
    split_ifs <;> simp
  have hH (t : Finset (Fin modes)) :
      (nagaokaHamiltonian e T *ᵥ nagaokaStateC e w) t =
        ∑ x, c x * nagaokaHamiltonian e T t (o x) := by
    rw [Matrix.mulVec, dotProduct, hψ]
    simp_rw [mul_comm (nagaokaHamiltonian e T t _)]
    exact ncp_sum_pushforward o c (fun s => nagaokaHamiltonian e T t s)
  rw [dotProduct, hstar]
  simp_rw [hH]
  rw [ncp_sum_pushforward o (fun y => star (c y))
    (fun t => ∑ x, c x * nagaokaHamiltonian e T t (o x))]
  have hent (x y : OneHoleDownSector (ι := Fin sites) r) :
      star (c y) * (c x * nagaokaHamiltonian e T (o y) (o x)) =
        -((oneHoleSectorWeight T x y : ℂ) * w x * conj (w y)) := by
    have h := nagaoka_hamiltonian_entry e horder T hdiag ⟨x.1, x.2.val⟩ ⟨y.1, y.2.val⟩
    change (-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) * nagaokaHamiltonian e T (o y) (o x) =
      -(oneHoleSectorWeight T x y : ℂ) at h
    simp only [c, star_mul', star_pow, star_neg, star_one, Complex.star_def]
    linear_combination (w x * conj (w y)) * h
  simp_rw [Finset.mul_sum, hent]
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib]

/-- **Norm of a complex sector state.** -/
theorem nagaoka_stateC_norm_sq (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (w : OneHoleDownSector (ι := Fin sites) r → ℂ) :
    ∑ s, ‖nagaokaStateC e w s‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
  classical
  let o : OneHoleDownSector (ι := Fin sites) r → Finset (Fin modes) :=
    fun x => oneHoleOccupation e ⟨x.1, x.2.val⟩
  have ho : Function.Injective o := by
    intro x y h
    have h' := oneHoleOccupation_injective e h
    rcases x with ⟨i, σ, hσ⟩
    rcases y with ⟨j, τ, hτ⟩
    simp only [Sigma.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    have : σ = τ := eq_of_heq h2
    subst this
    rfl
  have hpt (s : Finset (Fin modes)) :
      ‖nagaokaStateC e w s‖ ^ 2 = ∑ x, if o x = s then ‖w x‖ ^ 2 else 0 := by
    unfold nagaokaStateC
    by_cases hex : ∃ x, o x = s
    · obtain ⟨x₀, hx₀⟩ := hex
      have hone (f : OneHoleDownSector (ι := Fin sites) r → ℂ) :
          (∑ x, if o x = s then f x else 0) = f x₀ := by
        rw [Finset.sum_eq_single x₀]
        · rw [if_pos hx₀]
        · intro x _ hx
          rw [if_neg (fun h => hx (ho (h.trans hx₀.symm)))]
        · simp
      have hone' : (∑ x, if o x = s then ‖w x‖ ^ 2 else 0) = ‖w x₀‖ ^ 2 := by
        rw [Finset.sum_eq_single x₀]
        · rw [if_pos hx₀]
        · intro x _ hx
          rw [if_neg (fun h => hx (ho (h.trans hx₀.symm)))]
        · simp
      change ‖∑ x, if o x = s then (-1 : ℂ) ^ (x.1 : ℕ) * w x else 0‖ ^ 2 = _
      rw [hone, hone', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    · push Not at hex
      change ‖∑ x, if o x = s then (-1 : ℂ) ^ (x.1 : ℕ) * w x else 0‖ ^ 2 = _
      simp [hex]
  simp_rw [hpt]
  simpa using ncp_sum_pushforward o (fun x => ‖w x‖ ^ 2) (fun _ => (1 : ℝ))

/-- **Nagaoka's theorem, one hole at U = ∞, complex amplitudes.** In a connected
fixed-population sector, the ground state of the projected Hubbard hopping among all complex
amplitudes has energy `−k‖ψ‖²` and is unique up to a complex factor. -/
theorem nagaoka_one_hole_ground_state_complex (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hsym : ∀ i j, T i j = T j i) (hnonneg : ∀ i j, 0 ≤ T i j) (hdiag : ∀ i, T i i = 0)
    [Nonempty (Fin sites)] (N r : ℕ) [Nonempty (OneHoleDownSector (ι := Fin sites) r)]
    (enum : ∀ i : Fin sites, Fin N ≃ {j : Fin sites // j ≠ i})
    (hsite : ∀ i j, Relation.ReflTransGen (fun a b => 0 < T a b) i j)
    (hconn : ∀ x y : OneHoleDownSector (ι := Fin sites) r,
      Relation.ReflTransGen
        (fun a b : OneHoleDownSector (ι := Fin sites) r =>
          0 < T a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y) :
    ∃ (k : ℝ) (p : Fin sites → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, T i j * p j = k * p i) ∧
      ∀ w : OneHoleDownSector (ι := Fin sites) r → ℂ,
        let ψ := nagaokaStateC e w
        let E := star ψ ⬝ᵥ (nagaokaHamiltonian e T *ᵥ ψ)
        let n := ∑ s, ‖ψ s‖ ^ 2
        E.im = 0 ∧ -k * n ≤ E.re ∧
          (E.re = -k * n ↔ ∃ c : ℂ, ∀ x, w x = c * (p x.1 : ℂ)) := by
  classical
  obtain ⟨k, p, hp, hk, hall⟩ := nagaoka_one_hole_ground_state e horder T hsym hnonneg hdiag
    N r enum hsite hconn
  refine ⟨k, p, hp, hk, fun w => ?_⟩
  set a : OneHoleDownSector (ι := Fin sites) r → ℝ := fun x => (w x).re with ha
  set b : OneHoleDownSector (ι := Fin sites) r → ℝ := fun x => (w x).im with hb
  have hWsymm (x y : OneHoleDownSector (ι := Fin sites) r) : oneHoleSectorWeight T x y = oneHoleSectorWeight T y x := by
    unfold oneHoleSectorWeight
    exact oneHole_config_weight_symmetric T hsym _ _
  set Q : (OneHoleDownSector (ι := Fin sites) r → ℝ) → ℝ :=
    fun v => ∑ x, ∑ y, oneHoleSectorWeight T x y * v x * v y with hQ
  -- The real parts.
  have hreal (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
      -k * (∑ x, v x ^ 2) ≤ -Q v ∧ (-Q v = -k * (∑ x, v x ^ 2) ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) := by
    have h := hall v
    simp only [] at h
    rw [nagaoka_state_energy e horder T hdiag v, nagaoka_state_norm_sq e v] at h
    simp only [Complex.neg_re, Complex.ofReal_re] at h
    exact ⟨h.2.1, h.2.2.1⟩
  -- The complex energy in terms of the real and imaginary parts.
  have hE := nagaoka_stateC_energy e horder T hdiag w
  have hn := nagaoka_stateC_norm_sq e w
  have hterm_re (x y : OneHoleDownSector (ι := Fin sites) r) :
      ((oneHoleSectorWeight T x y : ℂ) * w x * conj (w y)).re = oneHoleSectorWeight T x y * a x * a y + oneHoleSectorWeight T x y * b x * b y := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, ha, hb]
    ring
  have hterm_im (x y : OneHoleDownSector (ι := Fin sites) r) :
      ((oneHoleSectorWeight T x y : ℂ) * w x * conj (w y)).im = oneHoleSectorWeight T x y * b x * a y - oneHoleSectorWeight T x y * a x * b y := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, ha, hb]
    ring
  have hEre : (star (nagaokaStateC e w) ⬝ᵥ (nagaokaHamiltonian e T *ᵥ nagaokaStateC e w)).re =
      -Q a + -Q b := by
    rw [hE, Complex.neg_re, Complex.re_sum]
    simp_rw [Complex.re_sum, hterm_re, Finset.sum_add_distrib]
    simp only [hQ]
    ring
  have hcross : ∑ x, ∑ y, oneHoleSectorWeight T x y * b x * a y = ∑ x, ∑ y, oneHoleSectorWeight T x y * a x * b y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hWsymm]
    ring
  have hEim : (star (nagaokaStateC e w) ⬝ᵥ (nagaokaHamiltonian e T *ᵥ nagaokaStateC e w)).im =
      0 := by
    rw [hE, Complex.neg_im, Complex.im_sum]
    simp_rw [Complex.im_sum, hterm_im, Finset.sum_sub_distrib]
    rw [hcross]
    ring
  have hnorm : ∑ s, ‖nagaokaStateC e w s‖ ^ 2 = (∑ x, a x ^ 2) + ∑ x, b x ^ 2 := by
    rw [hn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ha, hb]
    ring
  obtain ⟨hla, hea⟩ := hreal a
  obtain ⟨hlb, heb⟩ := hreal b
  simp only []
  rw [hEre, hEim, hnorm]
  refine ⟨rfl, by linarith, ?_⟩
  constructor
  · intro heq
    have h1 : -Q a = -k * ∑ x, a x ^ 2 := by linarith
    have h2 : -Q b = -k * ∑ x, b x ^ 2 := by linarith
    obtain ⟨c1, hc1⟩ := hea.1 h1
    obtain ⟨c2, hc2⟩ := heb.1 h2
    refine ⟨(c1 : ℂ) + (c2 : ℂ) * Complex.I, fun x => ?_⟩
    apply Complex.ext
    · have := hc1 x
      simp only [ha] at this
      simp [this]
    · have := hc2 x
      simp only [hb] at this
      simp [this]
  · rintro ⟨c, hc⟩
    have h1 : ∀ x, a x = c.re * p x.1 := fun x => by
      simp only [ha, hc x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2 : ∀ x, b x = c.im * p x.1 := fun x => by
      simp only [hb, hc x, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have e1 := hea.2 ⟨c.re, h1⟩
    have e2 := heb.2 ⟨c.im, h2⟩
    linarith

end Coelestis.CondensedMatter
