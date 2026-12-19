import Coelestis.SolidElectronic.WannierFunctions

/-!
# BS-15 · Marzari–Vanderbilt spread: `Ω = Ω_I + Ω̃` with gauge-invariant `Ω_I` 

**Theory.** Marzari and Vanderbilt (1997) measure how localized a set of `J` Wannier functions
is by the total quadratic spread `Ω = Σ_n [⟨r²⟩_n − |⟨r⟩_n|²]`. On a discrete k-grid all the
information enters through the overlap matrices between the cell-periodic Bloch parts at
neighbouring grid points,

  `M^{(k,b)}_{mn} = ⟨u_{mk} | u_{n,k+b}⟩`,

and the Brillouin-zone derivatives are replaced by finite differences over a shell of
neighbour vectors `b` with weights `w_b`. Their discrete formulas (MV 1997, Sec. III.B) are

* centre `⟨r⟩_n = −(1/N) Σ_{k,b} w_b b Im ln M^{(k,b)}_{nn}`,
* second moment `⟨r²⟩_n = (1/N) Σ_{k,b} w_b {[1 − |M^{(k,b)}_{nn}|²] + [Im ln M^{(k,b)}_{nn}]²}`,
* `Ω_I = (1/N) Σ_{k,b} w_b (J − Σ_{mn} |M^{(k,b)}_{mn}|²)`,
* `Ω_OD = (1/N) Σ_{k,b} w_b Σ_{m≠n} |M^{(k,b)}_{mn}|²`,
* `Ω_D = (1/N) Σ_{k,b} w_b Σ_n (−Im ln M^{(k,b)}_{nn} − b·⟨r⟩_n)²`,

with `Ω̃ = Ω_OD + Ω_D`. `N` is the number of k-points. `Im ln z` is `(Complex.log z).im`, the
principal branch `arg z ∈ (−π, π]`, which is MV's choice for the discrete formulas. The
decomposition holds for every real value of these phases, so the branch plays no role in
result (1). The finite-difference weights satisfy MV's completeness condition (their Eq. (B1))
`Σ_b w_b b_α b_β = δ_αβ`.

**Setting.** The finite periodic lattice of BS-05 (`Coelestis.SolidElectronic.IsBlochFamily`):
cells form a finite abelian group `G`, orbitals a finite type `m`, states lie in
`EuclideanSpace ℂ (G × m)`, crystal momenta are characters `k : AddChar G ℂ`
(`k(R) = e^{ik·R}`; the k-grid of lean_dft `QM.Finite.kPoint`). A composite group of `J` bands
is `ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)`, one state `ψ_{nk}` per band and
grid point. The cell-periodic part is `u_{nk}(R, i) = e^{−ik·R} ψ_{nk}(R, i)`
(`periodicPart`); for a Bloch family it does not depend on the cell `R`
(`periodicPart_translate`). A neighbour `b` of the shell is given twice: as the character
`bChar b` (the grid step, so `k + b` is the character product `k * bChar b`) and as its
Cartesian vector `bVec b ∈ ℝᵈ`, used in the centre and in `Ω_D`. The inner product is
Mathlib's, summed over the whole supercell; with `ψ_{nk}` normalized to one this is MV's
cell inner product of the `u`'s.

The spread functionals are defined for any family of `J × J` overlap matrices over any finite
k-set `K` (`spread`, `spreadI`, `spreadOD`, `spreadD`, `spreadTilde`); the lattice overlap is
`overlapMatrix ψ bChar : AddChar G ℂ → B → Matrix (Fin J) (Fin J) ℂ`.

**Assumptions, all explicit hypotheses.**
* `hComplete`: the shell is complete, `Σ_b w_b b_α b_β = δ_αβ` (for (1));
* `hw`: the weights are non-negative (MV take `w_b > 0`) (for (2));
* `hψ`: at each `k` the `J` Bloch states are orthonormal (for `Ω_I ≥ 0`);
* `hU`: every `U(k)` is a `J × J` unitary matrix (for (3)).

**Results.**
1. `spread_eq_add`: `Ω = Ω_I + Ω_OD + Ω_D`, and `spread_eq_spreadI_add_spreadTilde`:
   `Ω = Ω_I + Ω̃`, an identity of the discrete definitions for any overlap matrices.
2. `spreadOD_nonneg`, `spreadD_nonneg`, `spreadTilde_nonneg`; `sum_normSq_overlapMatrix_le`
   (Bessel: `Σ_{mn} |M_{mn}|² ≤ J`) and `spreadI_nonneg`.
3. `overlapMatrix_bandGauge`: under `ψ_{nk} ↦ Σ_m U(k)_{mn} ψ_{mk}` the overlaps transform as
   `M^{(k,b)} ↦ U(k)ᴴ M^{(k,b)} U(k+b)`; `spreadI_bandGauge`: `Ω_I` is unchanged by every
   k-dependent unitary gauge transformation. `orthonormal_bandGauge` and
   `isBlochFamily_bandGauge` show that the transformed bands again satisfy the hypotheses.

**Not covered.** The continuum spread functional and the convergence of the discrete formulas
as the grid is refined (MV Sec. III.A and App. B); the existence of a shell of `b` vectors and
weights satisfying `hComplete` for a given lattice, and the consistency of `bVec b` with the
character `bChar b` (taken as independent data here); gauge dependence of `Ω̃` and its
minimization (maximally localized Wannier functions, the gradient of `Ω̃` in `U`);
the alternative "Im ln" with a branch chosen continuously along the grid; disentanglement
of entangled bands (Souza–Marzari–Vanderbilt 2001); exponential localization (BS-10, BS-16).

**Proof sketch.** (1) Expanding the square in `Ω_D` gives `Σ (Im ln M_nn)²` plus a cross term
and a `(b·⟨r⟩_n)²` term; by the definition of `⟨r⟩_n` the cross term is `−2|⟨r⟩_n|²`, and by
completeness of the shell the last term is `|⟨r⟩_n|²`; splitting `Σ_{mn}` into diagonal and
off-diagonal parts finishes. (2) Sums of non-negative terms; `Σ_m |⟨u_{mk}, u_{n,k+b}⟩|² ≤ 1`
is Mathlib's Bessel inequality `Orthonormal.sum_inner_products_le`. (3) Linearity of the inner
product gives `M ↦ U(k)ᴴ M U(k+b)`, and `Σ_{mn}|A_{mn}|² = tr(A Aᴴ)` is unchanged by unitary
factors (cyclicity of the trace).

Catalogue id: BS-15.
-/

namespace Coelestis.SolidElectronic

open Finset Matrix
open scoped InnerProductSpace ComplexConjugate

/-! ### The discrete spread functionals (any finite k-set `K`, shell `B`, `J` bands) -/

section Spread

variable {K B : Type*} [Fintype K] [Fintype B] {J d : ℕ}

/-- **Wannier centre** `⟨r⟩_n = −(1/N) Σ_{k,b} w_b b Im ln M^{(k,b)}_{nn}`, a vector in `ℝᵈ`. -/
noncomputable def wannierCentre (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) (n : Fin J) : Fin d → ℝ :=
  fun α => -(Fintype.card K : ℝ)⁻¹ *
    ∑ k, ∑ b, w b * bVec b α * (Complex.log (M k b n n)).im

/-- **Second moment** `⟨r²⟩_n = (1/N) Σ_{k,b} w_b {[1 − |M_nn|²] + [Im ln M_nn]²}`. -/
noncomputable def secondMoment (w : B → ℝ) (M : K → B → Matrix (Fin J) (Fin J) ℂ)
    (n : Fin J) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ *
    ∑ k, ∑ b, w b * ((1 - ‖M k b n n‖ ^ 2) + (Complex.log (M k b n n)).im ^ 2)

/-- **Total spread** `Ω = Σ_n [⟨r²⟩_n − |⟨r⟩_n|²]`. -/
noncomputable def spread (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  ∑ n, (secondMoment w M n - ∑ α, wannierCentre w bVec M n α ^ 2)

/-- **Gauge-invariant part** `Ω_I = (1/N) Σ_{k,b} w_b (J − Σ_{mn} |M_mn|²)`. -/
noncomputable def spreadI (w : B → ℝ) (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ b, w b * (J - ∑ i, ∑ j, ‖M k b i j‖ ^ 2)

/-- **Off-diagonal part** `Ω_OD = (1/N) Σ_{k,b} w_b Σ_{m≠n} |M_mn|²`. -/
noncomputable def spreadOD (w : B → ℝ) (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ b, w b * ∑ i, ∑ j ∈ univ.erase i, ‖M k b i j‖ ^ 2

/-- **Diagonal part** `Ω_D = (1/N) Σ_{k,b} w_b Σ_n (−Im ln M_nn − b·⟨r⟩_n)²`. -/
noncomputable def spreadD (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ b, w b * ∑ n,
    (-(Complex.log (M k b n n)).im - ∑ α, bVec b α * wannierCentre w bVec M n α) ^ 2

/-- **Gauge-dependent part** `Ω̃ = Ω_OD + Ω_D`. -/
noncomputable def spreadTilde (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  spreadOD w M + spreadD w bVec M

end Spread

/-! ### Overlap matrices of a composite band on the finite lattice -/

section Lattice

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m]
variable {B : Type*} [Fintype B] {J : ℕ}

/-- **Cell-periodic part** `u_k(R, i) = e^{−ik·R} ψ_k(R, i)` of a Bloch state. -/
noncomputable def periodicPart (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (k : AddChar G ℂ) : EuclideanSpace ℂ (G × m) :=
  WithLp.toLp 2 fun p => star (k p.1) * ψ k p

/-- **Overlap matrices** `M^{(k,b)}_{mn} = ⟨u_{mk}, u_{n,k+b}⟩`, where the grid step `b` is the
character `bChar b` and `k + b` is the character product. -/
noncomputable def overlapMatrix (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (bChar : B → AddChar G ℂ) (k : AddChar G ℂ) (b : B) : Matrix (Fin J) (Fin J) ℂ :=
  fun i j => ⟪periodicPart (ψ i) k, periodicPart (ψ j) (k * bChar b)⟫_ℂ

/-- **Multiband gauge transformation** `ψ_{nk} ↦ Σ_m U(k)_{mn} ψ_{mk}`. -/
noncomputable def bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (n : Fin J) (k : AddChar G ℂ) :
    EuclideanSpace ℂ (G × m) :=
  ∑ i, U k i n • ψ i k

end Lattice

/-! ### Auxiliary lemmas -/

section Aux

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m]
variable {J : ℕ}

private lemma star_addChar_mul_self (k : AddChar G ℂ) (R : G) : star (k R) * k R = 1 := by
  rw [show star (k R) = k (-R) by rw [AddChar.map_neg_eq_conj]; rfl,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

private lemma inner_periodicPart (ψ φ : AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (k : AddChar G ℂ) :
    ⟪periodicPart ψ k, periodicPart φ k⟫_ℂ = ⟪ψ k, φ k⟫_ℂ := by
  simp only [periodicPart, PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := star_addChar_mul_self k p.1
  simp only [map_mul, ← Complex.star_def, star_star] at h ⊢
  linear_combination (φ k p * star (ψ k p)) * h

omit [Fintype G] in
omit [Fintype m] in
private lemma periodicPart_bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (n : Fin J) (k : AddChar G ℂ) :
    periodicPart (bandGauge U ψ n) k = ∑ i, U k i n • periodicPart (ψ i) k := by
  ext p
  simp only [periodicPart, bandGauge, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

private lemma sum_normSq_eq_trace (X : Matrix (Fin J) (Fin J) ℂ) :
    ((∑ i, ∑ j, ‖X i j‖ ^ 2 : ℝ) : ℂ) = (X * Xᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum,
    Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj']

private lemma sum_normSq_unitary_conj {U V : Matrix (Fin J) (Fin J) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin J) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin J) ℂ)
    (X : Matrix (Fin J) (Fin J) ℂ) :
    ∑ i, ∑ j, ‖(Uᴴ * X * V) i j‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_normSq_eq_trace, sum_normSq_eq_trace]
  have hV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  have hU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  calc (Uᴴ * X * V * (Uᴴ * X * V)ᴴ).trace = (Uᴴ * (X * Xᴴ) * U).trace := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V Vᴴ, hV', Matrix.one_mul]
    _ = (U * Uᴴ * (X * Xᴴ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (X * Xᴴ).trace := by rw [hU', Matrix.one_mul]

end Aux

/-! ### Statements -/

section Spread

variable {K B : Type*} [Fintype K] [Fintype B] {J d : ℕ}

/-- **(1) Decomposition.** For a complete shell, `Σ_b w_b b_α b_β = δ_αβ`, the discrete spread
splits as `Ω = Ω_I + Ω_OD + Ω_D`, for any overlap matrices. -/
theorem spread_eq_add (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (hComplete : ∀ α β, ∑ b, w b * bVec b α * bVec b β = if α = β then 1 else 0)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) :
    spread w bVec M = spreadI w M + spreadOD w M + spreadD w bVec M := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · simp [spread, secondMoment, wannierCentre, spreadI, spreadOD, spreadD]
  set N : ℝ := (Fintype.card K : ℝ) with hNdef
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the k-grid average `Φ F = (1/N) Σ_{k,b} F k b` and its linearity
  set Φ : (K → B → ℝ) → ℝ := fun F => N⁻¹ * ∑ k, ∑ b, F k b with hΦ
  have hΦadd : ∀ F H : K → B → ℝ, Φ (fun k b => F k b + H k b) = Φ F + Φ H := by
    intro F H; simp only [hΦ, Finset.sum_add_distrib, mul_add]
  have hΦmul : ∀ (c : ℝ) (F : K → B → ℝ), Φ (fun k b => c * F k b) = c * Φ F := by
    intro c F; simp only [hΦ, ← Finset.mul_sum]; ring
  have hΦsum : ∀ F : Fin J → K → B → ℝ, Φ (fun k b => ∑ n, F n k b) = ∑ n, Φ (F n) := by
    intro F
    simp only [hΦ, ← Finset.mul_sum]
    congr 1
    exact (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm
  have hΦsumd : ∀ F : Fin d → K → B → ℝ, Φ (fun k b => ∑ α, F α k b) = ∑ α, Φ (F α) := by
    intro F
    simp only [hΦ, ← Finset.mul_sum]
    congr 1
    exact (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm
  have hΦcongr : ∀ F H : K → B → ℝ, (∀ k b, F k b = H k b) → Φ F = Φ H := by
    intro F H h; simp only [hΦ, h]
  set a : K → B → Fin J → ℝ := fun k b n => (Complex.log (M k b n n)).im with ha
  set r := wannierCentre w bVec M with hr
  have hrα : ∀ n α, r n α = -Φ (fun k b => w b * bVec b α * a k b n) := fun _ _ => by
    simp only [hr, wannierCentre, hΦ, ha]; ring
  set s : B → Fin J → ℝ := fun b n => ∑ α, bVec b α * r n α with hs
  -- the cross term equals `−|⟨r⟩_n|²`
  have hA : ∀ n, Φ (fun k b => w b * (a k b n * s b n)) = -∑ α, r n α ^ 2 := by
    intro n
    rw [hΦcongr _ (fun k b => ∑ α, r n α * (w b * bVec b α * a k b n))
      (fun k b => by simp only [hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring),
      hΦsumd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hΦmul, hrα n α]; ring
  -- the square term equals `|⟨r⟩_n|²`, by completeness of the shell
  have hsq : ∀ x : Fin d → ℝ, ∑ b, w b * (∑ α, bVec b α * x α) ^ 2 = ∑ α, x α ^ 2 := by
    intro x
    calc ∑ b, w b * (∑ α, bVec b α * x α) ^ 2
        = ∑ b, ∑ α, ∑ β, x α * x β * (w b * bVec b α * bVec b β) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ α, ∑ β, x α * x β * ∑ b, w b * bVec b α * bVec b β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ α, x α ^ 2 := by
          simp only [hComplete, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true, sq]
  have hB : ∀ n, Φ (fun k b => w b * s b n ^ 2) = ∑ α, r n α ^ 2 := by
    intro n
    simp only [hΦ, hs, hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]
    field_simp
  -- pointwise identity of the integrands
  have hpt : ∀ k b,
      w b * (J - ∑ i, ∑ j, ‖M k b i j‖ ^ 2) + w b * ∑ i, ∑ j ∈ univ.erase i, ‖M k b i j‖ ^ 2 +
        w b * ∑ n, (-a k b n - s b n) ^ 2 =
      ∑ n, (w b * ((1 - ‖M k b n n‖ ^ 2) + a k b n ^ 2) + 2 * (w b * (a k b n * s b n)) +
        w b * s b n ^ 2) := by
    intro k b
    have hdiag : ∑ i, ∑ j, ‖M k b i j‖ ^ 2 =
        ∑ i, ‖M k b i i‖ ^ 2 + ∑ i, ∑ j ∈ univ.erase i, ‖M k b i j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hR : ∑ n, (w b * ((1 - ‖M k b n n‖ ^ 2) + a k b n ^ 2) +
        2 * (w b * (a k b n * s b n)) + w b * s b n ^ 2) =
        w b * (∑ n : Fin J, (1 : ℝ) - ∑ n, ‖M k b n n‖ ^ 2 + ∑ n, (-a k b n - s b n) ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hR, hdiag, show ∑ n : Fin J, (1 : ℝ) = J by simp]
    ring
  -- assemble
  have hI : spreadI w M = Φ (fun k b => w b * (J - ∑ i, ∑ j, ‖M k b i j‖ ^ 2)) := rfl
  have hOD : spreadOD w M =
      Φ (fun k b => w b * ∑ i, ∑ j ∈ univ.erase i, ‖M k b i j‖ ^ 2) := rfl
  have hD : spreadD w bVec M = Φ (fun k b => w b * ∑ n, (-a k b n - s b n) ^ 2) := rfl
  have hS : ∀ n, secondMoment w M n =
      Φ (fun k b => w b * ((1 - ‖M k b n n‖ ^ 2) + a k b n ^ 2)) := fun _ => rfl
  rw [hI, hOD, hD, ← hΦadd, ← hΦadd, hΦcongr _ _ hpt, hΦsum]
  simp only [spread, hS]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hΦadd, hΦadd, hΦmul, hA, hB]
  ring

/-- **(1′)** `Ω = Ω_I + Ω̃`. -/
theorem spread_eq_spreadI_add_spreadTilde (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (hComplete : ∀ α β, ∑ b, w b * bVec b α * bVec b β = if α = β then 1 else 0)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) :
    spread w bVec M = spreadI w M + spreadTilde w bVec M := by
  rw [spread_eq_add w bVec hComplete, spreadTilde]; ring

/-- **(2a)** `Ω_OD ≥ 0` for non-negative weights. -/
theorem spreadOD_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : 0 ≤ spreadOD w M := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw b) (by positivity))

/-- **(2b)** `Ω_D ≥ 0` for non-negative weights. -/
theorem spreadD_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : 0 ≤ spreadD w bVec M := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw b) (by positivity))

/-- **(2c)** `Ω̃ ≥ 0` for non-negative weights. -/
theorem spreadTilde_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : 0 ≤ spreadTilde w bVec M := by
  exact add_nonneg (spreadOD_nonneg hw M) (spreadD_nonneg hw bVec M)

end Spread

section Lattice

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m]
variable {B : Type*} [Fintype B] {J : ℕ}

omit [Fintype m] in
/-- The periodic part of a Bloch state is cell-periodic: `u_k(R + a, i) = u_k(R, i)`. -/
theorem periodicPart_translate {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hB : IsBlochFamily ψ) (k : AddChar G ℂ) (a R : G) (i : m) :
    periodicPart ψ k (R + a, i) = periodicPart ψ k (R, i) := by
  show star (k (R + a)) * ψ k (R + a, i) = star (k R) * ψ k (R, i)
  rw [hB, AddChar.map_add_eq_mul, star_mul']
  calc star (k R) * star (k a) * (k a * ψ k (R, i))
      = star (k R) * (star (k a) * k a) * ψ k (R, i) := by ring
    _ = star (k R) * ψ k (R, i) := by rw [star_addChar_mul_self, mul_one]

/-- The periodic parts of orthonormal Bloch states at one `k` are orthonormal. -/
theorem orthonormal_periodicPart {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    {k : AddChar G ℂ} (hψ : Orthonormal ℂ fun n => ψ n k) :
    Orthonormal ℂ fun n => periodicPart (ψ n) k := by
  rw [orthonormal_iff_ite] at hψ ⊢
  intro i j
  rw [inner_periodicPart, hψ]

omit [Fintype B] in
/-- **(2d) Bessel bound** `Σ_{mn} |M^{(k,b)}_{mn}|² ≤ J` for bands orthonormal at each `k`. -/
theorem sum_normSq_overlapMatrix_le {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : ∀ k, Orthonormal ℂ fun n => ψ n k) (bChar : B → AddChar G ℂ)
    (k : AddChar G ℂ) (b : B) :
    ∑ i, ∑ j, ‖overlapMatrix ψ bChar k b i j‖ ^ 2 ≤ J := by
  have hu := orthonormal_periodicPart (hψ k)
  calc ∑ i, ∑ j, ‖overlapMatrix ψ bChar k b i j‖ ^ 2
      = ∑ j, ∑ i, ‖⟪periodicPart (ψ i) k, periodicPart (ψ j) (k * bChar b)⟫_ℂ‖ ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ _j : Fin J, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := hu.sum_inner_products_le (s := Finset.univ)
          (x := periodicPart (ψ j) (k * bChar b))
        rwa [(orthonormal_periodicPart (hψ (k * bChar b))).1 j, one_pow] at h
    _ = J := by simp

/-- **(2e)** `Ω_I ≥ 0` for bands orthonormal at each `k` and non-negative weights. -/
theorem spreadI_nonneg {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : ∀ k, Orthonormal ℂ fun n => ψ n k) (bChar : B → AddChar G ℂ)
    {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) :
    0 ≤ spreadI w (overlapMatrix ψ bChar) := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw b) (sub_nonneg.2 (sum_normSq_overlapMatrix_le hψ bChar k b)))

omit [Fintype B] in
/-- **(3a)** Under a gauge transformation the overlaps become `U(k)ᴴ M^{(k,b)} U(k+b)`. -/
theorem overlapMatrix_bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (bChar : B → AddChar G ℂ)
    (k : AddChar G ℂ) (b : B) :
    overlapMatrix (bandGauge U ψ) bChar k b =
      (U k)ᴴ * overlapMatrix ψ bChar k b * U (k * bChar b) := by
  ext i j
  simp only [overlapMatrix, periodicPart_bandGauge, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.star_def]; ring

/-- **(3b) Gauge invariance of `Ω_I`.** For every k-dependent unitary `U(k) ∈ U(J)`,
`Ω_I` computed from the transformed bands equals `Ω_I` of the original bands. -/
theorem spreadI_bandGauge {U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (bChar : B → AddChar G ℂ)
    (w : B → ℝ) :
    spreadI w (overlapMatrix (bandGauge U ψ) bChar) = spreadI w (overlapMatrix ψ bChar) := by
  unfold spreadI
  refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_)
  rw [overlapMatrix_bandGauge, sum_normSq_unitary_conj (hU k) (hU (k * bChar b))]

omit [Fintype G] [Fintype m] in
/-- **(3c)** A gauge transformation keeps the Bloch translation property of every band. -/
theorem isBlochFamily_bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)} (hB : ∀ n, IsBlochFamily (ψ n))
    (n : Fin J) : IsBlochFamily (bandGauge U ψ n) := by
  intro k a R i
  simp only [bandGauge, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [hB c k a R i]; ring

/-- **(3d)** A unitary gauge transformation keeps the bands orthonormal at each `k`. -/
theorem orthonormal_bandGauge {U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin J) ℂ)
    {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)} {k : AddChar G ℂ}
    (hψ : Orthonormal ℂ fun n => ψ n k) :
    Orthonormal ℂ fun n => bandGauge U ψ n k := by
  rw [orthonormal_iff_ite] at hψ ⊢
  intro i j
  have hUk := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 (hU k)) i) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hUk
  simp only [bandGauge, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hψ,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [← hUk]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.star_def]; ring

end Lattice

section PlaneBand

open QM.Finite

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- One band of plane waves on one orbital per cell, `ψ_k(R) = N^{-1/2} e^{ik·R}`. -/
noncomputable def planeBand : Fin 1 → AddChar G ℂ → EuclideanSpace ℂ (G × Unit) :=
  fun _ => planeWave

private lemma star_mul_self' (k : AddChar G ℂ) (R : G) : star (k R) * k R = 1 := by
  rw [show star (k R) = k (-R) by rw [AddChar.map_neg_eq_conj]; rfl,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

lemma periodicPart_planeBand (n : Fin 1) (k : AddChar G ℂ) :
    periodicPart (planeBand (G := G) n) k = WithLp.toLp 2 fun _ => blochNorm G := by
  ext p
  show star (k p.1) * (blochNorm G * k p.1) = blochNorm G
  linear_combination blochNorm G * star_mul_self' k p.1

private lemma inner_const :
    ⟪(WithLp.toLp 2 fun _ => blochNorm G : EuclideanSpace ℂ (G × Unit)),
      WithLp.toLp 2 fun _ => blochNorm G⟫_ℂ = 1 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_unit, mul_one, nsmul_eq_mul]
  rw [mul_comm (blochNorm G), ← Complex.star_def, blochNorm_sq]
  have : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

lemma planeBand_orthonormal (k : AddChar G ℂ) :
    Orthonormal ℂ fun n => planeBand (G := G) n k := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [if_pos (Subsingleton.elim i j)]
  simpa [planeBand] using (orthonormal_iff_ite.mp (planeWave_orthonormal (G := G))) k k

/-- Known answer: every overlap of the empty-lattice band is `1`. -/
theorem overlapMatrix_planeBand {B : Type*} (bChar : B → AddChar G ℂ) (k : AddChar G ℂ)
    (b : B) : overlapMatrix (planeBand (G := G)) bChar k b = 1 := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  simp only [overlapMatrix, periodicPart_planeBand, inner_const]

/-- Known answer: the empty-lattice band has `Ω_I = 0`. -/
theorem spreadI_planeBand {B : Type*} [Fintype B] (bChar : B → AddChar G ℂ) (w : B → ℝ) :
    spreadI w (overlapMatrix (planeBand (G := G)) bChar) = 0 := by
  simp [spreadI, overlapMatrix_planeBand]

/-- Known answer: the empty-lattice band has total spread `Ω = 0`. -/
theorem spread_planeBand {B : Type*} [Fintype B] {d : ℕ} (bChar : B → AddChar G ℂ)
    (w : B → ℝ) (bVec : B → Fin d → ℝ) :
    spread w bVec (overlapMatrix (planeBand (G := G)) bChar) = 0 := by
  simp [spread, secondMoment, wannierCentre, overlapMatrix_planeBand]

end PlaneBand

end Coelestis.SolidElectronic
