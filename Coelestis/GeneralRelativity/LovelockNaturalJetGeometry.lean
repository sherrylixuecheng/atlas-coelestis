import Coelestis.GeneralRelativity.LovelockNaturalJetPairSymmetry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# GR-15 · Geometric meaning of the naturality and divergence hypotheses; smooth cutoff

**Theory.** Navarro–Navarro, *Lovelock's theorem revisited* (arXiv:1005.2386),
work with a natural tensor `A_ij(g, ∂g, ∂²g)` at a normal jet. Round 4
(`LovelockNaturalJetPairSymmetry`) derived all pair symmetries of its derivative
arrays from three properties of `A`: `hSym`, `hNat` (invariance of `A` when the
second jet is shifted by `c_{abef} + c_{baef}`) and `hDiv` (vanishing of the
coordinate divergence `∑_j ∂_j (A_ij ∘ j²g)(0)` along cubic metrics). It stated
two jet computations only in prose and assumed analyticity for the cutoff at
order ≥ 2. This module formalizes both computations and removes analyticity.

**Setting.** Coordinates `y ∈ ι → ℝ`; a metric field is `G : (ι → ℝ) → ι → ι → ℝ`.
* `lovelockCubicChange c` is the coordinate change `x^a = y^a + ⅙ c_{abef} y^b y^e y^f`.
* `lovelockPullback G φ` is `(φ^*G)_ab(y) = ∑_{cd} ∂_aφ^c(y) ∂_bφ^d(y) G_cd(φ(y))`, with
  the Jacobian taken as the Fréchet derivative.
* `lovelockMetricJet G` is the second-order jet at the origin: `G_ab(0)`,
  `∂_e G_ab(0)` and `∂_f ∂_e G_ab(0)` as iterated Fréchet derivatives.
* `lovelockPartial`, `lovelockChristoffel` and `lovelockCovDiv` give the
  coordinate partial derivative (along coordinate lines), the Christoffel symbols
  `Γ^l_{ki} = ½ g^{lm}(∂_k g_{mi} + ∂_i g_{mk} − ∂_m g_{ki})` with `g^{lm}` the matrix
  inverse, and the covariant divergence `g^{jk}(∂_k T_ij − Γ^l_{ki} T_lj − Γ^l_{kj} T_il)`.

**Results.**
* `lovelock_iteratedFDeriv_comp_perm` (helper; Schwarz's theorem at every order):
  the `k`-th iterated Fréchet derivative of a `C^∞` map is invariant under every
  permutation of its arguments. Mathlib states this for analytic maps only;
  the proof is an induction on `k` from `ContDiffAt.isSymmSndFDerivAt`, using
  `Equiv.Perm.decomposeFin` to generate permutations.
* GR-15.14 `lovelockJetDerivPair_dimension_cutoff_smooth`: `lovelockJetDerivPair_dimension_cutoff` under
  `ContDiff ℝ ∞` instead of `ContDiff ℝ ω`.
* `lovelockMetricJet_polyMetric`: the Fréchet jet of round 3's cubic
  metric is round 3's `lovelockPolyJet q t 0` (the jets used so far are the
  genuine jets).
* `lovelockMetricJet_cubicPullback`: for `c` symmetric in its last three
  indices, the jet of the pull-back of `δ + ½ q x x` by the cubic change is
  `lovelockPolyJet q 0 0 + lovelockCoordChangeJet c`; this is round 4's documented
  computation (i).
* `lovelock_coordChange_invariant_of_natural`: naturality under the cubic
  changes, stated as the `(0,2)` transformation law
  `A_ij(j²(φ^*G)(0)) = ∂_iφ^k(0) ∂_jφ^l(0) A_kl(j²G(0))`, implies round 4's `hNat`
  (the Jacobian at the origin is `1`).
* `lovelockCovDiv_eq_of_flat`: where `g = δ` and `∂g = 0`, the covariant
  divergence equals the coordinate divergence (Christoffel symbols vanish).
* `lovelockPolyDivergence_eq_covDiv`: round 3's divergence along a cubic
  metric is the covariant divergence of `y ↦ A(j²g(y))` at the origin; this is
  round 4's documented computation (ii).
* GR-15.15 `lovelockJetDerivPair_dimension_cutoff_geometric`: the every-order
  cutoff with the geometric hypotheses (smoothness, symmetry, naturality under
  cubic changes, vanishing covariant divergence along cubic metrics).

**Assumptions and what is not covered.** As in rounds 3–4 the arrays `q`, `t`, `c`
range over all real arrays, including arrays that are not symmetric in the
metric indices, and naturality is assumed only for the cubic changes and the
quadratic metrics `δ + ½ q x x`; a natural tensor defined only on symmetric
nondegenerate metrics must be extended to these arrays. The covariant divergence
is taken at the origin only, where it is used. Not covered: the polynomial form
of `A` from the vanishing derivative arrays, the reconstruction of `A` from
normal jets, the invariant theory of N–N Lemma 2.2 and the identification with
the Einstein tensor and `Λ g` in four dimensions. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cubic coordinate change `x^a = y^a + ⅙ c_{abef} y^b y^e y^f`. -/
noncomputable def lovelockCubicChange (c : ι → ι → ι → ι → ℝ) (y : ι → ℝ) (a : ι) : ℝ :=
  y a + 1 / 6 * ∑ b, ∑ e, ∑ f, c a b e f * y b * y e * y f

/-- Pull-back of a metric field `G` by a coordinate change `φ`:
`(φ^*G)_ab(y) = ∑_{cd} ∂_a φ^c(y) ∂_b φ^d(y) G_cd(φ(y))`. -/
noncomputable def lovelockPullback (G : (ι → ℝ) → ι → ι → ℝ) (φ : (ι → ℝ) → ι → ℝ) (y : ι → ℝ)
    (a b : ι) : ℝ :=
  ∑ c, ∑ d, fderiv ℝ (fun z => φ z c) y (Pi.single a 1) *
    fderiv ℝ (fun z => φ z d) y (Pi.single b 1) * G (φ y) c d

/-- The second-order jet at the origin of a metric field: values `G_ab(0)`, first
derivatives `∂_e G_ab(0)` and second derivatives `∂_f ∂_e G_ab(0)` (Fréchet
derivatives in the coordinate directions). -/
noncomputable def lovelockMetricJet (G : (ι → ℝ) → ι → ι → ℝ) : LovelockJet ι :=
  (fun a b => G 0 a b, fun a b e => fderiv ℝ (fun y => G y a b) 0 (Pi.single e 1),
    fun a b e f => fderiv ℝ (fun y => fderiv ℝ (fun z => G z a b) y (Pi.single e 1)) 0
      (Pi.single f 1))

/-- Coordinate partial derivative `∂_k F(x)`: the derivative along the `k`-th
coordinate line. -/
noncomputable def lovelockPartial (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  deriv (fun s : ℝ => F (x + s • Pi.single k 1)) 0

/-- Christoffel symbols `Γ^l_{ki} = ½ g^{lm}(∂_k g_{mi} + ∂_i g_{mk} − ∂_m g_{ki})` of a
metric field at `x` (`g^{lm}` the matrix inverse of `g_{ab}(x)`). -/
noncomputable def lovelockChristoffel (g : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ) (l k i : ι) : ℝ :=
  1 / 2 * ∑ m, (Matrix.of fun a b => g x a b)⁻¹ l m *
    (lovelockPartial (fun y => g y m i) x k + lovelockPartial (fun y => g y m k) x i -
      lovelockPartial (fun y => g y k i) x m)

/-- Covariant divergence `g^{jk} ∇_k T_{ij}` at `x` of a `(0,2)`-tensor field `T`, with
`∇_k T_{ij} = ∂_k T_{ij} − Γ^l_{ki} T_{lj} − Γ^l_{kj} T_{il}`. -/
noncomputable def lovelockCovDiv (g T : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ∑ k, (Matrix.of fun a b => g x a b)⁻¹ j k *
    (lovelockPartial (fun y => T y i j) x k - ∑ l, lovelockChristoffel g x l k i * T x l j -
      ∑ l, lovelockChristoffel g x l k j * T x i l)

/-! ### Symmetry of iterated derivatives of smooth maps -/

theorem lovelock_perm_eq_decompose {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    σ = Equiv.swap 0 (σ 0) * Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) := by
  have h0 : (Equiv.Perm.decomposeFin σ).1 = σ 0 := by
    conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
    rw [show Equiv.Perm.decomposeFin σ = ((Equiv.Perm.decomposeFin σ).1,
      (Equiv.Perm.decomposeFin σ).2) from rfl, Equiv.Perm.decomposeFin_symm_apply_zero]
  conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
  rw [show Equiv.Perm.decomposeFin σ = ((Equiv.Perm.decomposeFin σ).1,
      (Equiv.Perm.decomposeFin σ).2) from rfl, h0]
  ext i : 1
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

section Schwarz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Symmetry of the iterated Fréchet derivative of a smooth map under every
permutation of its arguments (Schwarz's theorem at every order). -/
theorem lovelock_iteratedFDeriv_comp_perm {f : E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E)
    (v : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v := by
  have hdiff : ∀ k : ℕ, Differentiable ℝ (iteratedFDeriv ℝ k f) := fun k =>
    (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by simp)
  have hsucc : ∀ (k : ℕ) (y : E) (w : Fin (k + 1) → E), iteratedFDeriv ℝ (k + 1) f y w =
      fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail w)) y (w 0) := fun k y w =>
    (hdiff k y).iteratedFDeriv_succ_apply_left'
  induction k generalizing x with
  | zero =>
    congr 1
    funext i
    exact i.elim0
  | succ k ih =>
    -- the property `Q τ` is closed under products
    let Q : Equiv.Perm (Fin (k + 1)) → Prop := fun τ =>
      ∀ (y : E) (w : Fin (k + 1) → E), iteratedFDeriv ℝ (k + 1) f y (w ∘ τ) =
        iteratedFDeriv ℝ (k + 1) f y w
    have hmul : ∀ τ τ', Q τ → Q τ' → Q (τ * τ') := by
      intro τ τ' hτ hτ' y w
      have : w ∘ ⇑(τ * τ') = (w ∘ τ) ∘ τ' := rfl
      rw [this, hτ', hτ]
    -- permutations fixing `0`
    have hfix : ∀ e : Equiv.Perm (Fin k), Q (Equiv.Perm.decomposeFin.symm (0, e)) := by
      intro e y w
      rw [hsucc, hsucc]
      have htail : Fin.tail (w ∘ Equiv.Perm.decomposeFin.symm (0, e)) = Fin.tail w ∘ e := by
        funext i
        simp [Fin.tail]
      have h0 : (w ∘ Equiv.Perm.decomposeFin.symm (0, e)) 0 = w 0 := by simp
      rw [htail, h0]
      have hfun : (fun z => iteratedFDeriv ℝ k f z (Fin.tail w ∘ e)) =
          fun z => iteratedFDeriv ℝ k f z (Fin.tail w) := funext fun z => ih z (Fin.tail w) e
      rw [hfun]
    have hfix' : ∀ τ : Equiv.Perm (Fin (k + 1)), τ 0 = 0 → Q τ := by
      intro τ hτ
      rw [lovelock_perm_eq_decompose τ, hτ, Equiv.swap_self]
      intro y w
      exact hfix _ y w
    -- interchange of the first two arguments
    have hswap01 : ∀ (j : ℕ) (hj : k = j + 1), Q (Equiv.swap 0 1) := by
      intro j hj
      subst hj
      intro y w
      have hgd : ∀ u : Fin j → E, ContDiff ℝ 2 (fun z => iteratedFDeriv ℝ j f z u) := fun u =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F u).contDiff.comp
          (hf.iteratedFDeriv_right (m := 2) (by simp))
      have key : ∀ w' : Fin (j + 1 + 1) → E, iteratedFDeriv ℝ (j + 1 + 1) f y w' =
          fderiv ℝ (fderiv ℝ (fun z => iteratedFDeriv ℝ j f z (Fin.tail (Fin.tail w')))) y
            (w' 0) (w' 1) := by
        intro w'
        rw [hsucc]
        have hfun : (fun z => iteratedFDeriv ℝ (j + 1) f z (Fin.tail w')) = fun z =>
            fderiv ℝ (fun z' => iteratedFDeriv ℝ j f z' (Fin.tail (Fin.tail w'))) z (w' 1) := by
          funext z
          rw [hsucc]
          rfl
        have hd : DifferentiableAt ℝ
            (fderiv ℝ (fun z' => iteratedFDeriv ℝ j f z' (Fin.tail (Fin.tail w')))) y :=
          ((hgd _).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) y
        rw [hfun, fderiv_clm_apply hd (differentiableAt_const _)]
        simp
      have htt : Fin.tail (Fin.tail (w ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail w) := by
        funext i
        simp only [Fin.tail, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
        exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
      rw [key, key, htt]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (((hgd _).contDiffAt).isSymmSndFDerivAt (by simp)) (w 1) (w 0)
    -- transpositions with `0`
    have hswap0 : ∀ p : Fin (k + 1), Q (Equiv.swap 0 p) := by
      intro p
      refine Fin.cases ?_ (fun i => ?_) p
      · rw [Equiv.swap_self]
        intro y w
        rfl
      · cases k with
        | zero => exact i.elim0
        | succ j =>
          by_cases hi : i = 0
          · subst hi
            exact hswap01 j rfl
          · have hconj : Equiv.swap (0 : Fin (j + 2)) i.succ =
                Equiv.swap 1 i.succ * Equiv.swap 0 1 * Equiv.swap 1 i.succ := by
              have h := Equiv.swap_apply_apply (Equiv.swap (1 : Fin (j + 2)) i.succ) 0 1
              rw [Equiv.swap_inv] at h
              rw [← h, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp)]
              exact (Fin.succ_ne_zero i).symm
            have hπ : Q (Equiv.swap 1 i.succ) := hfix' _ (Equiv.swap_apply_of_ne_of_ne
              (by simp) (Fin.succ_ne_zero i).symm)
            rw [hconj]
            exact hmul _ _ (hmul _ _ hπ (hswap01 j rfl)) hπ
    rw [lovelock_perm_eq_decompose σ]
    exact hmul _ _ (hswap0 _) (hfix _) x v

end Schwarz

/-! ### GR-15.14: the every-order cutoff for smooth tensors -/

/-- Dimension cutoff at every order for smooth tensors (`lovelockJetDerivPair_dimension_cutoff` without
analyticity): for a `C^∞` symmetric tensor `A` that is natural and
divergence-free along cubic metrics through every normal jet, in `n` coordinates
the `(m+1)`-th derivative array at a normal jet vanishes when `n < 2(m+1)+1`. The
interchange of two derivative variables uses `lovelock_iteratedFDeriv_comp_perm`. -/
theorem lovelockJetDerivPair_dimension_cutoff_smooth {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNat : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (hDiv : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ) (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A q t i = 0)
    (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n) :
    lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0) x = 0 := by
  refine lovelockBlock_dimension_cutoff hDim _ ?_ ?_ (Fin.last m)
    (lovelockJetDerivPair_normal A hA hNat m q) (lovelockJetDerivPair_div A hA hDiv m q) x
  · -- symmetry inside each pair
    intro y r
    by_cases hr : r = 0
    · subst hr
      have hdir : lovelockJetBlockDir (Function.update y 0 (y 0).swap) = lovelockJetBlockDir y := by
        funext h
        simp only [lovelockJetBlockDir, Function.update_of_ne (lovelockBlockSlot_ne_zero _ _)]
      simp only [lovelockJetDerivPair, hdir, Function.update_self, Prod.fst_swap, Prod.snd_swap]
      rw [hSym]
    · obtain ⟨h, e, rfl⟩ := lovelockBlockSlot_surj r hr
      have hdir : lovelockJetBlockDir (Function.update y (lovelockBlockSlot h e)
          (y (lovelockBlockSlot h e)).swap) = lovelockJetBlockDir y := by
        funext h'
        simp only [lovelockJetBlockDir, Function.update_apply]
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) (lovelockBlockSlot_ne _ _ 0 1 (by decide))
        · rw [← h1]
          exact lovelockJetSymBasis_swap01 _ _ _ _
        · rw [← h2]
          exact lovelockJetSymBasis_swap23 _ _ _ _
        · rfl
      simp only [lovelockJetDerivPair, hdir,
        Function.update_of_ne (lovelockBlockSlot_ne_zero h e).symm]
  · -- interchange of two derivative variables
    intro h l y
    have hdir : lovelockJetBlockDir (y ∘ lovelockBlockSwap h l) =
        lovelockJetBlockDir y ∘ Equiv.swap h l := by
      funext h'
      simp only [lovelockJetBlockDir, Function.comp_apply, lovelockBlockSwap_slot']
    simp only [lovelockJetDerivPair, hdir, Function.comp_apply, lovelockBlockSwap_zero]
    exact lovelock_iteratedFDeriv_comp_perm (hA _ _) _ _ _ _

/-! ### Second-order jet calculus at a point -/


/-- Second-order data of a smooth function at a point. -/
def LovelockJet2 (h : (ι → ℝ) → ℝ) (x : ι → ℝ) (v0 : ℝ) (v1 : ι → ℝ) (v2 : ι → ι → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ h x = v0 ∧ (∀ e, fderiv ℝ h x (Pi.single e 1) = v1 e) ∧
    ∀ e f, fderiv ℝ (fun y => fderiv ℝ h y (Pi.single e 1)) x (Pi.single f 1) = v2 e f

omit [DecidableEq ι] in
theorem lovelock_contDiff_fderiv_apply {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (v : ι → ℝ) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) :=
  (contDiff_infty_iff_fderiv.1 hh).2.clm_apply contDiff_const

theorem LovelockJet2.congr {h : (ι → ℝ) → ℝ} {x : ι → ℝ} {v0 w0 : ℝ} {v1 w1 : ι → ℝ}
    {v2 w2 : ι → ι → ℝ} (H : LovelockJet2 h x v0 v1 v2) (h0 : v0 = w0) (h1 : ∀ e, v1 e = w1 e)
    (h2 : ∀ e f, v2 e f = w2 e f) : LovelockJet2 h x w0 w1 w2 :=
  ⟨H.1, H.2.1.trans h0, fun e => (H.2.2.1 e).trans (h1 e), fun e f => (H.2.2.2 e f).trans (h2 e f)⟩

theorem lovelockJet2_const (k : ℝ) (x : ι → ℝ) :
    LovelockJet2 (fun _ => k) x k (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨contDiff_const, rfl, fun e => by simp, fun e f => by simp⟩

theorem lovelockJet2_coord (i : ι) (x : ι → ℝ) :
    LovelockJet2 (fun y => y i) x (x i) (fun e => if i = e then 1 else 0) (fun _ _ => 0) := by
  have hd : ∀ y : ι → ℝ, fderiv ℝ (fun y : ι → ℝ => y i) y = ContinuousLinearMap.proj i :=
    fun y => (hasFDerivAt_apply i y).fderiv
  refine ⟨by fun_prop, rfl, fun e => ?_, fun e f => ?_⟩
  · simp [hd, Pi.single_apply]
  · simp [hd]

theorem lovelockJet2_add {h₁ h₂ : (ι → ℝ) → ℝ} {x : ι → ℝ} {v0 w0 : ℝ} {v1 w1 : ι → ℝ}
    {v2 w2 : ι → ι → ℝ} (H₁ : LovelockJet2 h₁ x v0 v1 v2) (H₂ : LovelockJet2 h₂ x w0 w1 w2) :
    LovelockJet2 (fun y => h₁ y + h₂ y) x (v0 + w0) (fun e => v1 e + w1 e)
      (fun e f => v2 e f + w2 e f) := by
  have d₁ := H₁.1.differentiable (by simp)
  have d₂ := H₂.1.differentiable (by simp)
  have hfun : ∀ e : ι, (fun y => fderiv ℝ (fun y => h₁ y + h₂ y) y (Pi.single e 1)) =
      fun y => fderiv ℝ h₁ y (Pi.single e 1) + fderiv ℝ h₂ y (Pi.single e 1) := by
    intro e
    funext y
    rw [fderiv_fun_add (d₁ y) (d₂ y)]
    rfl
  refine ⟨H₁.1.add H₂.1, by show h₁ x + h₂ x = _; rw [H₁.2.1, H₂.2.1], fun e => ?_, fun e f => ?_⟩
  · rw [fderiv_fun_add (d₁ x) (d₂ x)]
    simp [H₁.2.2.1, H₂.2.2.1]
  · rw [hfun, fderiv_fun_add ((lovelock_contDiff_fderiv_apply H₁.1 _).differentiable (by simp) x)
      ((lovelock_contDiff_fderiv_apply H₂.1 _).differentiable (by simp) x)]
    simp [H₁.2.2.2, H₂.2.2.2]

theorem lovelockJet2_mul {h₁ h₂ : (ι → ℝ) → ℝ} {x : ι → ℝ} {v0 w0 : ℝ} {v1 w1 : ι → ℝ}
    {v2 w2 : ι → ι → ℝ} (H₁ : LovelockJet2 h₁ x v0 v1 v2) (H₂ : LovelockJet2 h₂ x w0 w1 w2) :
    LovelockJet2 (fun y => h₁ y * h₂ y) x (v0 * w0) (fun e => v0 * w1 e + w0 * v1 e)
      (fun e f => v1 f * w1 e + v0 * w2 e f + (w1 f * v1 e + w0 * v2 e f)) := by
  have d₁ := H₁.1.differentiable (by simp)
  have d₂ := H₂.1.differentiable (by simp)
  have dd₁ := fun e : ι => (lovelock_contDiff_fderiv_apply H₁.1 (Pi.single e 1)).differentiable
    (by simp)
  have dd₂ := fun e : ι => (lovelock_contDiff_fderiv_apply H₂.1 (Pi.single e 1)).differentiable
    (by simp)
  have hfun : ∀ e : ι, (fun y => fderiv ℝ (fun y => h₁ y * h₂ y) y (Pi.single e 1)) =
      fun y => h₁ y * fderiv ℝ h₂ y (Pi.single e 1) + h₂ y * fderiv ℝ h₁ y (Pi.single e 1) := by
    intro e
    funext y
    rw [fderiv_fun_mul (d₁ y) (d₂ y)]
    rfl
  refine ⟨H₁.1.mul H₂.1, by show h₁ x * h₂ x = _; rw [H₁.2.1, H₂.2.1], fun e => ?_, fun e f => ?_⟩
  · rw [fderiv_fun_mul (d₁ x) (d₂ x)]
    simp [H₁.2.1, H₂.2.1, H₁.2.2.1, H₂.2.2.1]
  · rw [hfun, fderiv_fun_add
      (show DifferentiableAt ℝ (fun y => h₁ y * fderiv ℝ h₂ y (Pi.single e 1)) x from
        (d₁ x).mul (dd₂ e x))
      (show DifferentiableAt ℝ (fun y => h₂ y * fderiv ℝ h₁ y (Pi.single e 1)) x from
        (d₂ x).mul (dd₁ e x)),
      fderiv_fun_mul (d₁ x) (dd₂ e x), fderiv_fun_mul (d₂ x) (dd₁ e x)]
    simp [H₁.2.1, H₂.2.1, H₁.2.2.1, H₂.2.2.1, H₁.2.2.2, H₂.2.2.2]
    ring

theorem lovelockJet2_const_mul (k : ℝ) {h : (ι → ℝ) → ℝ} {x : ι → ℝ} {v0 : ℝ} {v1 : ι → ℝ}
    {v2 : ι → ι → ℝ} (H : LovelockJet2 h x v0 v1 v2) :
    LovelockJet2 (fun y => k * h y) x (k * v0) (fun e => k * v1 e) (fun e f => k * v2 e f) :=
  (lovelockJet2_mul (lovelockJet2_const k x) H).congr rfl (fun e => by ring) (fun e f => by ring)

theorem lovelockJet2_sum {κ : Type*} (s : Finset κ) {h : κ → (ι → ℝ) → ℝ} {x : ι → ℝ}
    {v0 : κ → ℝ} {v1 : κ → ι → ℝ} {v2 : κ → ι → ι → ℝ}
    (H : ∀ i, LovelockJet2 (h i) x (v0 i) (v1 i) (v2 i)) :
    LovelockJet2 (fun y => ∑ i ∈ s, h i y) x (∑ i ∈ s, v0 i) (fun e => ∑ i ∈ s, v1 i e)
      (fun e f => ∑ i ∈ s, v2 i e f) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using lovelockJet2_const (0 : ℝ) x
  · intro a s ha ih
    have e1 : (fun y => ∑ i ∈ insert a s, h i y) = fun y => h a y + ∑ i ∈ s, h i y :=
      funext fun y => Finset.sum_insert ha
    rw [e1]
    exact (lovelockJet2_add (H a) ih).congr (Finset.sum_insert ha).symm
      (fun e => (Finset.sum_insert ha).symm) (fun e f => (Finset.sum_insert ha).symm)

/-- The Jacobian of a cubic coordinate change. -/
theorem lovelock_cubicChange_fderiv (c : ι → ι → ι → ι → ℝ) (a e : ι) (x : ι → ℝ) :
    fderiv ℝ (fun y => lovelockCubicChange c y a) x (Pi.single e 1) =
      (if a = e then 1 else 0) +
        1 / 6 * ∑ e', ∑ f', (c a e e' f' + c a e' e f' + c a e' f' e) * x e' * x f' := by
  have H : LovelockJet2 (fun y => lovelockCubicChange c y a) x _ _ _ := lovelockJet2_add (lovelockJet2_coord a x) (lovelockJet2_const_mul (1 / 6)
    (lovelockJet2_sum Finset.univ fun b => lovelockJet2_sum Finset.univ fun e =>
      lovelockJet2_sum Finset.univ fun f => lovelockJet2_mul (lovelockJet2_mul
        (lovelockJet2_const_mul (c a b e f) (lovelockJet2_coord b x)) (lovelockJet2_coord e x))
        (lovelockJet2_coord f x)))
  rw [H.2.2.1 e]
  simp only [mul_add, add_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_comm, mul_left_comm]
  ring

theorem lovelockJet2_cubicChange_zero (c : ι → ι → ι → ι → ℝ) (a : ι) :
    LovelockJet2 (fun y => lovelockCubicChange c y a) 0 0 (fun e => if a = e then 1 else 0)
      (fun _ _ => 0) := by
  have H : LovelockJet2 (fun y => lovelockCubicChange c y a) 0 _ _ _ := lovelockJet2_add (lovelockJet2_coord a 0) (lovelockJet2_const_mul (1 / 6)
    (lovelockJet2_sum Finset.univ fun b => lovelockJet2_sum Finset.univ fun e =>
      lovelockJet2_sum Finset.univ fun f => lovelockJet2_mul (lovelockJet2_mul
        (lovelockJet2_const_mul (c a b e f) (lovelockJet2_coord b 0)) (lovelockJet2_coord e 0))
        (lovelockJet2_coord f 0)))
  exact H.congr (by simp) (fun e => by simp) (fun e f => by simp)

/-- The Jacobian `∂_a φ^{c'}` of a cubic coordinate change, as a polynomial, has
value `δ` and vanishing first derivatives at the origin. -/
theorem lovelockJet2_cubicJac (c : ι → ι → ι → ι → ℝ) (c' a : ι) :
    LovelockJet2 (fun y => (if c' = a then 1 else 0) +
        1 / 6 * ∑ e', ∑ f', (c c' a e' f' + c c' e' a f' + c c' e' f' a) * y e' * y f') 0
      (if c' = a then 1 else 0) (fun _ => 0)
      (fun e f => 1 / 6 * (c c' a f e + c c' f a e + c c' f e a +
        (c c' a e f + c c' e a f + c c' e f a))) := by
  have H := lovelockJet2_add (lovelockJet2_const (if c' = a then (1 : ℝ) else 0) (0 : ι → ℝ))
    (lovelockJet2_const_mul (1 / 6) (lovelockJet2_sum Finset.univ fun e' =>
      lovelockJet2_sum Finset.univ fun f' => lovelockJet2_mul
        (lovelockJet2_const_mul (c c' a e' f' + c c' e' a f' + c c' e' f' a)
          (lovelockJet2_coord e' (0 : ι → ℝ))) (lovelockJet2_coord f' (0 : ι → ℝ))))
  refine H.congr (by simp) (fun e => by simp) (fun e f => ?_)
  simp only [mul_add, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, zero_add,
    add_zero, Pi.zero_apply, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A polynomial metric composed with functions `u_e` that agree to second order
with the coordinates at the origin has the jet `(δ, 0, ½(q + qᵀ))` there. -/
theorem lovelockJet2_polyMetric_comp (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ)
    (u : ι → (ι → ℝ) → ℝ)
    (hu : ∀ e, LovelockJet2 (u e) 0 0 (fun f => if e = f then 1 else 0) (fun _ _ => 0)) (a b : ι) :
    LovelockJet2 (fun y => lovelockPolyMetric q t (fun e => u e y) a b) 0 (if a = b then 1 else 0)
      (fun _ => 0) (fun e f => 1 / 2 * (q a b e f + q a b f e)) := by
  have H := lovelockJet2_add (lovelockJet2_add
    (lovelockJet2_const (if a = b then (1 : ℝ) else 0) (0 : ι → ℝ))
    (lovelockJet2_const_mul (1 / 2) (lovelockJet2_sum Finset.univ fun c =>
      lovelockJet2_sum Finset.univ fun d => lovelockJet2_mul
        (lovelockJet2_const_mul (q a b c d) (hu c)) (hu d))))
    (lovelockJet2_const_mul (1 / 6) (lovelockJet2_sum Finset.univ fun c =>
      lovelockJet2_sum Finset.univ fun d => lovelockJet2_sum Finset.univ fun j => lovelockJet2_mul
        (lovelockJet2_mul (lovelockJet2_const_mul (t a b c d j) (hu c)) (hu d)) (hu j)))
  refine H.congr (by simp) (fun e => by simp) (fun e f => ?_)
  simp only [mul_add, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, zero_add,
    add_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The Fréchet second-order jet of the polynomial metric at the origin is the
round-3 jet `lovelockPolyJet q t 0`. -/
theorem lovelockMetricJet_polyMetric (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) :
    lovelockMetricJet (lovelockPolyMetric q t) = lovelockPolyJet q t 0 := by
  have H : ∀ a b, LovelockJet2 (fun y => lovelockPolyMetric q t y a b) 0 (if a = b then 1 else 0)
      (fun _ => 0) (fun e f => 1 / 2 * (q a b e f + q a b f e)) := fun a b =>
    lovelockJet2_polyMetric_comp q t (fun e y => y e)
      (fun e => (lovelockJet2_coord e 0).congr rfl (fun _ => rfl) (fun _ _ => rfl)) a b
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    simp [lovelockMetricJet, lovelockPolyJet, lovelockPolyMetric]
  · funext a b e
    simp only [lovelockMetricJet, lovelockPolyJet]
    rw [(H a b).2.2.1 e]
    simp [lovelockPolyFirst]
  · funext a b e f
    simp only [lovelockMetricJet, lovelockPolyJet]
    rw [(H a b).2.2.2 e f]
    simp [lovelockPolySecond]

omit [Fintype ι] [DecidableEq ι] in
theorem lovelock_cubic_sym6 (c : ι → ι → ι → ι → ℝ) (h23 : ∀ a b e f, c a b e f = c a e b f)
    (h34 : ∀ a b e f, c a b e f = c a b f e) (a b e f : ι) :
    c a b f e + c a f b e + c a f e b + (c a b e f + c a e b f + c a e f b) = 6 * c a b e f := by
  linarith [h34 a b e f, h23 a b f e, h34 a f b e, h23 a b e f, h34 a e b f]

/-- The second-order jet at the origin of the pull-back of the quadratic metric
`δ + ½ q x x` by the cubic coordinate change `x = y + ⅙ c(y, y, y)` (`c`
symmetric in its last three indices) is the normal jet shifted by
`c_{abef} + c_{baef}` in the second derivatives. -/
theorem lovelockMetricJet_cubicPullback (q c : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) :
    lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c)) =
      lovelockPolyJet q 0 0 + lovelockCoordChangeJet c := by
  have hfun : ∀ a b, (fun y => lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c) y a b) =
      fun y => ∑ c', ∑ d', ((if c' = a then 1 else 0) +
          1 / 6 * ∑ e', ∑ f', (c c' a e' f' + c c' e' a f' + c c' e' f' a) * y e' * y f') *
        ((if d' = b then 1 else 0) +
          1 / 6 * ∑ e', ∑ f', (c d' b e' f' + c d' e' b f' + c d' e' f' b) * y e' * y f') *
        lovelockPolyMetric q 0 (fun e => lovelockCubicChange c y e) c' d' := by
    intro a b
    funext y
    simp only [lovelockPullback, lovelock_cubicChange_fderiv]
  have H : ∀ a b, LovelockJet2
      (fun y => lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c) y a b) 0
      (if a = b then 1 else 0) (fun _ => 0)
      (fun e f => 1 / 2 * (q a b e f + q a b f e) + (c a b e f + c b a e f)) := by
    intro a b
    rw [hfun a b]
    refine (lovelockJet2_sum Finset.univ fun c' => lovelockJet2_sum Finset.univ fun d' =>
      lovelockJet2_mul (lovelockJet2_mul (lovelockJet2_cubicJac c c' a)
        (lovelockJet2_cubicJac c d' b))
        (lovelockJet2_polyMetric_comp q 0 (fun e y => lovelockCubicChange c y e)
          (fun e => lovelockJet2_cubicChange_zero c e) c' d')).congr ?_ (fun e => by simp)
      (fun e f => ?_)
    · simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
      exact if_congr eq_comm rfl rfl
    · simp only [mul_add, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
        zero_add, add_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      linarith [lovelock_cubic_sym6 c h23 h34 a b e f, lovelock_cubic_sym6 c h23 h34 b a e f]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b
    rw [show (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0)
      (lovelockCubicChange c))).1 a b = _ from (H a b).2.1]
    simp [lovelockPolyJet, lovelockPolyMetric, lovelockCoordChangeJet]
  · funext a b e
    rw [show (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0)
      (lovelockCubicChange c))).2.1 a b e = _ from (H a b).2.2.1 e]
    simp [lovelockPolyJet, lovelockPolyFirst, lovelockCoordChangeJet]
  · funext a b e f
    rw [show (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0)
      (lovelockCubicChange c))).2.2 a b e f = _ from (H a b).2.2.2 e f]
    simp [lovelockPolyJet, lovelockPolySecond, lovelockCoordChangeJet]

/-- Where the metric equals `δ` and its first derivatives vanish, the covariant
divergence is the coordinate divergence. -/
theorem lovelockCovDiv_eq_of_flat (g T : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ)
    (hg : ∀ a b, g x a b = if a = b then 1 else 0)
    (hdg : ∀ a b k, lovelockPartial (fun y => g y a b) x k = 0) (i : ι) :
    lovelockCovDiv g T x i = ∑ j, lovelockPartial (fun y => T y i j) x j := by
  have hM : (Matrix.of fun a b => g x a b) = 1 := by
    ext a b
    simp [hg, Matrix.one_apply]
  have hΓ : ∀ l k i, lovelockChristoffel g x l k i = 0 := by
    intro l k i
    simp [lovelockChristoffel, hdg]
  simp [lovelockCovDiv, hM, hΓ, Matrix.one_apply]

/-- The coordinate divergence along a cubic metric at the origin (round 3's
`lovelockPolyDivergence`) is the covariant divergence of the tensor field
`y ↦ A(j²g(y))` there: at the origin the metric is `δ` and its first
derivatives vanish. -/
theorem lovelockPolyDivergence_eq_covDiv (A : ι → ι → LovelockJet ι → ℝ)
    (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ) (i : ι) :
    lovelockPolyDivergence A q t i =
      lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i := by
  rw [lovelockCovDiv_eq_of_flat]
  · simp [lovelockPolyDivergence, lovelockPartial]
  · intro a b
    simp [lovelockPolyMetric]
  · intro a b k
    rw [lovelockPartial, (lovelockPolyMetric_hasDerivAt q t 0 a b k).deriv]
    simp [lovelockPolyFirst]

/-- Naturality under the cubic coordinate changes, stated geometrically (the
components of `A` at the pulled-back jet are the pulled-back components), gives
round 4's `hNat`: the Jacobian is `1` at the origin and the pulled-back jet is the
shifted normal jet. -/
theorem lovelock_coordChange_invariant_of_natural (A : ι → ι → LovelockJet ι → ℝ)
    (hNatural : ∀ (q c : ι → ι → ι → ι → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (q c : ι → ι → ι → ι → ℝ) (h23 : ∀ a b e f, c a b e f = c a e b f)
    (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : ι) :
    A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0) := by
  rw [← lovelockMetricJet_cubicPullback q c h23 h34, hNatural q c h23 h34 i j,
    lovelockMetricJet_polyMetric]
  simp [(lovelockJet2_cubicChange_zero c _).2.2.1, Finset.sum_ite_eq']


/-- Dimension cutoff at every order with the geometric hypotheses: for a `C^∞`
symmetric tensor `A` that is natural under the cubic coordinate changes (its
components at the pulled-back jet are the pulled-back components) and whose
covariant divergence vanishes at the origin along every cubic metric with normal
second-order part, in `n` coordinates the `(m+1)`-th derivative array at every
normal jet vanishes when `n < 2(m+1)+1`. -/
theorem lovelockJetDerivPair_dimension_cutoff_geometric {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNatural : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → ∀ i j,
      A i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
        ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
          fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
          A k l (lovelockMetricJet (lovelockPolyMetric q 0)))
    (hDivCov : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ)
      (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => A a b (lovelockPolyJet q t y)) 0 i = 0)
    (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n) :
    lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0) x = 0 :=
  lovelockJetDerivPair_dimension_cutoff_smooth hDim A hA hSym
    (fun q c h23 h34 i j => lovelock_coordChange_invariant_of_natural A hNatural q c h23 h34 i j)
    (fun q t ht i => (lovelockPolyDivergence_eq_covDiv A q t i).trans (hDivCov q t ht i)) q x

end Coelestis.GeneralRelativity
