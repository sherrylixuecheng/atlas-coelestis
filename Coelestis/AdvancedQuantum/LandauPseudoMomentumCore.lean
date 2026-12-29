import Coelestis.AdvancedQuantum.LandauGaugeCoreStone
import Hilbert6.Spectral.Stone.Theorem

/-!
# QA-19 · Invariant cores of Stone generators; the magnetic momentum as generator of translations

Spinless particle of charge `e` in a uniform field `B` in the plane, vector potential
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions: `Πₓ = −iħ∂ₓ + αeBy`, `Π_y = −iħ∂_y − (1 − α)eBx`).
The magnetic (pseudo-)momentum along a direction `u` is
`K_u = u₁(−iħ∂ₓ − (1 − α)eBy) + u₂(−iħ∂_y + αeBx)` (`magneticMomentum`). Proved here:

1. `stone_invariant_core` (any complex Hilbert space): if `U` is a strongly continuous
   one-parameter unitary group with generator `A` (Hilbert6 convention `U t = e^{itA}`) and `D` is
   a dense subspace with `D ⊆ dom A` and `U t D ⊆ D` for all `t`, then `A` is self-adjoint, `D` is a
   core for `A` (`closure (A|_D) = A`) and `A|_D` is essentially self-adjoint;
2. `magneticMomentum_commute_kineticX`, `magneticMomentum_commute_kineticY` (every gauge, `C²`
   wave functions, pointwise): `K_u Πₓ ψ = Πₓ K_u ψ` and `K_u Π_y ψ = Π_y K_u ψ`;
3. `magneticMomentum_commute_hamiltonian` (every gauge, smooth wave functions, in particular
   Schwartz functions): `K_u H_α ψ = H_α K_u ψ` for `H_α = (Πₓ² + Π_y²)/(2m)`;
4. `magneticTranslation_L2_stoneCore` (every gauge, all `e, B`, every direction `u`, any family of
   unitaries `U_v` acting a.e. as the magnetic translations): the operator `K` on `L²(ℝ²)` with
   domain the Schwartz classes and action `K_u` is essentially self-adjoint, and the rephased
   magnetic translations of round 13 are `e^{iφ(s)} U_{su} = e^{−isK̄/ħ}` (written with Hilbert6's
   `expUnitary` at time `−s/ħ`); `K̄` is the only self-adjoint operator with this property.

**Proof sketch.** (1) `A|_D` is symmetric and densely defined. If `(A|_D)* ψ = ±iψ`, then for
`φ ∈ D` the function `y(t) = ⟪U_t φ, ψ⟫` satisfies `y' = ±y` because `U_t φ ∈ D`; it is bounded,
so `y ≡ 0` and `ψ ⊥ D`, hence `ψ = 0`. So `A|_D` is essentially self-adjoint (Hilbert6's
deficiency criterion); its closure is a self-adjoint restriction of the self-adjoint generator
(Stone), hence equal to it. (2) `K_u = u₁(Πₓ − eBy) + u₂(Π_y + eBx)`; `[y, Πₓ] = 0`,
`[y, Π_y] = iħ`, `[x, Πₓ] = iħ`, `[x, Π_y] = 0` and `[Πₓ, Π_y] = iħeB` cancel; checked by
differentiating pointwise (symmetry of second derivatives). (3) From (2) applied to `ψ`, `Πₓψ`,
`Π_yψ` (smooth) and linearity of `K_u`. (4) Reparametrise `W_t = V_{−ħt}`, `V_s = e^{iφ(s)}U_{su}`
(round 13: group, strongly continuous, derivative `−(i/ħ)K_u f` on Schwartz `f`), so `W` has
generator `K_u` on Schwartz classes; `V_s` maps Schwartz classes to Schwartz classes (round 10's
Schwartz magnetic translation, a.e. invariance of translates); apply (1).

**Assumptions.** All explicit: in (1) the group law, strong continuity, density, `D ⊆ dom A` and
invariance; `C²` (2) or smoothness (3) of the wave function; none on `α, e, B` in (2)–(4).

**Not covered.** Weak eigenfunctions; the spectral measure of the Landau Hamiltonian; joint
spectral resolution of `K̄_u` and the Hamiltonian (strong commutation is not stated here).

Catalogue: toward QA-19 (proposed numbering after QA-19.76 in the round-14 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants Filter Topology
open scoped InnerProductSpace ContDiff LinearPMap

namespace Coelestis.AdvancedQuantum

/-- Magnetic (pseudo-)momentum `K_u = u₁(−iħ∂ₓ − (1 − α)eBy) + u₂(−iħ∂_y + αeBx)` along the
direction `u`, in the gauge `A = (−α B y, (1 − α) B x)` of QA-37, acting pointwise. -/
noncomputable def magneticMomentum (α e B : ℝ) (u : ℝ × ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (u.1 : ℂ) * (-(I * (ℏ : ℝ)) * partialX ψ x y - (((1 - α) * e * B * y : ℝ) : ℂ) * ψ x y) +
    (u.2 : ℂ) * (-(I * (ℏ : ℝ)) * partialY ψ x y + ((α * e * B * x : ℝ) : ℂ) * ψ x y)

/-! ### Invariant cores of Stone generators -/

section Core

open Hilbert6.Spectral.Stone Hilbert6.Spectral.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Invariant-core theorem.** Let `U` be a strongly continuous one-parameter unitary group with
generator `A` (`U t = e^{itA}`), and `D` a dense subspace contained in `dom A` and invariant under
every `U t`. Then `A` is self-adjoint, `D` is a core for `A` (`closure (A|_D) = A`) and `A|_D` is
essentially self-adjoint. -/
theorem stone_invariant_core {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hc : IsStronglyContinuous U) (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (hDA : D ≤ (generator U).domain) (hInv : ∀ (t : ℝ), ∀ φ ∈ D, U t φ ∈ D) :
    IsSelfAdjoint (generator U) ∧ ((generator U).domRestrict D).closure = generator U ∧
      ((generator U).domRestrict D).IsEssentiallySelfAdjoint := by
  set T := (generator U).domRestrict D with hTdef
  have hTdom : T.domain = D := by
    rw [hTdef, LinearPMap.domRestrict_domain, inf_eq_left.mpr hDA]
  have hTd : HasDenseDomain T := by
    show Dense (T.domain : Set H); rw [hTdom]; exact hD
  have hTle : T ≤ generator U := LinearPMap.domRestrict_le
  have hTapp : ∀ x : T.domain, T x = generator U ⟨x, hTle.1 x.2⟩ := fun x => hTle.2 rfl
  have hTsym : IsSymmetric T := fun φ ψ => by
    rw [hTapp, hTapp]
    exact isSymmetric_generator hU ⟨φ, hTle.1 φ.2⟩ ⟨ψ, hTle.1 ψ.2⟩
  have key : ∀ ε : ℝ, ε ≠ 0 → ker (subSmul T† ((ε : ℂ) * I)) = ⊥ := by
    intro ε hε
    rw [Submodule.eq_bot_iff]
    intro ψ hψ
    obtain ⟨hd, h0⟩ := mem_ker.1 hψ
    have hAψ : T† ⟨ψ, hd⟩ = ((ε : ℂ) * I) • ψ :=
      sub_eq_zero.1 (by rw [subSmul_apply] at h0; exact h0)
    have horth : ψ ∈ T.domainᗮ := by
      rw [Submodule.mem_orthogonal]
      intro φ hφ
      have hφD : φ ∈ D := hTdom ▸ hφ
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪U s φ, ψ⟫_ℂ) ((ε : ℂ) * ⟪U t φ, ψ⟫_ℂ) t := by
        intro t
        obtain ⟨h, hd', -⟩ := hU.hasDerivAt_orbit_generator ⟨φ, hDA hφD⟩ t
        have hUt : U t φ ∈ T.domain := hTdom ▸ hInv t φ hφD
        have hadj := LinearPMap.adjoint_isFormalAdjoint hTd ⟨ψ, hd⟩ ⟨U t φ, hUt⟩
        rw [hAψ, hTapp] at hadj
        have hk : ⟪generator U ⟨U t φ, h⟩, ψ⟫_ℂ = (ε : ℂ) * I * ⟪U t φ, ψ⟫_ℂ := by
          rw [← inner_conj_symm, ← hadj, inner_smul_left, map_mul, inner_conj_symm]
          simp [Complex.conj_I]
        convert hd'.inner ℂ (hasDerivAt_const t ψ) using 1
        simp only [inner_zero_right, zero_add, inner_smul_left, hk, Complex.conj_I]
        ring_nf
        rw [Complex.I_sq]
        ring
      have := eq_zero_of_hasDerivAt_of_bounded hε hderiv
        ⟨‖φ‖ * ‖ψ‖, fun t => (norm_inner_le_norm _ _).trans (by rw [LinearIsometryEquiv.norm_map])⟩
      simpa [hU.map_zero] using this
    rwa [dense_iff_orthogonal_eq_bot.1 hTd] at horth
  have hESA : Hilbert6.Spectral.Unbounded.IsEssentiallySelfAdjoint T := by
    rw [isEssentiallySelfAdjoint_iff_dense_range hTd hTsym, dense_iff_orthogonal_eq_bot,
      dense_iff_orthogonal_eq_bot, orthogonal_range_subSmul hTd, orthogonal_range_subSmul hTd,
      map_neg, Complex.conj_I, neg_neg]
    exact ⟨by simpa using key (-1) (by norm_num), by simpa using key 1 one_ne_zero⟩
  obtain ⟨hA, -, -, -⟩ := stone hU hc
  have hcl : T.closure = generator U := (eq_closure_of_isSelfAdjoint_of_le hESA hA hTle).symm
  refine ⟨hA, hcl, ?_⟩
  rw [LinearPMap.isEssentiallySelfAdjoint_def, hcl]
  exact hA

end Core

/-! ### The magnetic momentum commutes with the kinetic momenta -/

section Commute

variable {ψ : ℝ → ℝ → ℂ}

private lemma mc_eq (α e B : ℝ) (u : ℝ × ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) :
    magneticMomentum α e B u ψ x y =
      (u.1 : ℂ) * (kineticX α e B ψ x y - ((e * B : ℝ) : ℂ) * (y : ℂ) * ψ x y) +
        (u.2 : ℂ) * (kineticY α e B ψ x y + ((e * B : ℝ) : ℂ) * (x : ℂ) * ψ x y) := by
  simp only [magneticMomentum, kineticX, kineticY]
  push_cast
  ring

private lemma mc_two : (2 : WithTop ℕ∞) ≤ ∞ := by simp

private lemma mc_symm (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) p v w =
      fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) p w v :=
  (ContDiffAt.isSymmSndFDerivAt (hψ.contDiffAt (x := p)) (by simp)) v w

private lemma mc_dx (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    HasDerivAt (fun x' => ψ x' y) (fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0)) x :=
  hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))

private lemma mc_dy (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    HasDerivAt (fun y' => ψ x y') (fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1)) y :=
  hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))

/-- **`K_u` commutes with `Πₓ`.** For every gauge, direction `u` and `C²` wave function,
`K_u(Πₓψ) = Πₓ(K_uψ)` pointwise. -/
theorem magneticMomentum_commute_kineticX (α e B : ℝ) (u : ℝ × ℝ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    magneticMomentum α e B u (kineticX α e B ψ) x y =
      kineticX α e B (magneticMomentum α e B u ψ) x y := by
  have hK := ((((hasDerivAt_kineticX_x α e B hψ x y).sub
      ((hasDerivAt_const x (((e * B : ℝ) : ℂ) * (y : ℂ))).mul (mc_dx hψ x y))).const_mul
        (u.1 : ℂ)).add
    ((((hasDerivAt_kineticY_x α e B hψ x y).add
      ((((hasDerivAt_id x).ofReal_comp).const_mul ((e * B : ℝ) : ℂ)).mul (mc_dx hψ x y))).const_mul
        (u.2 : ℂ))))
  have hK' := hK.congr_of_eventuallyEq (f₁ := fun x' => magneticMomentum α e B u ψ x' y)
    (Eventually.of_forall fun x' => by
      dsimp only; rw [mc_eq]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq])
  rw [kineticX_apply_of_hasDerivAt hK']
  simp only [magneticMomentum, partialX, partialY]
  rw [(hasDerivAt_kineticX_x α e B hψ x y).deriv, (hasDerivAt_kineticX_y α e B hψ x y).deriv]
  simp only [kineticX, partialX, (mc_dx hψ x y).deriv, (mc_dy hψ x y).deriv,
    id_eq]
  rw [mc_symm hψ (x, y) (1, 0) (0, 1)]
  push_cast
  ring

/-- **`K_u` commutes with `Π_y`.** For every gauge, direction `u` and `C²` wave function,
`K_u(Π_yψ) = Π_y(K_uψ)` pointwise. -/
theorem magneticMomentum_commute_kineticY (α e B : ℝ) (u : ℝ × ℝ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    magneticMomentum α e B u (kineticY α e B ψ) x y =
      kineticY α e B (magneticMomentum α e B u ψ) x y := by
  have hK := ((((hasDerivAt_kineticX_y α e B hψ x y).sub
      ((((hasDerivAt_id y).ofReal_comp).const_mul ((e * B : ℝ) : ℂ)).mul (mc_dy hψ x y))).const_mul
        (u.1 : ℂ)).add
    ((((hasDerivAt_kineticY_y α e B hψ x y).add
      ((hasDerivAt_const y (((e * B : ℝ) : ℂ) * (x : ℂ))).mul (mc_dy hψ x y))).const_mul
        (u.2 : ℂ))))
  have hK' := hK.congr_of_eventuallyEq (f₁ := fun y' => magneticMomentum α e B u ψ x y')
    (Eventually.of_forall fun y' => by
      dsimp only; rw [mc_eq]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq])
  rw [kineticY_apply_of_hasDerivAt hK']
  simp only [magneticMomentum, partialX, partialY]
  rw [(hasDerivAt_kineticY_x α e B hψ x y).deriv, (hasDerivAt_kineticY_y α e B hψ x y).deriv]
  simp only [kineticY, partialY, (mc_dx hψ x y).deriv, (mc_dy hψ x y).deriv,
    id_eq]
  rw [mc_symm hψ (x, y) (1, 0) (0, 1)]
  push_cast
  ring

private lemma mc_smoothX (α e B : ℝ) (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (kineticX α e B ψ)) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry ψ) := hψ.of_le mc_two
  have he : Function.uncurry (kineticX α e B ψ) = fun p : ℝ × ℝ =>
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) p (1, 0) +
        ((α * e * B * p.2 : ℝ) : ℂ) * Function.uncurry ψ p := by
    funext ⟨x, y⟩
    exact kineticX_apply α e B h2 x y
  rw [he]
  have hd := (contDiff_infty_iff_fderiv.1 hψ).2
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((α * e * B * p.2 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  exact (contDiff_const.mul (hd.clm_apply contDiff_const)).add (hr.mul hψ)

private lemma mc_smoothY (α e B : ℝ) (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (kineticY α e B ψ)) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry ψ) := hψ.of_le mc_two
  have he : Function.uncurry (kineticY α e B ψ) = fun p : ℝ × ℝ =>
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) p (0, 1) -
        (((1 - α) * e * B * p.1 : ℝ) : ℂ) * Function.uncurry ψ p := by
    funext ⟨x, y⟩
    exact kineticY_apply α e B h2 x y
  rw [he]
  have hd := (contDiff_infty_iff_fderiv.1 hψ).2
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (((1 - α) * e * B * p.1 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.mul (hd.clm_apply contDiff_const)).sub (hr.mul hψ)

private lemma mc_linear (α e B : ℝ) (u : ℝ × ℝ) (a b : ℝ → ℝ → ℂ) (c : ℂ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (hb : ContDiff ℝ ∞ (Function.uncurry b)) (x y : ℝ) :
    magneticMomentum α e B u (fun x y => (a x y + b x y) / c) x y =
      (magneticMomentum α e B u a x y + magneticMomentum α e B u b x y) / c := by
  have ha2 : ContDiff ℝ 2 (Function.uncurry a) := ha.of_le mc_two
  have hb2 : ContDiff ℝ 2 (Function.uncurry b) := hb.of_le mc_two
  have h1 : deriv (fun x' => (a x' y + b x' y) / c) x =
      (fderiv ℝ (Function.uncurry a) (x, y) (1, 0) + fderiv ℝ (Function.uncurry b) (x, y) (1, 0)) / c :=
    (((mc_dx ha2 x y).add (mc_dx hb2 x y)).div_const c).deriv
  have h2 : deriv (fun y' => (a x y' + b x y') / c) y =
      (fderiv ℝ (Function.uncurry a) (x, y) (0, 1) + fderiv ℝ (Function.uncurry b) (x, y) (0, 1)) / c :=
    (((mc_dy ha2 x y).add (mc_dy hb2 x y)).div_const c).deriv
  simp only [magneticMomentum, partialX, partialY]
  rw [h1, h2, (mc_dx ha2 x y).deriv, (mc_dx hb2 x y).deriv, (mc_dy ha2 x y).deriv,
    (mc_dy hb2 x y).deriv]
  ring

/-- **`K_u` commutes with the magnetic Hamiltonian.** For every gauge, mass, direction `u` and
smooth wave function (in particular every Schwartz function), `K_u(H_αψ) = H_α(K_uψ)`. -/
theorem magneticMomentum_commute_hamiltonian (α m e B : ℝ) (u : ℝ × ℝ)
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    magneticMomentum α e B u (magneticHamiltonian α m e B ψ) =
      magneticHamiltonian α m e B (magneticMomentum α e B u ψ) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry ψ) := hψ.of_le mc_two
  have hX := mc_smoothX α e B hψ
  have hY := mc_smoothY α e B hψ
  have eX : kineticX α e B (magneticMomentum α e B u ψ) =
      magneticMomentum α e B u (kineticX α e B ψ) :=
    funext fun x => funext fun y => (magneticMomentum_commute_kineticX α e B u h2 x y).symm
  have eY : kineticY α e B (magneticMomentum α e B u ψ) =
      magneticMomentum α e B u (kineticY α e B ψ) :=
    funext fun x => funext fun y => (magneticMomentum_commute_kineticY α e B u h2 x y).symm
  funext x y
  rw [show magneticHamiltonian α m e B ψ = fun x y => (kineticX α e B (kineticX α e B ψ) x y +
    kineticY α e B (kineticY α e B ψ) x y) / (2 * m) from rfl]
  simp only [magneticHamiltonian]
  rw [mc_linear α e B u (kineticX α e B (kineticX α e B ψ)) (kineticY α e B (kineticY α e B ψ))
    _ (mc_smoothX α e B hX) (mc_smoothY α e B hY), eX, eY,
    ← magneticMomentum_commute_kineticX α e B u (hX.of_le mc_two) x y,
    ← magneticMomentum_commute_kineticY α e B u (hY.of_le mc_two) x y]

end Commute

/-! ### The magnetic momentum generates the rephased magnetic translations -/

section Generator

open Hilbert6.Spectral.Stone

/-- Multiplication by the phase `e^{ir}` as a unitary. -/
private noncomputable def scRot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) :
    E ≃ₗᵢ[ℂ] E where
  toFun x := cexp (I * (r : ℂ)) • x
  invFun x := cexp (-(I * (r : ℂ))) • x
  map_add' x y := smul_add _ x y
  map_smul' c x := by rw [RingHom.id_apply]; exact smul_comm _ c x
  left_inv x := by simp only [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_smul]
  right_inv x := by simp only [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_smul]
  norm_map' x := by
    have h1 : ‖cexp (I * (r : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
    show ‖cexp (I * (r : ℂ)) • x‖ = ‖x‖
    rw [norm_smul, h1, one_mul]

/-- The reparametrised rephased magnetic translations `W_t = V_{−ħt}`, `V_s = e^{iφ(s)}U_{su}`. -/
private noncomputable def scW (α e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (t : ℝ) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (U ((-((ℏ : ℝ) * t)) • u)).trans
    (scRot (e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (-((ℏ : ℝ) * t)) ^ 2 / 2))

private lemma scW_apply (α e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (t : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    scW α e B u U t f =
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (-((ℏ : ℝ) * t)) ^ 2 / 2 : ℝ) : ℂ)) •
        U ((-((ℏ : ℝ) * t)) • u) f := rfl

/-- A magnetic-translation unitary maps Schwartz classes to Schwartz classes. -/
private lemma sc_schwartz (α e B : ℝ) (v : ℝ × ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2)
    (s : 𝓢(ℝ × ℝ, ℂ)) : ∃ s' : 𝓢(ℝ × ℝ, ℂ), U (schwartzL2 s) = schwartzL2 s' := by
  obtain ⟨T, hT⟩ := magneticTranslation_schwartz α e B v.1 v.2
  refine ⟨T s, Lp.ext ?_⟩
  have hs : (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s := s.coeFn_toLp two_ne_zero volume
  have hTs : (schwartzL2 (T s) : ℝ × ℝ → ℂ) =ᵐ[volume] T s := (T s).coeFn_toLp two_ne_zero volume
  have hsh := (measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) v).quasiMeasurePreserving.ae_eq_comp hs
  filter_upwards [hU (schwartzL2 s), hTs, hsh] with p h1 h2 h3
  rw [h1, h2, hT]
  simp only [magneticTranslation, Function.comp_apply] at h3 ⊢
  rw [show ((p.1 - v.1, p.2 - v.2) : ℝ × ℝ) = p - v from rfl, h3]

private lemma sc_hbar : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'

/-- **The magnetic momentum generates the magnetic translations.** For every gauge `α`, all `e, B`,
every direction `u` and every family `U_v` of unitaries of `L²(ℝ²)` acting a.e. as the magnetic
translations `T_v`, there is an operator `K` with domain exactly the Schwartz classes, acting on
`f ∈ 𝓢` as the magnetic momentum `K_u f` (again a Schwartz function), which is essentially
self-adjoint, and whose closure `K̄` gives the rephased translations
`e^{iφ(s)} U_{su} = e^{−isK̄/ħ}` (`expUnitary hK (−s/ħ)`, Hilbert6's `e^{itK̄}` at `t = −s/ħ`),
`φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2`. `K̄` is the only self-adjoint operator with this property. -/
theorem magneticTranslation_L2_stoneCore (α e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U v f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2) :
    ∃ K : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f, f ∈ K.domain ↔ ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = f) ∧
      (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (hs : schwartzL2 s ∈ K.domain), ∃ k : 𝓢(ℝ × ℝ, ℂ),
        (∀ p : ℝ × ℝ, k p = magneticMomentum α e B u (fun x y => s (x, y)) p.1 p.2) ∧
        K ⟨schwartzL2 s, hs⟩ = schwartzL2 k) ∧
      K.IsEssentiallySelfAdjoint ∧
      ∃ hK : IsSelfAdjoint K.closure,
        (∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
          cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
            U (s • u) f = expUnitary hK (-(s / (ℏ : ℝ))) f) ∧
        ∀ (C : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
          (hC : IsSelfAdjoint C), (∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
            cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
              U (s • u) f = expUnitary hC (-(s / (ℏ : ℝ))) f) → C = K.closure := by
  obtain ⟨h0, hadd, -, hcont, hder⟩ := magneticTranslation_L2_stoneGenerator α e B u U hU
  set W := scW α e B u U with hWdef
  have hWg : IsOneParameterUnitaryGroup W := by
    refine ⟨fun f => ?_, fun s t f => ?_⟩
    · rw [hWdef, scW_apply, show -((ℏ : ℝ) * 0) = 0 by ring]
      exact h0 f
    · rw [hWdef, scW_apply, scW_apply, scW_apply,
        show -((ℏ : ℝ) * (s + t)) = -((ℏ : ℝ) * s) + -((ℏ : ℝ) * t) by ring]
      exact (hadd _ _ f).symm
  have hWc : IsStronglyContinuous W := fun f => by
    have := (hcont f).comp (show Continuous fun t : ℝ => -((ℏ : ℝ) * t) by fun_prop)
    simpa only [hWdef, scW_apply, Function.comp_def] using this
  set D : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
    LinearMap.range (schwartzL2 : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))) with hDdef
  have hDmem : ∀ f, f ∈ D ↔ ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = f := fun f => LinearMap.mem_range
  have hDd : Dense (D : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) :=
    landauSchwartzHamiltonian_hasDenseDomain 0 0 0
  -- the generator of `W` on Schwartz classes
  have hgen : ∀ f : 𝓢(ℝ × ℝ, ℂ), ∃ k : 𝓢(ℝ × ℝ, ℂ),
      (∀ p : ℝ × ℝ, k p = magneticMomentum α e B u (fun x y => f (x, y)) p.1 p.2) ∧
      ∃ h : schwartzL2 f ∈ (generator W).domain, generator W ⟨schwartzL2 f, h⟩ = schwartzL2 k := by
    intro f
    obtain ⟨k, hk, hd⟩ := hder f
    refine ⟨k, fun ⟨x, y⟩ => ?_, ?_⟩
    · rw [hk (x, y)]
      simp only [magneticMomentum, partialX, partialY]
      rw [(hasDerivAt_sliceX (f.differentiableAt (x := (x, y))).hasFDerivAt).deriv,
        (hasDerivAt_sliceY (f.differentiableAt (x := (x, y))).hasFDerivAt).deriv]
    · rw [exists_generator_eq_iff]
      have hd' : HasDerivAt (fun s : ℝ =>
          cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
            U (s • u) (schwartzL2 f)) ((-(I / ((ℏ : ℝ) : ℂ))) • schwartzL2 k) (-((ℏ : ℝ) * 0)) := by
        rw [show -((ℏ : ℝ) * 0) = 0 by ring]; exact hd
      have hh : HasDerivAt (fun t : ℝ => -((ℏ : ℝ) * t)) (-((ℏ : ℝ) * 1)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (ℏ : ℝ)).neg
      have hc := HasDerivAt.scomp (h := fun t : ℝ => -((ℏ : ℝ) * t)) (0 : ℝ) hd' hh
      have hF0 : cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (-((ℏ : ℝ) * 0)) ^ 2 / 2 : ℝ) : ℂ)) •
          U ((-((ℏ : ℝ) * 0)) • u) (schwartzL2 f) = schwartzL2 f := by
        rw [show -((ℏ : ℝ) * 0) = 0 by ring]; exact h0 _
      have ht := (hasDerivAt_iff_tendsto_slope.1 hc).const_smul (I⁻¹)
      have hval : I⁻¹ • ((-((ℏ : ℝ) * 1)) • (-(I / ((ℏ : ℝ) : ℂ))) • schwartzL2 k) = schwartzL2 k := by
        have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sc_hbar
        have hs : I⁻¹ * (((-((ℏ : ℝ) * 1)) : ℝ) : ℂ) * -(I / ((ℏ : ℝ) : ℂ)) = 1 := by
          push_cast
          field_simp
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul]
        exact (congrArg (fun z : ℂ => z • schwartzL2 k) hs).trans (one_smul ℂ _)
      rw [hval] at ht
      refine ht.congr' (eventually_nhdsWithin_of_forall fun t (htne : t ≠ 0) => ?_)
      simp only [slope_def_module, sub_zero, Function.comp_apply, generatorQuotient, hF0,
        hWdef, scW_apply]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_inv]
      congr 1
      simp
  have hDA : D ≤ (generator W).domain := by
    intro g hg
    obtain ⟨f, rfl⟩ := (hDmem g).1 hg
    obtain ⟨k, -, h, -⟩ := hgen f
    exact h
  have hInv : ∀ (t : ℝ), ∀ φ ∈ D, W t φ ∈ D := by
    intro t φ hφ
    obtain ⟨f, rfl⟩ := (hDmem φ).1 hφ
    obtain ⟨f', hf'⟩ := sc_schwartz α e B _ (U ((-((ℏ : ℝ) * t)) • u)) (hU _) f
    rw [hWdef, scW_apply, hf', ← map_smul]
    exact (hDmem _).2 ⟨_, rfl⟩
  obtain ⟨hA, hcl, hesa⟩ := stone_invariant_core hWg hWc D hDd hDA hInv
  obtain ⟨hA', -, hWexp, huniq⟩ := stone hWg hWc
  have hVW : ∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f = W (-(s / (ℏ : ℝ))) f := by
    intro s f
    rw [hWdef, scW_apply, show -((ℏ : ℝ) * -(s / (ℏ : ℝ))) = s by field_simp [sc_hbar]]
  refine ⟨(generator W).domRestrict D, fun f => ?_, fun s hs => ?_, hesa, ?_⟩
  · rw [LinearPMap.domRestrict_domain, inf_eq_left.mpr hDA]
    exact hDmem f
  · obtain ⟨k, hk, h, hkv⟩ := hgen s
    have hle : (generator W).domRestrict D ≤ generator W := LinearPMap.domRestrict_le
    refine ⟨k, hk, ?_⟩
    rw [← hkv]
    exact hle.2 rfl
  · rw [hcl]
    refine ⟨hA, fun s f => by rw [hVW, hWexp], fun C hC hCV => ?_⟩
    refine huniq C hC fun t => LinearIsometryEquiv.ext fun f => ?_
    have h := hCV (-((ℏ : ℝ) * t)) f
    rw [hVW, show -(-((ℏ : ℝ) * t) / (ℏ : ℝ)) = t by field_simp [sc_hbar]] at h
    exact h

end Generator

end Coelestis.AdvancedQuantum
