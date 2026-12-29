import Coelestis.AdvancedQuantum.LandauSchwartzCore

/-!
# QA-19 · Magnetic translations as unitaries on `L²(ℝ²)` commuting with the Landau Hamiltonian

Spinless particle of charge `e`, mass `m`, uniform field `B` in the plane; vector potential
`A = (−α B y, (1 − α) B x)` (gauge parameter `α`). The pointwise magnetic translation of QA-46
(`LandauMagneticTranslation`) is `(T_{(a,b)} ψ)(x, y) = e^{iφ(x,y)} ψ(x − a, y − b)` with
`φ(x, y) = (eB/ħ)((1 − α) a y − α b x)`. Proved here:

1. `magneticTranslation_L2_unitary`: for every gauge `α`, every `e, B` and every `(a, b)`,
   `T_{(a,b)}` acts on `L²(ℝ²)` as a linear isometric equivalence `U` (a unitary), with
   `U f = T_{(a,b)} f` almost everywhere;
2. `magneticTranslation_schwartz`: for every gauge `T_{(a,b)}` is a continuous linear map of
   `𝓢(ℝ², ℂ)` into itself, and in the Landau gauge `α = 0` it commutes with the Schwartz-space
   Landau Hamiltonian `schwartzLandauOp m e B` of `LandauSchwartzCore`;
3. `magneticTranslation_L2_commute_closure`: in the Landau gauge, every such unitary maps the
   domain of the closure `H̄` of the Schwartz-core Hamiltonian onto itself and `H̄ U = U H̄` there
   (also on the Schwartz core itself);
4. `magneticTranslation_L2_weyl`: for every gauge, the Weyl relation
   `U_u U_v = e^{iθ(u,v)} U_v U_u`, `θ(u, v) = (eB/ħ)(u₁v₂ − u₂v₁)`, on `L²(ℝ²)`.

**Assumptions.** None on `m, e, B` (sign conditions are not needed: the closure argument uses
only that the Schwartz-core operator is symmetric and densely defined, which holds for all
parameters). The Hamiltonian in 2–3 is the Landau-gauge one (`α = 0`), the only gauge in which
`LandauSchwartzCore` defines it. The unitaries are characterised by their almost-everywhere
action, which determines them uniquely.

**Proof sketch.** Write `T` as a unimodular continuous phase times the translation by `(a, b)`,
which preserves Lebesgue measure on `ℝ²`; hence `T` preserves `L²`, almost-everywhere equality
and the `L²` norm, and its pointwise inverse `p ↦ e^{−iφ(p+u)} f(p + u)` gives the inverse. On
Schwartz space, `T = (multiplication by e^{iφ}) ∘ (translation)` is `smulLeftCLM ∘ compSubConstCLM`
(the phase is linear, so of temperate growth); the commutation is QA-46's
`magneticHamiltonian_magneticTranslation` on the `C²` function `s`. Then `U` and `U⁻¹` map the
graph of the Schwartz-core operator `L` into itself (`U⁻¹ s = c · T_{−u} s` by QA-46's composition
law); `U × U` is continuous, so it maps the closure of the graph, the graph of `L̄`, into itself.
The Weyl relation is QA-46's `magneticTranslation_commute`, transported through
almost-everywhere equalities.

**Not covered.** The magnetic translations as a projective unitary representation (strong
continuity in `(a, b)`); the symmetric-gauge (`α ≠ 0`) Hamiltonian on Schwartz space; the
commutation with `H̄` in gauges other than `α = 0`.

Catalogue: toward QA-19 (proposed QA-19.61–QA-19.65 in the round-10 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants

namespace Coelestis.AdvancedQuantum

/-- Pointwise magnetic translation acting on functions of `p = (x, y)`. -/
private noncomputable def mtP (α e B : ℝ) (u : ℝ × ℝ) (g : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun p => magneticTranslation α e B u.1 u.2 (fun x y => g (x, y)) p.1 p.2

private lemma mtP_apply (α e B : ℝ) (u : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    mtP α e B u g p = cexp (I * (magneticPhase α e B u.1 u.2 p.1 p.2 : ℂ)) * g (p - u) := rfl

/-- A twisted translation `p ↦ e^{iφ(p)} g(p − v)` with a continuous real phase `φ`. -/
private noncomputable def tw (φ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (g : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun p => cexp (I * (φ p : ℂ)) * g (p - v)

private lemma mp_sub (v : ℝ × ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => p - v) volume volume :=
  measurePreserving_sub_right volume v

private lemma tw_congr_ae (φ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) {g g' : ℝ × ℝ → ℂ}
    (h : g =ᵐ[volume] g') : tw φ v g =ᵐ[volume] tw φ v g' := by
  filter_upwards [(mp_sub v).quasiMeasurePreserving.ae_eq_comp h] with p hp
  simp only [tw, Function.comp_apply] at hp ⊢
  rw [hp]

private lemma tw_norm (φ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ‖tw φ v g p‖ = ‖(g ∘ fun q => q - v) p‖ := by
  simp only [tw, norm_mul, norm_exp_I_mul_ofReal, one_mul, Function.comp_apply]

private lemma tw_aesm {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ) {g : ℝ × ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (tw φ v g) volume := by
  have hc : Continuous fun p => cexp (I * (φ p : ℂ)) := by fun_prop
  exact hc.aestronglyMeasurable.mul (hg.comp_measurePreserving (mp_sub v))

private lemma tw_memLp {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ) {g : ℝ × ℝ → ℂ}
    (hg : MemLp g 2 volume) : MemLp (tw φ v g) 2 volume := by
  have h1 : MemLp (g ∘ fun q => q - v) 2 volume := hg.comp_measurePreserving (mp_sub v)
  exact h1.mono (tw_aesm hφ v hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => (tw_norm φ v g p).le)

private lemma tw_eLpNorm {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ) {g : ℝ × ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (tw φ v g) 2 volume = eLpNorm g 2 volume := by
  rw [eLpNorm_congr_norm_ae (tw_aesm hφ v hg) (hg.comp_measurePreserving (mp_sub v))
    (Filter.Eventually.of_forall (tw_norm φ v g))]
  exact eLpNorm_comp_measurePreserving hg (mp_sub v)

/-- The `L²` action of a twisted translation. -/
private noncomputable def twL {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (tw_memLp hφ v (Lp.memLp f)).toLp _

private lemma twL_ae {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (twL hφ v f : ℝ × ℝ → ℂ) =ᵐ[volume] tw φ v f :=
  MemLp.coeFn_toLp _

private lemma twL_norm {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : ‖twL hφ v f‖ = ‖f‖ := by
  rw [twL, Lp.norm_toLp, Lp.norm_def, tw_eLpNorm hφ v (Lp.aestronglyMeasurable f)]

private lemma twL_add {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ)
    (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    twL hφ v (f + g) = twL hφ v f + twL hφ v g := by
  apply Lp.ext
  filter_upwards [twL_ae hφ v (f + g), twL_ae hφ v f, twL_ae hφ v g,
    Lp.coeFn_add (twL hφ v f) (twL hφ v g), tw_congr_ae φ v (Lp.coeFn_add f g)]
    with p h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5]
  simp only [tw, Pi.add_apply]
  ring

private lemma twL_smul {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (v : ℝ × ℝ) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : twL hφ v (c • f) = c • twL hφ v f := by
  apply Lp.ext
  filter_upwards [twL_ae hφ v (c • f), twL_ae hφ v f, Lp.coeFn_smul c (twL hφ v f),
    tw_congr_ae φ v (Lp.coeFn_smul c f)] with p h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4]
  simp only [tw, Pi.smul_apply, smul_eq_mul]
  ring

private lemma phase_continuous (α e B : ℝ) (u : ℝ × ℝ) :
    Continuous fun p : ℝ × ℝ => magneticPhase α e B u.1 u.2 p.1 p.2 := by
  unfold magneticPhase
  fun_prop

private lemma phaseInv_continuous (α e B : ℝ) (u : ℝ × ℝ) :
    Continuous fun p : ℝ × ℝ => -magneticPhase α e B u.1 u.2 (p + u).1 (p + u).2 := by
  unfold magneticPhase
  fun_prop

/-- The magnetic translation as a unitary of `L²(ℝ²)`. -/
private noncomputable def mtU (α e B : ℝ) (u : ℝ × ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun := twL (phase_continuous α e B u) u
  invFun := twL (phaseInv_continuous α e B u) (-u)
  map_add' := twL_add (phase_continuous α e B u) u
  map_smul' := twL_smul (phase_continuous α e B u) u
  left_inv f := by
    apply Lp.ext
    filter_upwards [twL_ae (phaseInv_continuous α e B u) (-u) (twL (phase_continuous α e B u) u f),
      tw_congr_ae _ (-u) (twL_ae (phase_continuous α e B u) u f)] with p h1 h2
    rw [h1, h2]
    simp only [tw, sub_neg_eq_add, add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
    rw [ofReal_neg, mul_neg, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [twL_ae (phase_continuous α e B u) u (twL (phaseInv_continuous α e B u) (-u) f),
      tw_congr_ae _ u (twL_ae (phaseInv_continuous α e B u) (-u) f)] with p h1 h2
    rw [h1, h2]
    simp only [tw, sub_neg_eq_add, sub_add_cancel, ← mul_assoc, ← Complex.exp_add]
    rw [ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]
  norm_map' := twL_norm (phase_continuous α e B u) u

private lemma mtU_ae (α e B : ℝ) (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (mtU α e B u f : ℝ × ℝ → ℂ) =ᵐ[volume] mtP α e B u f :=
  (twL_ae (phase_continuous α e B u) u f).trans (Filter.EventuallyEq.of_eq (by funext p; rfl))

/-- **Magnetic translations are unitary on `L²(ℝ²)`.** For every gauge `α`, all `e, B` and every
translation vector `(a, b)`, there is a linear isometric equivalence `U` of `L²(ℝ²)` acting as the
magnetic translation `T_{(a,b)}` almost everywhere. -/
theorem magneticTranslation_L2_unitary (α e B a b : ℝ) :
    ∃ U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2 :=
  ⟨mtU α e B (a, b), mtU_ae α e B (a, b)⟩

private lemma mtP_congr_ae (α e B : ℝ) (u : ℝ × ℝ) {g g' : ℝ × ℝ → ℂ}
    (h : g =ᵐ[volume] g') : mtP α e B u g =ᵐ[volume] mtP α e B u g' :=
  tw_congr_ae (fun p => magneticPhase α e B u.1 u.2 p.1 p.2) u h

/-! ### Schwartz space -/

private lemma phaseFactor_hasTemperateGrowth (α e B : ℝ) (u : ℝ × ℝ) :
    (fun p : ℝ × ℝ => cexp (I * (magneticPhase α e B u.1 u.2 p.1 p.2 : ℂ))).HasTemperateGrowth := by
  let Lφ : ℝ × ℝ →L[ℝ] ℝ := (e * B / (ℏ : ℝ) * ((1 - α) * u.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (e * B / (ℏ : ℝ) * (α * u.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : ∀ p : ℝ × ℝ, magneticPhase α e B u.1 u.2 p.1 p.2 = Lφ p := by
    intro p
    show _ = e * B / (ℏ : ℝ) * ((1 - α) * u.1) * p.2 - e * B / (ℏ : ℝ) * (α * u.2) * p.1
    simp only [magneticPhase]
    ring
  have h := Complex.hasTemperateGrowth_exp_mul_I.comp Lφ.hasTemperateGrowth
  have hEq : (fun p : ℝ × ℝ => cexp (I * (magneticPhase α e B u.1 u.2 p.1 p.2 : ℂ))) =
      (fun x : ℝ => cexp (x * I)) ∘ Lφ := by
    funext p
    simp only [Function.comp_apply, hL, mul_comm I]
  rw [hEq]
  exact h

/-- The magnetic translation on Schwartz space. -/
private noncomputable def schT (α e B : ℝ) (u : ℝ × ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  smulLeftCLM ℂ (fun p : ℝ × ℝ => cexp (I * (magneticPhase α e B u.1 u.2 p.1 p.2 : ℂ))) ∘L
    compSubConstCLM ℂ u

private lemma schT_apply (α e B : ℝ) (u : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    schT α e B u s p = mtP α e B u s p := by
  rw [schT, ContinuousLinearMap.comp_apply,
    smulLeftCLM_apply_apply (phaseFactor_hasTemperateGrowth α e B u), compSubConstCLM_apply,
    smul_eq_mul, mtP_apply]

private lemma schT_curry (α e B : ℝ) (u : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    (fun x y => schT α e B u s (x, y)) =
      magneticTranslation α e B u.1 u.2 (fun x y => s (x, y)) := by
  funext x y
  rw [schT_apply]
  rfl

private lemma schT_commute (m e B : ℝ) (u : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    schwartzLandauOp m e B (schT 0 e B u s) = schT 0 e B u (schwartzLandauOp m e B s) := by
  ext ⟨x, y⟩
  have hC : ContDiff ℝ 2 (Function.uncurry fun x' y' => s (x', y')) := by
    have h := s.smooth 2
    exact_mod_cast h
  rw [schwartzLandauOp_apply, schT_curry, magneticHamiltonian_magneticTranslation m hC,
    schT_apply, mtP_apply]
  simp only [magneticTranslation]
  rw [← schwartzLandauOp_apply]
  rfl

/-- **Magnetic translations preserve Schwartz space.** For every gauge `α` the magnetic
translation `T_{(a,b)}` is a continuous linear map of `𝓢(ℝ², ℂ)` into itself. -/
theorem magneticTranslation_schwartz (α e B a b : ℝ) :
    ∃ T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ), ∀ s : 𝓢(ℝ × ℝ, ℂ), ∀ p : ℝ × ℝ,
      T s p = magneticTranslation α e B a b (fun x y => s (x, y)) p.1 p.2 :=
  ⟨schT α e B (a, b), fun s p => schT_apply α e B (a, b) s p⟩

/-- **Landau gauge: commutation on Schwartz space.** In the Landau gauge `α = 0`, for all
`m, e, B`, the magnetic translation on `𝓢(ℝ², ℂ)` commutes with the Schwartz-space Landau
Hamiltonian `schwartzLandauOp m e B`. -/
theorem magneticTranslation_schwartz_commute (m e B a b : ℝ) :
    ∃ T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ),
      (∀ s : 𝓢(ℝ × ℝ, ℂ), ∀ p : ℝ × ℝ,
        T s p = magneticTranslation 0 e B a b (fun x y => s (x, y)) p.1 p.2) ∧
      ∀ s : 𝓢(ℝ × ℝ, ℂ), schwartzLandauOp m e B (T s) = T (schwartzLandauOp m e B s) :=
  ⟨schT 0 e B (a, b), fun s p => schT_apply 0 e B (a, b) s p, schT_commute m e B (a, b)⟩

/-! ### Commutation with the closure -/

private lemma schwartzL2_ae (s : 𝓢(ℝ × ℝ, ℂ)) :
    (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s :=
  s.coeFn_toLp two_ne_zero volume

private lemma L_apply (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ))
    (h : schwartzL2 s ∈ (landauSchwartzHamiltonian m e B).domain) :
    landauSchwartzHamiltonian m e B ⟨schwartzL2 s, h⟩ = schwartzL2 (schwartzLandauOp m e B s) := by
  have hs : (⟨schwartzL2 s, h⟩ : (landauSchwartzHamiltonian m e B).domain) = schwartzL2Equiv s :=
    Subtype.ext rfl
  rw [hs]
  change schwartzL2 (schwartzLandauOp m e B (schwartzL2Equiv.symm (schwartzL2Equiv s))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- A unitary acting as `T_u` a.e. maps the class of `s` to the class of `T_u s`. -/
private lemma U_schwartzL2 (α e B : ℝ) (u : ℝ × ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume] mtP α e B u f)
    (s : 𝓢(ℝ × ℝ, ℂ)) : U (schwartzL2 s) = schwartzL2 (schT α e B u s) := by
  apply Lp.ext
  filter_upwards [hU (schwartzL2 s), mtP_congr_ae α e B u (schwartzL2_ae s),
    schwartzL2_ae (schT α e B u s)] with p h1 h2 h3
  rw [h1, h2, h3, schT_apply]

/-- The Schwartz preimage under `T_u`: `c · T_{−u} s` with the constant phase `c` of QA-46's
composition law. -/
private noncomputable def schPre (α e B : ℝ) (u : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  cexp (I * ((e * B / (ℏ : ℝ) * ((1 - α) * -u.1 * u.2 - α * -u.2 * u.1) : ℝ) : ℂ)) •
    schT α e B (-u) s

private lemma schT_schPre (α e B : ℝ) (u : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    schT α e B u (schPre α e B u s) = s := by
  ext p
  have h := congrFun (congrFun (magneticTranslation_comp (α := α) (e := e) (B := B) u.1 u.2
    (-u).1 (-u).2 (fun x y => s (x, y))) p.1) p.2
  rw [schPre, map_smul, smul_apply, smul_eq_mul, schT_apply]
  simp only [mtP]
  rw [schT_curry, h]
  simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_neg, Prod.snd_neg, add_neg_cancel,
    magneticTranslation, magneticPhase, mul_zero, zero_mul, sub_zero, sub_self, ofReal_zero,
    Complex.exp_zero, one_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- Closure transfers commutation: if a bounded `W` maps the graph of a closable `A` into itself,
it maps the graph of `Ā` into itself. -/
private lemma closure_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →ₗ.[ℂ] E) (hA : A.IsClosable) (W : E →L[ℂ] E)
    (hW : ∀ (x : E) (hx : x ∈ A.domain), ∃ hWx : W x ∈ A.domain, A ⟨W x, hWx⟩ = W (A ⟨x, hx⟩))
    (x : E) (hx : x ∈ A.closure.domain) :
    ∃ hWx : W x ∈ A.closure.domain, A.closure ⟨W x, hWx⟩ = W (A.closure ⟨x, hx⟩) := by
  have hmem : ((x : E), A.closure ⟨x, hx⟩) ∈ A.closure.graph := A.closure.mem_graph ⟨x, hx⟩
  rw [← hA.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] at hmem
  have hmaps : Set.MapsTo (fun q : E × E => (W q.1, W q.2)) (A.graph : Set (E × E))
      (A.graph : Set (E × E)) := by
    rintro ⟨y, z⟩ hyz
    obtain ⟨y', hy1, hy2⟩ := (A.mem_graph_iff).1 hyz
    simp only at hy1 hy2
    subst hy1 hy2
    obtain ⟨hWy, hEq⟩ := hW y' y'.2
    exact (A.mem_graph_iff).2 ⟨⟨W y', hWy⟩, rfl, hEq⟩
  have hcont : Continuous (fun q : E × E => (W q.1, W q.2)) := by fun_prop
  have h2 := map_mem_closure hcont hmem hmaps
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, hA.graph_closure_eq_closure_graph,
    LinearPMap.mem_graph_iff] at h2
  obtain ⟨y, hy1, hy2⟩ := h2
  simp only at hy1 hy2
  refine ⟨hy1 ▸ y.2, ?_⟩
  rw [← hy2]
  congr 1
  exact Subtype.ext hy1.symm

/-- **Magnetic translations commute with the closed Landau Hamiltonian.** In the Landau gauge,
for all `m, e, B` and every translation vector `(a, b)`: every unitary `U` of `L²(ℝ²)` acting as
the magnetic translation `T_{(a,b)}` almost everywhere maps the Schwartz core and the domain of
the closure `H̄` of the Schwartz-core Landau Hamiltonian onto themselves, and commutes with the
operator on each: `H̄ U f = U H̄ f`. -/
theorem magneticTranslation_L2_commute_closure (m e B a b : ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation 0 e B a b (fun x y => f (x, y)) p.1 p.2) :
    (∀ f, U f ∈ (landauSchwartzHamiltonian m e B).domain ↔
        f ∈ (landauSchwartzHamiltonian m e B).domain) ∧
    (∀ f (hf : f ∈ (landauSchwartzHamiltonian m e B).domain)
        (hUf : U f ∈ (landauSchwartzHamiltonian m e B).domain),
      landauSchwartzHamiltonian m e B ⟨U f, hUf⟩ = U (landauSchwartzHamiltonian m e B ⟨f, hf⟩)) ∧
    (∀ f, U f ∈ (landauSchwartzHamiltonian m e B).closure.domain ↔
        f ∈ (landauSchwartzHamiltonian m e B).closure.domain) ∧
    ∀ f (hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
        (hUf : U f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      (landauSchwartzHamiltonian m e B).closure ⟨U f, hUf⟩ =
        U ((landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩) := by
  have hU' : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (U f : ℝ × ℝ → ℂ) =ᵐ[volume] mtP 0 e B (a, b) f := hU
  have hUs := U_schwartzL2 0 e B (a, b) U hU'
  have hUinv : ∀ s, U.symm (schwartzL2 s) = schwartzL2 (schPre 0 e B (a, b) s) := fun s => by
    rw [LinearIsometryEquiv.symm_apply_eq, hUs, schT_schPre]
  have hmemS : ∀ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s ∈ (landauSchwartzHamiltonian m e B).domain :=
    fun s => by rw [landauSchwartzHamiltonian_domain]; exact LinearMap.mem_range_self _ s
  -- graph invariance on the core, for `U` and `U⁻¹`
  have hcoreU : ∀ (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
      (hx : x ∈ (landauSchwartzHamiltonian m e B).domain),
      ∃ hWx : U x ∈ (landauSchwartzHamiltonian m e B).domain,
        landauSchwartzHamiltonian m e B ⟨U x, hWx⟩ =
          U (landauSchwartzHamiltonian m e B ⟨x, hx⟩) := by
    intro x hx
    obtain ⟨s, hs⟩ := id hx
    obtain rfl : x = schwartzL2 s := hs.symm
    refine ⟨hUs s ▸ hmemS _, ?_⟩
    have hx' : (⟨U (schwartzL2 s), hUs s ▸ hmemS _⟩ : (landauSchwartzHamiltonian m e B).domain) =
        ⟨schwartzL2 (schT 0 e B (a, b) s), hmemS _⟩ := Subtype.ext (hUs s)
    rw [hx', L_apply m e B _ (hmemS _), L_apply m e B s hx, hUs, schT_commute]
  have hcoreUinv : ∀ (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
      (hx : x ∈ (landauSchwartzHamiltonian m e B).domain),
      ∃ hWx : U.symm x ∈ (landauSchwartzHamiltonian m e B).domain,
        landauSchwartzHamiltonian m e B ⟨U.symm x, hWx⟩ =
          U.symm (landauSchwartzHamiltonian m e B ⟨x, hx⟩) := by
    intro x hx
    obtain ⟨s, hs⟩ := id hx
    obtain rfl : x = schwartzL2 s := hs.symm
    refine ⟨hUinv s ▸ hmemS _, ?_⟩
    have hx' : (⟨U.symm (schwartzL2 s), hUinv s ▸ hmemS _⟩ :
        (landauSchwartzHamiltonian m e B).domain) =
        ⟨schwartzL2 (schPre 0 e B (a, b) s), hmemS _⟩ := Subtype.ext (hUinv s)
    rw [hx', L_apply m e B _ (hmemS _), L_apply m e B s hx, eq_comm,
      LinearIsometryEquiv.symm_apply_eq, hUs, ← schT_commute, schT_schPre]
  have hcl : (landauSchwartzHamiltonian m e B).IsClosable :=
    (landauSchwartzHamiltonian_isSymmetric m e B).isClosable
      (landauSchwartzHamiltonian_hasDenseDomain m e B)
  let WU : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  let WV : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hclU := closure_commute _ hcl WU hcoreU
  have hclV := closure_commute _ hcl WV hcoreUinv
  refine ⟨fun f => ⟨fun h => ?_, fun h => (hcoreU f h).1⟩, fun f hf hUf => ?_,
    fun f => ⟨fun h => ?_, fun h => (hclU f h).1⟩, fun f hf hUf => ?_⟩
  · have := (hcoreUinv (U f) h).1
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  · obtain ⟨_, hEq⟩ := hcoreU f hf
    exact hEq
  · have := (hclV (U f) h).1
    change U.symm (U f) ∈ _ at this
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  · obtain ⟨_, hEq⟩ := hclU f hf
    exact hEq

/-! ### Weyl relation on `L²` -/

/-- **Weyl relation on `L²(ℝ²)`.** For every gauge `α` and all `e, B`, unitaries `U`, `V` acting
almost everywhere as the magnetic translations by `u = (a, b)` and `v = (a', b')` satisfy
`U V = e^{iθ(u,v)} V U` with `θ(u, v) = (eB/ħ)(a b' − a' b)`. -/
theorem magneticTranslation_L2_weyl (α e B a b a' b' : ℝ)
    (U V : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2)
    (hV : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (V f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a' b' (fun x y => f (x, y)) p.1 p.2)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    U (V f) = cexp (I * ((e * B / (ℏ : ℝ) * (a * b' - a' * b) : ℝ) : ℂ)) • V (U f) := by
  have hU' : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (U f : ℝ × ℝ → ℂ) =ᵐ[volume] mtP α e B (a, b) f := hU
  have hV' : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (V f : ℝ × ℝ → ℂ) =ᵐ[volume] mtP α e B (a', b') f := hV
  apply Lp.ext
  filter_upwards [hU' (V f), mtP_congr_ae α e B (a, b) (hV' f), Lp.coeFn_smul
    (cexp (I * ((e * B / (ℏ : ℝ) * (a * b' - a' * b) : ℝ) : ℂ))) (V (U f)), hV' (U f),
    mtP_congr_ae α e B (a', b') (hU' f)] with p h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  have key := congrFun (congrFun (magneticTranslation_commute (α := α) (e := e) (B := B)
    a b a' b' (fun x y => f (x, y))) p.1) p.2
  simp only [Pi.smul_apply, smul_eq_mul] at key
  exact key

end Coelestis.AdvancedQuantum
