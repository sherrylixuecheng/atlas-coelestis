import Coelestis.QuantumFieldTheory.WignerTranslationPhase
import Mathlib.GroupTheory.SemidirectProduct

/-!
# QF-02 · The inhomogeneous Wigner representation on L²

Use the semidirect product of the additive translation group and the group
acting on a momentum orbit. Supply a measure-preserving action, a measurable
fiber action, and a measurable real translation pairing that is additive in
translations and covariant under the orbit action. The pointwise formula
descends uniquely to a representation by complex linear isometric
equivalences on square-integrable sections.

The orbit measure and measurability hypotheses are inputs. Strong continuity
and the classification of irreducible representations remain separate.
Historical source: Wigner (1939), DOI 10.2307/1968551.
Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

/-- A distributive action viewed as automorphisms of the translation group
with its additive law written multiplicatively. -/
def wignerTranslationAut (A G : Type*) [AddCommGroup A] [Group G]
    [DistribMulAction G A] : G →* MulAut (Multiplicative A) :=
  (MulAutMultiplicative A).symm.toMonoidHom.comp (DistribMulAction.toAddAut G A)

/-- The inhomogeneous pointwise Wigner formula determines a unique
representation on L², with its translation part included. -/
theorem wigner_poincare_lp_representation {A G X V : Type*}
    [AddCommGroup A] [Group G] [DistribMulAction G A] [MulAction G X]
    [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (μ : Measure X) (B : A → X → ℝ) (o : X) (boost : X → G)
    (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hFiber : ∀ g : G, Measurable (fun z : X × V =>
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • z.1)) z.2))
    (hPhase : ∀ a, Measurable (B a))
    (hAdd : ∀ a b x, B (a + b) x = B a x + B b x)
    (hCov : ∀ (g : G) a x, B (g • a) x = B a (g⁻¹ • x)) :
    ∃! W : (Multiplicative A ⋊[wignerTranslationAut A G] G) →*
        (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ),
      ∀ k (f : Lp V 2 μ),
        ⇑(W k f) =ᵐ[μ] wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right (⇑f) := by
  let K := Multiplicative A ⋊[wignerTranslationAut A G] G
  let P (k : K) := wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right
  let shift (k : K) (x : X) := k.right⁻¹ • x
  let phase (k : K) := wignerTranslationPhase B k.left.toAdd
  let fiber (k : K) (x : X) := ρ (wignerOrbitCocycle o boost hBoost k.right (shift k x))
  have hPoint (k : K) (f : X → V) (x : X) :
      P k f x = phase k x • fiber k x (f (shift k x)) := rfl
  have hPull (k : K) : MeasurePreserving (shift k) μ μ := hPreserve k.right⁻¹
  have hMem (k : K) (f : Lp V 2 μ) : MemLp (P k (⇑f)) 2 μ :=
    wigner_poincare_map_memLp μ B o boost hBoost ρ hPreserve hFiber
      k.left.toAdd k.right (hPhase k.left.toAdd) f
  let L (k : K) (f : Lp V 2 μ) := (hMem k f).toLp (P k (⇑f))
  have hCoe (k : K) (f : Lp V 2 μ) :
      ⇑(L k f) =ᵐ[μ] P k (⇑f) := (hMem k f).coeFn_toLp
  obtain ⟨U, hU⟩ := wigner_induced_lp_representation μ o boost hBoost ρ hPreserve hFiber
  have hNorm (k : K) (f : Lp V 2 μ) : ‖L k f‖ = ‖f‖ := by
    have hNormAE : ∀ᵐ x ∂μ, ‖P k (⇑f) x‖ = ‖U k.right f x‖ := by
      filter_upwards [hU k.right f] with x hx
      rw [hx]
      simp [P, wignerPoincareMap, wignerTranslationPhase, norm_smul, Complex.norm_exp_ofReal_mul_I]
    calc
      ‖L k f‖ = ‖U k.right f‖ := by
        change ‖(hMem k f).toLp (P k (⇑f))‖ = _
        rw [Lp.norm_toLp, Lp.norm_def (U k.right f)]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          (hMem k f).aestronglyMeasurable (Lp.aestronglyMeasurable _) hNormAE)
      _ = ‖f‖ := (U k.right).norm_map f
  have hLAdd (k : K) (f h : Lp V 2 μ) : L k (f + h) = L k f + L k h := by
    apply Lp.ext
    have hp := (hPull k).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f h)
    filter_upwards [hCoe k (f + h), hCoe k f, hCoe k h, Lp.coeFn_add (L k f) (L k h), hp]
      with x hfh hf hh hsum hx
    change (f + h) (shift k x) = f (shift k x) + h (shift k x) at hx
    rw [hfh, hsum, Pi.add_apply, hf, hh]
    simp only [hPoint, hx, map_add, smul_add]
  have hLSmul (k : K) (c : ℂ) (f : Lp V 2 μ) : L k (c • f) = c • L k f := by
    apply Lp.ext
    have hp := (hPull k).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [hCoe k (c • f), hCoe k f, Lp.coeFn_smul c (L k f), hp]
      with x hcf hf hsmul hx
    change (c • f) (shift k x) = c • f (shift k x) at hx
    rw [hcf, hsmul, Pi.smul_apply, hf]
    simp only [hPoint, hx, map_smul, smul_comm (phase k x) c]
  have hLOne (f : Lp V 2 μ) : L 1 f = f := by
    apply Lp.ext
    filter_upwards [hCoe 1 f] with x hx
    rw [hx]
    exact congrFun (wigner_poincare_map_one B o boost hBoost ρ hAdd (⇑f)) x
  have hLMul (k l : K) (f : Lp V 2 μ) : L (k * l) f = L k (L l f) := by
    apply Lp.ext
    have hp := (hPull k).quasiMeasurePreserving.ae_eq_comp (hCoe l f)
    filter_upwards [hCoe (k * l) f, hCoe k (L l f), hp] with x hkl hk hx
    change L l f (shift k x) = P l (⇑f) (shift k x) at hx
    rw [hkl, hk, hPoint k (⇑(L l f)), hx, ← hPoint]
    exact congrFun (wigner_poincare_map_comp B o boost hBoost ρ hAdd hCov
      k.left.toAdd l.left.toAdd k.right l.right (⇑f)) x
  let T (k : K) : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ :=
    { toFun := L k
      invFun := L k⁻¹
      left_inv := fun f => by rw [← hLMul, inv_mul_cancel, hLOne]
      right_inv := fun f => by rw [← hLMul, mul_inv_cancel, hLOne]
      map_add' := hLAdd k
      map_smul' := hLSmul k
      norm_map' := hNorm k }
  let W : K →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ) :=
    { toFun := T
      map_one' := LinearIsometryEquiv.ext hLOne
      map_mul' := fun k l => LinearIsometryEquiv.ext (hLMul k l) }
  refine ⟨W, hCoe, ?_⟩
  intro Z hZ
  apply MonoidHom.ext
  intro k
  apply LinearIsometryEquiv.ext
  intro f
  exact Lp.ext ((hZ k f).trans (hCoe k f).symm)

end Coelestis.QuantumFieldTheory
