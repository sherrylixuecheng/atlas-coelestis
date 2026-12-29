import Coelestis.QuantumFieldTheory.WignerOrbitInduction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Wigner induction on square-integrable orbit sections (QF-02)

For a supplied measure-preserving orbit action and measurable fiber
action, the pointwise Wigner operator descends to square-integrable
sections. Pullback preserves almost-everywhere equality and the
fiber isometries preserve the pointwise norm. The pointwise cocycle
law yields a representation on the L² space by complex linear
isometric equivalences, with inverse prescribed by the inverse group
element.

The invariant measure and joint measurability of the fiber map are
assumptions. Strong continuity, the Poincaré translation factor and
irreducible classification are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

variable {G X V : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

theorem wigner_induced_lp_representation (μ : Measure X)
    (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hFiber : ∀ g : G, Measurable (fun z : X × V =>
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • z.1)) z.2)) :
    ∃ W : G →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ), ∀ g (f : Lp V 2 μ),
      ⇑(W g f) =ᵐ[μ] wignerInducedMap o boost hBoost ρ g (⇑f) := by
  let M (g : G) := wignerInducedMap o boost hBoost ρ g
  let shift (g : G) (x : X) : X := g⁻¹ • x
  let fiber (g : G) (x : X) : V ≃ₗᵢ[ℂ] V :=
    ρ (wignerOrbitCocycle o boost hBoost g (shift g x))
  have hPoint (g : G) (f : X → V) (x : X) : M g f x = fiber g x (f (shift g x)) := rfl
  have hPull (g : G) : MeasurePreserving (shift g) μ μ := hPreserve g⁻¹
  have hMem (g : G) (f : Lp V 2 μ) : MemLp (M g (⇑f)) 2 μ := by
    have hPullMem := (Lp.memLp f).comp_measurePreserving (hPull g)
    have hM : AEMeasurable (M g (⇑f)) μ :=
      (hFiber g).comp_aemeasurable (measurable_id.aemeasurable.prodMk
        hPullMem.aestronglyMeasurable.aemeasurable)
    exact hPullMem.congr_norm hM.aestronglyMeasurable
      (ae_of_all _ fun x => by simp only [hPoint, LinearIsometryEquiv.norm_map, Function.comp_apply])
  let A (g : G) (f : Lp V 2 μ) := (hMem g f).toLp (M g (⇑f))
  have hCoe (g : G) (f : Lp V 2 μ) :
      ⇑(A g f) =ᵐ[μ] M g (⇑f) := (hMem g f).coeFn_toLp
  have hNorm (g : G) (f : Lp V 2 μ) : ‖A g f‖ = ‖f‖ := by
    change ‖(hMem g f).toLp (M g (⇑f))‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def f]
    have hPullMem := (Lp.memLp f).comp_measurePreserving (hPull g)
    exact congrArg ENNReal.toReal ((eLpNorm_congr_norm_ae
      (hMem g f).aestronglyMeasurable hPullMem.aestronglyMeasurable
      (ae_of_all _ fun x => by simp only [hPoint, LinearIsometryEquiv.norm_map, Function.comp_apply])).trans
      (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (hPull g)))
  have hAdd (g : G) (f h : Lp V 2 μ) : A g (f + h) = A g f + A g h := by
    apply Lp.ext
    have hp := (hPull g).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f h)
    filter_upwards [hCoe g (f + h), hCoe g f, hCoe g h, Lp.coeFn_add (A g f) (A g h), hp]
      with x hfg hf hh hsum hx
    change (f + h) (shift g x) = f (shift g x) + h (shift g x) at hx
    rw [hfg, hsum, Pi.add_apply, hf, hh]
    simp only [hPoint, hx, map_add]
  have hSmul (g : G) (c : ℂ) (f : Lp V 2 μ) : A g (c • f) = c • A g f := by
    apply Lp.ext
    have hp := (hPull g).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [hCoe g (c • f), hCoe g f, Lp.coeFn_smul c (A g f), hp]
      with x hcf hf hsmul hx
    change (c • f) (shift g x) = c • f (shift g x) at hx
    rw [hcf, hsmul, Pi.smul_apply, hf]
    simp only [hPoint, hx, map_smul]
  have hOne (f : Lp V 2 μ) : A 1 f = f := by
    apply Lp.ext
    filter_upwards [hCoe 1 f] with x hx
    rw [hx]
    change wignerInducedMap o boost hBoost ρ 1 (⇑f) x = f x
    rw [wigner_induced_map_one] <;> rfl
  have hMul (g h : G) (f : Lp V 2 μ) : A (g * h) f = A g (A h f) := by
    apply Lp.ext
    have hp := (hPull g).quasiMeasurePreserving.ae_eq_comp (hCoe h f)
    filter_upwards [hCoe (g * h) f, hCoe g (A h f), hp] with x hgh hg hx
    change A h f (shift g x) = M h (⇑f) (shift g x) at hx
    rw [hgh, hg, hPoint g (⇑(A h f)), hx, ← hPoint]
    change wignerInducedMap o boost hBoost ρ (g * h) (⇑f) x =
      wignerInducedMap o boost hBoost ρ g (wignerInducedMap o boost hBoost ρ h (⇑f)) x
    rw [wigner_induced_map_mul] <;> rfl
  let U (g : G) : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ :=
    { toFun := A g
      invFun := A g⁻¹
      left_inv := fun f => by rw [← hMul, inv_mul_cancel, hOne]
      right_inv := fun f => by rw [← hMul, mul_inv_cancel, hOne]
      map_add' := hAdd g
      map_smul' := hSmul g
      norm_map' := hNorm g }
  let W : G →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ) :=
    { toFun := U
      map_one' := LinearIsometryEquiv.ext hOne
      map_mul' := fun g h => LinearIsometryEquiv.ext (hMul g h) }
  exact ⟨W, hCoe⟩

end Coelestis.QuantumFieldTheory
