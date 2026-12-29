import Coelestis.QuantumFieldTheory.WignerSectionEquivalence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# QF-02 · Independence of the Wigner section on L²

A pointwise complex linear isometric equivalence with jointly
measurable action and inverse defines a complex linear isometric
equivalence on square-integrable sections. Apply this construction
to a change of Wigner section. For a measure-preserving orbit action,
the pointwise intertwining identity then gives unitary equivalence
of the two homogeneous induced representations on the same L² space.

The invariant measure, measurable fiber actions, and realizations of
the induced maps are hypotheses. The result does not classify little
groups or prove continuity of a specific induced representation.
For the setting see Wigner, Annals of Mathematics 40 (1939), 149–204.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- A jointly measurable fiber isometry with a jointly measurable
inverse acts on the corresponding L² space. -/
theorem wigner_lp_fiber_equivalence (μ : Measure X) (F : X → V ≃ₗᵢ[ℂ] V)
    (hF : Measurable (fun z : X × V => F z.1 z.2))
    (hInv : Measurable (fun z : X × V => (F z.1).symm z.2)) :
    ∃ U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ, ∀ f : Lp V 2 μ,
      ⇑(U f) =ᵐ[μ] fun x => F x (f x) := by
  have hMem (E : X → V ≃ₗᵢ[ℂ] V)
      (hE : Measurable (fun z : X × V => E z.1 z.2)) (f : Lp V 2 μ) :
      MemLp (fun x => E x (f x)) 2 μ := by
    have hMeas := hE.comp_aemeasurable (measurable_id.aemeasurable.prodMk
      (Lp.aestronglyMeasurable f).aemeasurable)
    exact (Lp.memLp f).congr_norm hMeas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [LinearIsometryEquiv.norm_map])
  let A (E : X → V ≃ₗᵢ[ℂ] V) (hE : Measurable (fun z : X × V => E z.1 z.2)) (f : Lp V 2 μ) :=
    (hMem E hE f).toLp (fun x => E x (f x))
  have hCoe (E : X → V ≃ₗᵢ[ℂ] V) (hE : Measurable (fun z : X × V => E z.1 z.2)) (f : Lp V 2 μ) :
      ⇑(A E hE f) =ᵐ[μ] fun x => E x (f x) := (hMem E hE f).coeFn_toLp
  have hNorm (f : Lp V 2 μ) : ‖A F hF f‖ = ‖f‖ := by
    change ‖(hMem F hF f).toLp (fun x => F x (f x))‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def f]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (hMem F hF f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (ae_of_all _ fun x => by rw [LinearIsometryEquiv.norm_map]))
  have hAdd (f g : Lp V 2 μ) : A F hF (f + g) = A F hF f + A F hF g := by
    apply Lp.ext
    filter_upwards [hCoe F hF (f + g), hCoe F hF f, hCoe F hF g, Lp.coeFn_add f g,
      Lp.coeFn_add (A F hF f) (A F hF g)] with x hfg hf hg hInput hOutput
    rw [hfg, hOutput, Pi.add_apply, hf, hg, hInput, Pi.add_apply, map_add]
  have hSmul (c : ℂ) (f : Lp V 2 μ) : A F hF (c • f) = c • A F hF f := by
    apply Lp.ext
    filter_upwards [hCoe F hF (c • f), hCoe F hF f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (A F hF f)] with x hcf hf hInput hOutput
    rw [hcf, hOutput, Pi.smul_apply, hf, hInput, Pi.smul_apply, map_smul]
  let B := A (fun x => (F x).symm) hInv
  have hLeft (f : Lp V 2 μ) : B (A F hF f) = f := by
    apply Lp.ext
    filter_upwards [hCoe (fun x => (F x).symm) hInv (A F hF f), hCoe F hF f] with x hBack hFor
    change B (A F hF f) x = f x
    rw [hBack, hFor, LinearIsometryEquiv.symm_apply_apply]
  have hRight (f : Lp V 2 μ) : A F hF (B f) = f := by
    apply Lp.ext
    filter_upwards [hCoe F hF (B f), hCoe (fun x => (F x).symm) hInv f] with x hFor hBack
    change A F hF (B f) x = f x
    rw [hFor, hBack, LinearIsometryEquiv.apply_symm_apply]
  let U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ :=
    { toFun := A F hF
      invFun := B
      left_inv := hLeft
      right_inv := hRight
      map_add' := hAdd
      map_smul' := hSmul
      norm_map' := hNorm }
  exact ⟨U, hCoe F hF⟩

/-- A measurable change of orbit section intertwines the induced
homogeneous actions on L². -/
theorem wigner_section_lp_equivalence {G : Type*} [Group G] [MulAction G X]
    (μ : Measure X) (o : X) (s t : X → G)
    (hs : ∀ x, s x • o = x) (ht : ∀ x, t x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (Ws Wt : G →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hS : ∀ g (f : Lp V 2 μ), ⇑(Ws g f) =ᵐ[μ] wignerInducedMap o s hs ρ g (⇑f))
    (hT : ∀ g (f : Lp V 2 μ), ⇑(Wt g f) =ᵐ[μ] wignerInducedMap o t ht ρ g (⇑f))
    (hChange : Measurable (fun z : X × V => ρ (wignerSectionChange o s t hs ht z.1) z.2))
    (hChangeInv : Measurable (fun z : X × V => (ρ (wignerSectionChange o s t hs ht z.1)).symm z.2)) :
    ∃ U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ,
      (∀ f : Lp V 2 μ, ⇑(U f) =ᵐ[μ] fun x => ρ (wignerSectionChange o s t hs ht x) (f x)) ∧
      ∀ g (f : Lp V 2 μ), U (Ws g f) = Wt g (U f) := by
  let F (x : X) := ρ (wignerSectionChange o s t hs ht x)
  obtain ⟨U, hU⟩ := wigner_lp_fiber_equivalence μ F hChange hChangeInv
  refine ⟨U, hU, ?_⟩
  intro g f
  apply Lp.ext
  have hPull := (hPreserve g⁻¹).quasiMeasurePreserving.ae_eq_comp (hU f)
  filter_upwards [hU (Ws g f), hS g f, hT g (U f), hPull] with x hLeft hSx hTx hFx
  rw [hLeft, hSx, hTx]
  refine (wigner_section_change_intertwines o s t hs ht ρ g (⇑f) x).trans ?_
  change (ρ (wignerOrbitCocycle o t ht g (g⁻¹ • x))) (F (g⁻¹ • x) (f (g⁻¹ • x))) =
    (ρ (wignerOrbitCocycle o t ht g (g⁻¹ • x))) (U f (g⁻¹ • x))
  change U f (g⁻¹ • x) = F (g⁻¹ • x) (f (g⁻¹ • x)) at hFx
  rw [hFx]

end Coelestis.QuantumFieldTheory
