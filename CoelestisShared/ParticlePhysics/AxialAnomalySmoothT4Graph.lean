import CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space

/-!
# The full smooth magnetic four-torus graph

Catalogue id: PP-63, related parent PP-10. Written by GPT-6.2 Sol medium.

These shared definitions encode jointly smooth spinor fields with the Landau-gauge
translations on each planar cell and the graph of a differential expression on this
domain, using the established product cell measure. The differential expression is a
parameter so both trees can instantiate the same graph definition with their Dirac
operator. For an arbitrary expression the graph records the pairs for which both
fields are square integrable over the cell.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.ParticlePhysics

noncomputable section

/-- A four-component field on two real coordinate planes. -/
abbrev MagneticT4Field := (Fin 2 × ℝ × ℝ) × (Fin 2 × ℝ × ℝ) → ℂ

/-- Jointly smooth fields with the magnetic translation conditions on both planes. -/
structure SmoothTwistedField4 (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ) (f : MagneticT4Field) : Prop where
  smooth (i j : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f ((i, p.1), (j, p.2)))
  periodicFirst (i j : Fin 2) (p q : ℝ × ℝ) :
    f ((i, p.1, p.2 + L₁), (j, q)) = f ((i, p), (j, q))
  twistedFirst (i j : Fin 2) (p q : ℝ × ℝ) :
    f ((i, p.1 + L₀, p.2), (j, q)) =
      Complex.exp ((↑(K₁ * L₀ * p.2) : ℂ) * Complex.I) * f ((i, p), (j, q))
  periodicSecond (i j : Fin 2) (p q : ℝ × ℝ) :
    f ((i, p), (j, q.1, q.2 + L₃)) = f ((i, p), (j, q))
  twistedSecond (i j : Fin 2) (p q : ℝ × ℝ) :
    f ((i, p), (j, q.1 + L₂, q.2)) =
      Complex.exp ((↑(K₂ * L₂ * q.2) : ℂ) * Complex.I) * f ((i, p), (j, q))

/-- Each spinor component is interpreted as a square-integrable equivalence class. -/
def restrictT4Field {L₀ L₁ L₂ L₃ : ℝ} (f : MagneticT4Field)
    (hf : ∀ i j : Fin 2, MemLp (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f ((i, p.1), (j, p.2))) 2
      ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) :
    CellL2Four L₀ L₁ L₂ L₃ :=
  WithLp.toLp 2 fun ij => (hf ij.1 ij.2).toLp _

/-- The smooth magnetic-torus graph of an expression on the cell (L^2) space. -/
def smoothTwistedT4Graph (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ) (D : MagneticT4Field → MagneticT4Field) :
    Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃) :=
  {xy | ∃ (f : MagneticT4Field), SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f ∧
    ∃ (hf : ∀ i j : Fin 2, MemLp (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f ((i, p.1), (j, p.2))) 2
        ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)))
      (hDf : ∀ i j : Fin 2, MemLp (fun p : (ℝ × ℝ) × (ℝ × ℝ) => D f ((i, p.1), (j, p.2))) 2
        ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))),
      xy = (restrictT4Field f hf, restrictT4Field (D f) hDf)}

end

end Coelestis.ParticlePhysics
