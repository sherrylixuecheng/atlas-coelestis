import CoelestisStatements.ParticlePhysics.PartonBinSpectatorParent

/-! Two outgoing tags have the same struck bin and different spectators.
The corresponding coefficients of the initial superposition give distinct
current amplitudes. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

private noncomputable def binTestAmplitude (g : Bool → Bool) : ℂ :=
  if g true then Complex.I else 2

private def binTestVertex (_ : Bool) : ℂ := 3

example :
    partonBinTaggedCurrent (fun _ => 2) binTestAmplitude binTestVertex false id = 6 * Complex.I ∧
    partonBinTaggedCurrent (fun _ => 2) binTestAmplitude binTestVertex false (fun _ => false) = 12 := by
  constructor <;> rw [parton_bin_tagged_current_eq] <;>
    norm_num [binTestAmplitude, binTestVertex] <;> ring

end Coelestis.ParticlePhysics
