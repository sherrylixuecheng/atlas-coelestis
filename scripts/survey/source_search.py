"""Supplement GitHub language metadata with physical terms in indexed Lean source."""
import json
import time
from urllib.parse import urlencode
from sweep import OUT, api

TERMS = """Hohenberg Roothaan NavierStokes MaxwellEquations BlochTheorem HartreeFock
SchrodingerEquation IsingModel HookeLaw BornOppenheimer GibbsState
LagrangianMechanics CrystalStructure LorentzForce ReactionNetwork
Bravais SchrodingerOperator HarmonicOscillator FermiDirac Electromagnetism
HubbardModel BoltzmannConstant Phonon Superconductivity
PauliExclusion ChemicalPotential EinsteinFieldEquation HeisenbergModel
LennardJones Brillouin Thermodynamics CoulombPotential
Photoelectric KohnSham HydrogenAtom EntanglementEntropy CrystalLattice
Viscosity PhaseTransition WaveFunction SpinChain DeformationGradient
HiggsBoson Diffraction KirchhoffLaw BoseEinstein NuclearPhysics
Stoichiometry ChemicalReaction ElasticTensor DiracEquation
QuantumCircuit QuantumChannel QuantumGate QuantumAlgorithm QuantumErrorCorrection
QuantumFourier QuantumTeleportation StabilizerCode Qubit GroverAlgorithm""".split()


def main():
    folder = OUT / "code"
    folder.mkdir(parents=True, exist_ok=True)
    last = 0
    for term in TERMS:
        page = 1
        while True:
            path = folder / f"{term}-{page}.json"
            if path.exists():
                data = json.loads(path.read_text())
            else:
                time.sleep(max(0, last + 6.2 - time.monotonic()))
                last = time.monotonic()
                params = urlencode(dict(q=term+" extension:lean", per_page=100, page=page))
                response = api(["search/code?"+params])
                # Only public metadata, never code contents or private names.
                data = {"term": term, "reported": response["total_count"], "items": [
                    [item["repository"]["full_name"], item["html_url"]]
                    for item in response["items"] if item["repository"].get("private") is False]}
                path.write_text(json.dumps(data))
            if page*100 >= min(1000, data["reported"]):
                break
            page += 1
        print(term, data["reported"], flush=True)


if __name__ == "__main__":
    main()
