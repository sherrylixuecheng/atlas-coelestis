import sys
import unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"scripts/survey"))
from sweep import split
from screen import domains, screen


class GitHubSweepTests(unittest.TestCase):
    def test_time_split(self):
        for n in range(2,100):
            parts = split(0,n-1)
            self.assertEqual([i for a,b in parts for i in range(a,b+1)],list(range(n)))

    def test_quantum_computation_is_physics(self):
        for term in ["quantum computing","quantum circuits","quantum error correction",
                     "quantum algorithm","quantum information","qubits"]:
            hits,noise = screen("lab/project",term)
            self.assertIn("quantum computing",hits)
            self.assertFalse(noise)
            self.assertEqual(domains(hits),["物理"])

    def test_cross_discipline(self):
        hits,_ = screen("lab/project","quantum chemistry of solid state materials")
        self.assertEqual(domains(hits),["化学","物理","材料科学"])
        self.assertFalse(screen("lab/project","abstract lattices and group theory")[0])
        self.assertTrue(screen("lab/project","post-quantum cryptography")[1])
