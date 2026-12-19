"""Regression tests for exact arithmetic and graph-orbit traversal."""

from fractions import Fraction
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_7lj_certificates import (  # noqa: E402
    candidate_energy, check_resultant, graph_cover, sturm_chain, variations,
)


class CertificateTest(unittest.TestCase):
    def test_energy_relation_rejects_wrong_constant(self):
        # t^10 = 2 implies 4(-1/t²)^10 = 1.
        shape = [-2] + [0] * 9 + [1]
        energy = [-1] + [0] * 9 + [4]
        check_resultant(shape, energy, lambda t: 1, lambda t: 1/t)
        energy[0] = -2
        with self.assertRaisesRegex(ValueError, "energy polynomial does not follow"):
            check_resultant(shape, energy, lambda t: 1, lambda t: 1/t)

    def test_sturm_isolation(self):
        chain = sturm_chain(list(map(Fraction, [-2, 0, 1])))
        self.assertEqual(variations(row[0] for row in chain), 1)
        self.assertEqual(variations(row[-1] for row in chain), 0)

    def test_orbits_cover_every_graph_on_three_vertices(self):
        self.assertEqual(graph_cover([0, 1, 3, 7], 3), 8)

    def test_missing_and_repeated_orbits_fail(self):
        with self.assertRaisesRegex(ValueError, "missing an orbit"):
            graph_cover([0, 1, 7], 3)
        with self.assertRaisesRegex(ValueError, "duplicate graph orbit"):
            graph_cover([0, 1, 2, 3, 7], 3)

    def test_candidate_requires_the_energy_derivative_identity(self):
        # A different degree-ten polynomial with one positive root in (0, 1)
        # still fails when it does not match the specified energy.
        data = {
            "shape_polynomial_coefficients_ascending": [-1] + [0] * 8 + [1, 1],
            "shape_root_interval": {
                "lower": {"numerator": "1", "denominator": "2"},
                "upper": {"numerator": "1", "denominator": "1"},
            },
        }
        with self.assertRaisesRegex(ValueError, "energy derivative"):
            candidate_energy(data)
