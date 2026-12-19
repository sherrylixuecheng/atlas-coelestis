import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from kg_structure import analyze


class StructureTests(unittest.TestCase):
    def test_path_and_isolate(self):
        sky = {'theories': [{'id': 'a', 'dir': 1, 'depends': ['b']},
                            {'id': 'b', 'dir': 1, 'depends': ['c']},
                            {'id': 'c', 'dir': 2}, {'id': 'd', 'dir': 2}]}
        r = analyze(sky)
        self.assertEqual((r['nodes'], r['edges_undirected'], r['isolates']), (4, 2, 1))
        self.assertAlmostEqual(r['metrics']['b']['betweenness'], 1/3)
        self.assertEqual(r['metrics']['a']['dependency_depth'], 2)
        self.assertEqual(r['metrics']['b']['core'], 1)
        self.assertEqual(r['metrics']['d']['core'], 0)
        self.assertAlmostEqual(sum(x['pagerank'] for x in r['metrics'].values()), 1)
        self.assertEqual(r, analyze(sky))

    def test_cycles_and_empty(self):
        r = analyze({'theories': [{'id': 'a', 'dir': 1, 'depends': ['b']},
                                  {'id': 'b', 'dir': 1, 'depends': ['a']},
                                  {'id': 'c', 'dir': 1, 'depends': ['a']}]})
        self.assertEqual(r['hierarchy']['unresolved'], ['a', 'b', 'c'])
        self.assertIsNone(r['direction_assortativity'])
        self.assertEqual(analyze({'theories': []})['nodes'], 0)

if __name__ == '__main__': unittest.main()
