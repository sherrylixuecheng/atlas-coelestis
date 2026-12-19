"""Editorial premise links must resolve independently of the proof snapshot."""
import json
from pathlib import Path
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]


class PremisesTest(unittest.TestCase):
    def test_editorial_links(self):
        text = (ROOT / 'site/js/kg-premises.js').read_text()
        rows = json.loads(text.split('window.KG.premises = ', 1)[1].strip().removesuffix(';'))
        live = {p['id'] for f in (ROOT / 'catalog').glob('[0-9]*.toml')
                for theory in tomllib.loads(f.read_text())['theory']
                for p in theory.get('propositions', []) if not p.get('retired')}
        seen = set()
        for row in rows:
            self.assertIn(row['kind'], {'discharged_by', 'requires_bridge', 'witness',
                          'physical_assumption', 'open_obligation', 'incompatible', 'restricted'})
            self.assertTrue(row['zh'].strip() and row['en'].strip() and row['targets'])
            if row['kind'] in {'discharged_by', 'witness', 'incompatible', 'restricted'}:
                self.assertTrue(row['evidence'])
            self.assertFalse(set(row['targets']) & set(row['evidence']))
            for key in row['targets'] + row['evidence']:
                self.assertIn(key, live)
            for key in row['targets']:
                signature = (key, row['kind'], tuple(row['evidence']), row['en'])
                self.assertNotIn(signature, seen)
                seen.add(signature)
        self.assertTrue(seen)


if __name__ == '__main__':
    unittest.main()
