"""Keep editorial orbit links aligned with the pinned Lean files."""
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]


class OrbitSources(unittest.TestCase):
    def test_companion_anchors(self):
        sky = json.loads((ROOT / "site/sky.json").read_text())
        props = {p["id"]: p for t in sky["theories"] for p in t.get("propositions", [])}
        js = (ROOT / "site/js/orbit-data.js").read_text().split("const companions={")[1].split("};")[0]
        expected = {
            "AN-02.1": ["solubilityOneOne_at_zero"],
            "AN-02.2": ["solubilityOneOne_strictAntiOn", "solubilityOneOne_pos",
                        "solubilityOneOne_product", "residualFraction_lt_one",
                        "solubilityOneOne_pos", "solubilityOneOne_strictAntiOn"],
            "DF-05.4": ["lieb_hubD_asymmetric_benchmark", "existsUnique_dimerRoot"],
        }
        groups = re.split(r"'([A-Z]+-\d+\.\d+)':\[", js)
        self.assertEqual(set(groups[1::2]), set(expected))
        for key, body in zip(groups[1::2], groups[2::2]):
            prop = props[key]
            relative = prop["url"].split("/blob/")[1].split("/", 1)[1].split("#")[0]
            lines = (ROOT / "vendor" / prop["source"].split(":")[0] / relative).read_text().splitlines()
            anchors = re.findall(r"\[(\d+),'", body)
            names = [re.search(r"theorem (\w+)", lines[int(n)-1])[1] for n in anchors]
            self.assertEqual(names, expected[key], key)
