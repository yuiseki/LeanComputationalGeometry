"""Small regression checks for rational witness conversion."""

import unittest
from fractions import Fraction
from pathlib import Path

from convert_circle_packing_witness import extract_points_data, parse_points, to_lean


class ConverterTests(unittest.TestCase):
    def test_leaps_rational_square_witness(self):
        points = parse_points("-1, -1\n1, -1\n-1, 1\n1, 1\n")
        output = to_lean(points, Fraction(5, 2))
        self.assertIn("denominator := 2", output)
        self.assertIn("radiusNumerator := 5", output)
        self.assertIn("centers := ![(-2, -2), (2, -2), (-2, 2), (2, 2)]", output)
        self.assertIn("checkCirclePacking importedCirclePackingCertificate = true", output)

    def test_extracts_inline_leaps_points_yaml(self):
        yaml = """constant: circle-in-circle-4
bound: upper
value: '1+\\sqrt{2}'
witness:
  format: points
  data: |
    -1, -1
    1, -1
    -1, 1
    1, 1
submitted_by: test
"""
        data = extract_points_data(yaml)
        self.assertEqual(len(parse_points(data)), 4)
        self.assertIn("-1, -1", data)

    def test_registered_rational_upper_witnesses(self):
        cases = [
            ("circle-in-circle-1-upper-1.yml", Fraction(1),
             "circleInCircle1Upper", "centers := ![(0, 0)]"),
            ("circle-in-circle-2-upper-2.yml", Fraction(2),
             "circleInCircle2Upper", "centers := ![(-1, 0), (1, 0)]"),
            ("circle-in-circle-4-upper-1-sqrt2.yml", Fraction(5, 2),
             "circleInCircle4Upper", "centers := ![(-2, -2), (2, -2), (-2, 2), (2, 2)]"),
        ]
        fixture_dir = (Path(__file__).resolve().parents[1] / "tests" / "fixtures" /
                       "leaps-in-bounds-a6ae5665" / "circle-in-circle")
        for filename, radius, name, expected in cases:
            with self.subTest(name=name):
                yaml = (fixture_dir / filename).read_text()
                points = parse_points(extract_points_data(yaml))
                output = to_lean(points, radius, name)
                self.assertIn(expected, output)
                self.assertIn(f"checkCirclePacking {name} = true", output)

    def test_rejects_radical_coordinate_and_bad_radius(self):
        with self.assertRaises(ValueError):
            parse_points("sqrt(2), 0\n")
        with self.assertRaises(ValueError):
            to_lean([(Fraction(0), Fraction(0))], Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
