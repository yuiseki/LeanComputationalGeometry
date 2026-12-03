#!/usr/bin/env python3
"""Convert pinned Leaps witnesses and ask Lean's checker to decide them."""

from pathlib import Path
from fractions import Fraction
import subprocess

from convert_circle_packing_witness import extract_points_data, parse_points, to_lean


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "fixtures" / "leaps-in-bounds-a6ae5665" / "circle-in-circle"

CASES = [
    ("circle-in-circle-1-upper-1.yml", "circleInCircle1Upper", "1"),
    ("circle-in-circle-2-upper-2.yml", "circleInCircle2Upper", "2"),
    # The registered radius is 1 + sqrt(2); 5/2 is a rational upper bound.
    ("circle-in-circle-4-upper-1-sqrt2.yml", "circleInCircle4Upper", "5/2"),
]


def main() -> None:
    declarations = []
    for filename, name, radius in CASES:
        yaml = (FIXTURES / filename).read_text()
        points = parse_points(extract_points_data(yaml))
        declarations.append(to_lean(points, Fraction(radius), name))

    source = (
        "import LeanComputationalGeometry.Extremal.Packing.Certificate\n"
        "open ComputationalGeometry\n\n"
        + "\n".join(declarations)
    )
    output_dir = ROOT / ".lake" / "circle-packing-witness-check"
    output_dir.mkdir(parents=True, exist_ok=True)
    lean_file = output_dir / "ImportedWitnesses.lean"
    lean_file.write_text(source)
    subprocess.run(["lake", "env", "lean", str(lean_file)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
