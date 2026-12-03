#!/usr/bin/env python3
"""Convert rational Leaps in Bounds point witnesses to Lean checker input."""

from fractions import Fraction
from math import lcm
from pathlib import Path
import argparse
import re


def parse_points(text: str) -> list[tuple[Fraction, Fraction]]:
    points = []
    for line_no, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        fields = [field.strip() for field in line.split(",")]
        if len(fields) != 2:
            raise ValueError(f"line {line_no}: expected two comma-separated coordinates")
        try:
            points.append((Fraction(fields[0]), Fraction(fields[1])))
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"line {line_no}: coordinates must be rational numbers") from exc
    return points


def extract_points_data(text: str) -> str:
    """Accept either raw points data or an inline Leaps YAML points witness."""
    if "witness:" not in text:
        return text
    if not re.search(r"(?m)^\s*format:\s*points\s*$", text):
        raise ValueError("YAML witness must use format: points")
    match = re.search(r"(?m)^\s*data:\s*\|\s*$", text)
    if not match:
        raise ValueError("YAML witness must contain inline data: |")
    body = text[match.end():]
    lines = []
    for line in body.splitlines():
        if line.strip() and not line[0].isspace():
            break
        lines.append(line.strip())
    return "\n".join(lines)


def to_lean(points: list[tuple[Fraction, Fraction]], radius: Fraction,
            name: str = "importedCirclePackingCertificate") -> str:
    if radius < 1:
        raise ValueError("container radius must be at least 1")
    den = lcm(radius.denominator, *(q.denominator for p in points for q in p))
    radius_num = radius.numerator * (den // radius.denominator)
    coords = [tuple(q.numerator * (den // q.denominator) for q in p) for p in points]
    rows = ", ".join(f"({x}, {y})" for x, y in coords)
    return (f"def {name} : CirclePackingCertificate where\n"
            f"  n := {len(points)}\n  declaredN := {len(points)}\n"
            f"  denominator := {den}\n  radiusNumerator := {radius_num}\n"
            f"  centers := ![{rows}]\n\n"
            f"example : checkCirclePacking {name} = true := by decide\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path, help="points text or inline Leaps points YAML")
    parser.add_argument("--radius", required=True, help="rational container radius, e.g. 5/2")
    parser.add_argument("--name", default="importedCirclePackingCertificate")
    args = parser.parse_args()
    try:
        data = extract_points_data(args.witness.read_text())
        print(to_lean(parse_points(data), Fraction(args.radius), args.name), end="")
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
