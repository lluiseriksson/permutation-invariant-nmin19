"""Static AST audit enforcing AST=(0, 0, 0) on scripts/verify_zero_float.py.

Checks:
  1. Zero float/complex literals anywhere in the AST.
  2. Zero calls to float(), complex(), round(), or float-returning math.*
     functions (sqrt, log, exp, sin, cos, pow, fabs, floor, ceil).
  3. Zero imports of floating-point / third-party numerical packages
     (numpy, scipy, sympy, mpmath, cvxpy, decimal, cmath, statistics).
"""

from __future__ import annotations

import ast
from pathlib import Path

FORBIDDEN_CALLS = {
    "float",
    "complex",
    "round",
    "sqrt",
    "log",
    "exp",
    "sin",
    "cos",
    "pow",
    "fabs",
    "floor",
    "ceil",
    "getattr",
    "eval",
    "exec",
    "__import__",
}
FORBIDDEN_IMPORTS = {
    "numpy",
    "scipy",
    "sympy",
    "mpmath",
    "cvxpy",
    "decimal",
    "cmath",
    "statistics",
}


def audit_file(path: Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_literals = 0
    float_calls = 0
    float_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    float_imports += 1

    return (float_literals, float_calls, float_imports)


def main() -> None:
    target = Path(__file__).resolve().parent / "verify_zero_float.py"
    triple = audit_file(target)
    print(f"AST audit of {target.name}: {triple}")
    assert triple == (0, 0, 0), f"Expected AST=(0,0,0), got {triple}"
    print("AST=(0, 0, 0) CONFIRMED!")


if __name__ == "__main__":
    main()
