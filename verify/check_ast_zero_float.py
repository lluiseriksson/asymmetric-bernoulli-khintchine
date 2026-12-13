#!/usr/bin/env python3
"""AST zero-float audit: verifies (float_literals, float_calls, float_imports) == (0, 0, 0)."""
import ast
import sys

BANNED_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
BANNED_CALLS = {"float"}

def audit_file(path: str) -> tuple[int, int, int]:
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in BANNED_CALLS:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_MODULES:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BANNED_MODULES:
                float_imports += 1
    return (float_lits, float_calls, float_imports)

if __name__ == "__main__":
    target = sys.argv[1] if len(sys.argv) > 1 else "verify/verify_zero_float.py"
    counts = audit_file(target)
    print(f"AST_ZERO_FLOAT_AUDIT {target}: {counts}")
    if counts != (0, 0, 0):
        sys.exit(1)
