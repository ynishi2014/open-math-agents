"""Prepare the shared Lean modules for the memory-bounded A066023 aggregate."""

from pathlib import Path


ROOT = Path(__file__).resolve().parent
FOUNDATION = {
    "OMAStatements.S_oeis_a066023": "open-math-agents/statements/oeis-a066023.lean",
    "OMAReductions.R_oeis_a066023_R1": "open-math-agents/reductions/oeis-a066023.R1.lean",
    "A066023Branches": "A066023Branches.lean",
    "A066023Totient": "A066023Totient.lean",
    "A066023Finite": "A066023Finite.lean",
    "A066023Pratt": "proofs/A066023Pratt.lean",
    "A066023MultiFinite": "proofs/A066023MultiFinite.lean",
    "A066023Minimum": "A066023Minimum.lean",
}


def prepare_foundation(stage: Path) -> list[str]:
    """Write modern modules in dependency order, keeping their Lean definitions."""
    # These three helpers occur in the bodies of exported computations that
    # downstream certificates evaluate by kernel reduction.
    exposed_helpers = {
        "A066023Finite": ("node", "oneTest"),
        "A066023MultiFinite": ("entry",),
    }
    for module, source_path in FOUNDATION.items():
        source = (ROOT / source_path).read_text()
        header, separator, body = source.partition("\n\n")
        imports = header.splitlines()
        if not separator or not imports or any(not line.startswith("import ") for line in imports):
            raise ValueError(f"Expected a leading import block in {source_path}")
        for name in exposed_helpers.get(module, ()):
            body = body.replace(f"\nprivate def {name} ", f"\ndef {name} ", 1)
        public_imports = "\n".join(f"public {line}" for line in imports)
        target = stage / (module.replace(".", "/") + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(f"module\n{public_imports}\n\n@[expose] public section\n\n{body}")
    return list(FOUNDATION)
