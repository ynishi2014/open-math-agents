"""Generate a kernel-checked, publicly importable theorem for each thousand inputs."""

import json
from pathlib import Path
import re
import shutil


ROOT = Path(__file__).resolve().parent
SECTION = re.compile(r"A066023Section(\d+)To(\d+)")
ENDPOINTS = range(1000, 50001, 1000)


def make_replay_plan(stage: Path, legacy: Path, modules: list[str]) -> tuple[list[str], dict[str, list[str]]]:
    """Write the proof commands and return the exact legacy dependencies of each block."""
    stage.mkdir(parents=True, exist_ok=True)
    legacy = legacy.resolve()
    shutil.copyfile(ROOT / "proofs" / "A066023Replay.lean", stage / "A066023Replay.lean")
    available = set(modules)
    sections = {end: [] for end in ENDPOINTS}
    for name in modules:
        if match := SECTION.fullmatch(name):
            first, last = map(int, match.groups())
            block_end = ((last + 999) // 1000) * 1000
            if block_end not in sections or not max(2, block_end - 999) <= first <= last:
                raise ValueError(f"Section outside its proof block: {name}")
            sections[block_end].append((first, last, name))

    dependencies = {}
    for end in ENDPOINTS:
        name = f"A066023ReplayBlock{end}"
        expected = max(2, end - 999)
        inputs = []
        for first, last, section in sorted(sections[end]):
            if first != expected:
                raise ValueError(f"{name} lacks continuous coverage at {expected}: {section}")
            inputs.append(section)
            expected = last + 1
        if expected != end + 1:
            raise ValueError(f"{name} lacks sections through {end}")
        intervals = [f"A066023Interval{i}" for i in range(end - 900, end + 1, 100)]
        summaries = [*intervals, f"A066023Block{end}"]
        if missing := set(summaries) - available:
            raise ValueError(f"{name} lacks checked modules: {sorted(missing)}")
        inputs.extend(summaries)
        dependencies[name] = inputs
        manifest = stage / f"{name}.inputs"
        manifest.write_text("".join(f"{legacy / (dep + '.olean')}\n" for dep in inputs))
        (stage / f"{name}.lean").write_text(
            "module\npublic import Mathlib\nimport all A066023MultiFinite\n"
            "import all A066023Pratt\nimport all A066023Finite\n"
            "import A066023Replay\nset_option maxRecDepth 100000\n"
            "set_option maxHeartbeats 0\n"
            f"replay_a066023_gap A066023.Block{end}.gap from "
            f"{json.dumps(str(manifest.resolve()), ensure_ascii=False)}\n"
        )

    final = "A066023Through50000"
    lines = [
        "module", "public import OMAStatements.S_oeis_a066023", "import A066023Minimum",
        *(f"import {name}" for name in dependencies),
        "namespace A066023",
        "public theorem cube_through_50000 {n : ℕ} (hn : 1 < n) (hN : n ≤ 50000) :",
        "    OMA.S_oeis_a066023.a n = n^3 := by",
        "  apply cube_of_gap hn",
        "  intro m lo hi",
    ]
    for end in range(1000, 50000, 1000):
        lines.extend([f"  by_cases h : n ≤ {end}",
                      f"  · exact A066023ReplayBlock{end}.gap (by omega) h lo hi"])
    lines.extend(["  exact A066023ReplayBlock50000.gap (by omega) hN lo hi", "end A066023"])
    (stage / f"{final}.lean").write_text("\n".join(lines) + "\n")
    return ["A066023Replay", *dependencies, final], dependencies
