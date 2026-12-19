"""
IP-Boundary & Kernel-Hygiene Guard for the Public `primorial-lean` Repository
=============================================================================

Programmatically verifies that:
1. ZERO held-back Enterprise (`Bucket B`), confidential hardware/register/BOM, compiler,
   patent, or unpublished manuscript identifiers exist anywhere in `primorial-lean`.
2. ZERO `sorry`, `admit`, user `axiom`, or `native_decide` (`Lean.ofReduceBool`) tokens
   appear in any uncommented Lean 4 source file.
3. ZERO hardware CAD/Gerber artifacts or confidential business/patent files exist in the tree.
"""

from __future__ import annotations

from pathlib import Path
import re
import unittest


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = REPO_ROOT / "PrimorialLean"

# Held-back identifiers belonging strictly to private repositories (`primorial-lean-enterprise`,
# `surfaceos-enterprise`, `primorial-forge`, `primorial-vault`)
FORBIDDEN_IDENTIFIERS = (
    # SurfaceOS-Enterprise Bucket-B software classes & benchmarks
    "NotayFlexibleCG",
    "solve_caret_f1_certified_neural",
    "benchmark_full_w4a4g4_nonlinear_mlp_training",
    "ArtinBraidHolonomyRegister",
    "benchmark_non_abelian_braid_ssm",
    "AharonovBohmHomotopySearchEngine",
    "benchmark_multinode_ep16_alltoall_kerr_router",
    "benchmark_discrete_token_tree_ab_mcts",
    "benchmark_homeostatic_spectroscopic_model_editing",
    "benchmark_port_sigma_multiagent_quarantine",
    "SpatiotemporalTimeMirrorEngine",
    "ExceptionalPointPuiseuxHead",
    "MurrayAngiogenesisNetwork",
    "HopfionGaussLinkingRegister3D",
    "VolumetricDtNWorldTokenizer3D",
    "TrainedDtN3DWorldPredictor",
    "benchmark_cryogenic_josephson_qutrit_bus_and_108_jja",
    "CrownSurface",
    # Held-back hardware, BOM, compiler & enterprise repository identifiers
    "Device 9",
    "device9",
    "Device9",
    "Device 10",
    "device10",
    "Device10",
    "Device 11",
    "UMA-169",
    "UMA169",
    "UMA-4096",
    "AD5292",
    "SMV1255",
    "DAC8568",
    "Howland",
    "WaveIR",
    "GPPC-300K",
    "GPPC300K",
    "CrownOS",
    "Primorial-Forge",
    "primorial-forge",
    "surfaceos_pro",
    "SurfaceOS-Enterprise",
    "surfaceos-enterprise",
    "primorial-vault",
    "64/223,213",
    # Held-back Frontier (Comms. X-XV / Horizon II) & CGE Lean theorem identifiers
    "frobeniusClosureMatrix",
    "foundation_of_closure_frobenius_invariants",
    "observer_baffle_second_law",
    "murrayVesselPower",
    "murray_single_vessel_global_minimum",
    "murray_branching_cube_law",
    "temporal_bogoliubov",
    "discrete_3d_stokes",
    "caves_phase_preserving",
    "carnotCOP",
    "device10_cryogenic_carnot",
    "log_prime_four_wave_mixing",
    "PrimorialEnterprise",
    "PrimorialLeanEnterprise",
)

TEXT_EXTENSIONS = {
    ".lean",
    ".md",
    ".toml",
    ".cff",
    ".yml",
    ".yaml",
    ".json",
}

FORBIDDEN_FILE_EXTENSIONS = (
    ".kicad_pcb",
    ".gbr",
    ".drl",
    ".stl",
    ".scad",
    ".dxf",
)

FORBIDDEN_LEAN_CODE_TOKENS = re.compile(
    r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b"
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip nested `/- ... -/` block comments, `-- ...` line comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_string = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


class TestPublicLeanIPBoundaryGuard(unittest.TestCase):
    def test_no_proprietary_or_held_back_identifiers_in_public_repo(self) -> None:
        scanned = 0
        for path in REPO_ROOT.rglob("*"):
            if any(part in {".git", ".lake", "build", "tests", "__pycache__"} for part in path.parts):
                continue
            if path.is_file() and path.suffix.lower() in TEXT_EXTENSIONS:
                scanned += 1
                content = path.read_text(encoding="utf-8")
                for ident in FORBIDDEN_IDENTIFIERS:
                    self.assertNotIn(
                        ident,
                        content,
                        msg=f"Held-back identifier '{ident}' leaked into public file {path}!",
                    )
        self.assertGreaterEqual(scanned, 10)

    def test_zero_sorry_axiom_or_native_decide_in_lean_sources(self) -> None:
        lean_files = [REPO_ROOT / "PrimorialLean.lean", *LEAN_ROOT.rglob("*.lean")]
        self.assertGreaterEqual(len(lean_files), 7)
        for path in lean_files:
            code_only = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
            match = FORBIDDEN_LEAN_CODE_TOKENS.search(code_only)
            self.assertIsNone(
                match,
                msg=f"Forbidden token '{match.group(0) if match else ''}' found in {path}!",
            )

    def test_no_hardware_cad_or_patent_files_in_public_repo(self) -> None:
        for path in REPO_ROOT.rglob("*"):
            if any(part in {".git", ".lake", "tests"} for part in path.parts):
                continue
            if path.is_file():
                self.assertNotIn(
                    path.suffix.lower(),
                    FORBIDDEN_FILE_EXTENSIONS,
                    msg=f"Hardware CAD/Gerber artifact '{path}' must not be in public primorial-lean!",
                )
                lower_name = path.name.lower()
                self.assertNotIn("patent", lower_name)
                self.assertNotIn("crm_", lower_name)
                self.assertNotIn("nda", lower_name)


if __name__ == "__main__":
    unittest.main()
