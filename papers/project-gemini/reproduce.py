"""Run checks or build the Project-Gemini papers in an isolated directory."""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
VOLUMES = (
    ("01-foundations", "build.py"),
    ("02-composite-neighbours", "second.py"),
    ("03-finite-test", "third.py"),
    ("04-threshold", "fourth.py"),
    ("05-sequences", "fifth.py"),
    ("06-parity", "sixth.py"),
    ("07-ranks", "seventh.py"),
    ("08-cancellation", "eighth.py"),
    ("09-moving-cutoff", "ninth.py"),
    ("10-parity-bounds", "tenth.py"),
    ("11-direct-bound", "eleven.py"),
    ("12-two-marks", "twelve.py"),
    ("13-three-marks", "thirteen.py"),
)


def sources(name):
    return ROOT / "research" / name


def build(volume, full):
    """Use the working layout expected by the original volume scripts."""
    name, script = VOLUMES[volume - 1]
    out = ROOT / "build" / name
    out.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        deps = work / "dependencies"
        deps.mkdir()
        for folder, _ in VOLUMES[:volume - 1]:
            for src in sources(folder).iterdir():
                if src.is_file():
                    copyfile(src, deps / src.name)
        for folder in [ROOT / "reports", ROOT / "reports" / "inputs"]:
            for src in folder.glob("*.pdf"):
                copyfile(src, deps / src.name)
        if volume == 2:
            (work / "first").mkdir()
            for src in sources(VOLUMES[0][0]).glob("*.tex"):
                copyfile(src, work / "first" / src.name)
        for src in sources(name).iterdir():
            if src.is_file():
                copyfile(src, work / src.name)
        args = [] if full or volume <= 4 else ["--skipchecks"]
        run([sys.executable, script, *args], cwd=work, check=True)
        if volume == 2:
            for _ in range(2):
                run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                     "wall-sketches.tex"], check=True, cwd=work)
        for suffix in (".pdf", ".zip"):
            for product in work.glob("*" + suffix):
                copyfile(product, out / product.name)
    print("Built", out, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions to run these checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", nargs="?", default="quick",
                        choices=["quick", "pdf", "full"],
                        help="Selected checks, PDF build, or build with all volume checks")
    parser.add_argument("--volume", choices=[str(i) for i in range(1, len(VOLUMES)+1)] + ["all"],
                        help="Volume for pdf or full (default 13)")
    args = parser.parse_args()
    if args.action == "quick":
        if args.volume:
            parser.error("The quick checks use volumes 9 through 13. Omit --volume.")
        run([sys.executable, "ninthmain_check.py", "--reuse"],
            cwd=sources("09-moving-cutoff"), check=True)
        for script in ("tenthguide_check.py", "tenthfixed_check.py", "tenthpair_check.py"):
            run([sys.executable, script], cwd=sources("10-parity-bounds"), check=True)
        for script in ("elevenmain_check.py", "ellpfour_check.py"):
            run([sys.executable, script], cwd=sources("11-direct-bound"), check=True)
        for script in ("twlev_check.py", "twpair_check.py"):
            run([sys.executable, script], cwd=sources("12-two-marks"), check=True)
        run([sys.executable, "thdual_check.py"], cwd=sources("13-three-marks"), check=True)
        return
    volumes = range(1, len(VOLUMES)+1) if args.volume == "all" else [int(args.volume or len(VOLUMES))]
    for volume in volumes:
        build(volume, args.action == "full")


if __name__ == "__main__":
    main()
