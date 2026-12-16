"""Public replay of the finite checks. No network or writes in the package."""
import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
HEADER = (
    "# A006617. Six avoiding matrices for n = 12 through 17.\n"
    "# n N weight W gives the row count N and the number W of ones.\n"
    "# columns lists N+1 labels. Each following line is a row label and its bits.\n"
    "# No two rows share three ones. These witnesses give lower bounds only.\n\n"
).encode("ascii")


def require(ok, label):
    if not ok:
        raise SystemExit("FAIL: " + label)


def inventory():
    expected = {}
    for line in (ROOT / "checks.sha256").read_text("ascii").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in expected, "duplicate entry " + name)
        expected[name] = digest
    actual = {}
    for f in ROOT.rglob("*"):
        name = f.relative_to(ROOT).as_posix()
        if name == "checks.sha256" or name.split("/")[0] == ".git":
            continue
        require(not f.is_symlink(), "symlink " + name)
        if not f.is_dir():
            require(f.is_file(), name)
            actual[name] = hashlib.sha256(f.read_bytes()).hexdigest()
    require(actual == expected, "inventory or digest mismatch: " + repr(sorted(
        k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k))))
    print("PASS: file inventory and SHA-256", flush=True)


def tables():
    spec = importlib.util.spec_from_file_location("producer", ROOT / "src/check.py")
    source = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(source)
    rows = source.table(source.HISTORY + tuple(w + 1 for w in source.WEIGHTS))
    parts = []
    for n, weight in enumerate(source.WEIGHTS, 12):
        matrix = source.cyclic() if n == 17 else source.grid(n)
        parts.append(source.block(n, weight, *matrix))
    return (rows + "\n").encode("ascii"), HEADER + "".join(parts)[1:].encode("ascii") + b"\n"


def replay(work):
    b = (ROOT / "data/b006617.txt").read_bytes()
    a = (ROOT / "data/a006617.txt").read_bytes()
    require((b, a) == tables(), "regenerated term table or matrices")
    prefix = b"".join(b.splitlines(keepends=True)[:10]) + b"\n"
    candidate = b + a[len(HEADER):-1]
    require(len(candidate) == 2137 and len(prefix) == 52, "historical framing")

    def put(name, data):
        target = work / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    def call(name):
        return subprocess.run([sys.executable, "-I", "-B", name], cwd=work,
                              check=True, stdout=subprocess.PIPE).stdout

    # Original scripts expect the historical input paths, then the final table.
    put("data/b006617.txt", prefix)
    put("outputs/post/history/b006617.txt", prefix)
    put("outputs/candidate/candidate.txt", candidate)
    for name in ("src/check.py", "check/test_check.py", "check/test_review.py",
                 "formal/compare.py", "formal/Witness.lean", "paper/A006617_v2.tex"):
        put(name, (ROOT / name).read_bytes())
    for name in ("result", "exit"):
        put("runs/official/" + name, (ROOT / "run" / name).read_bytes())
    put("runs/official/stderr", b"")  # Recorded empty stream.
    put("outputs/post/check.py", (ROOT / "check/readback.py").read_bytes())
    put("outputs/paper2/verify.py", (ROOT / "check/paper.py").read_bytes())
    recorded = (ROOT / "run/context").read_text("ascii").splitlines()
    for name in ("src/check.py", "check/test_check.py", "data/b006617.txt",
                 "outputs/candidate/candidate.txt"):
        digest = hashlib.sha256((work / name).read_bytes()).hexdigest()
        require(f"{digest}  {name}" in recorded, "original run identity " + name)
    result = call("src/check.py")
    require(result == (ROOT / "run/result").read_bytes(), "recorded stdout")
    print(result.decode(), end="", flush=True)
    for name in ("check/test_check.py", "check/test_review.py"):
        call(name)
    put("data/b006617.txt", b)
    for name in ("outputs/post/check.py", "formal/compare.py", "outputs/paper2/verify.py"):
        print(call(name).decode(), end="")
    print("PASS: finite replay and manuscript checks")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--a"], ["--b"]), "use no arguments, --a or --b")
    if len(sys.argv) == 2:
        sys.stdout.buffer.write(tables()[int(sys.argv[1] == "--a")])
    else:
        inventory()
        with tempfile.TemporaryDirectory() as folder:
            replay(Path(folder))
