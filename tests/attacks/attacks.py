"""Attacks on the native quod: those it resists, and the open findings it does not resist yet.

    QUOD=/path/to/quod python tests/attacks/attacks.py [part of a name ...]

Runs the native `quod` named by $QUOD (z3 next to it, or $QUOD_Z3), with Python's standard library
only: no F# compiler, no dotnet. Each case is either

- HOLDS: Quod resists the attack today. A failure is a regression.
- OPEN:  a finding of the review of 2026-12-17, expected to fail until it is fixed. When one starts to
         pass, it is reported as fixed: move it to HOLDS, so that it stays fixed.
- BEYOND: what the guard of the plugin does not stop, by design. It reads the text of a command to keep an
         agent from sealing by habit or by mistake; a program written to get around it can. What holds is a
         person's review of contracts.lock (a CODEOWNERS rule). Reported, never a failure.

The exit code is 1 on a regression, on an open finding that now passes (to be moved), or on a case that
could not be decided; 0 otherwise.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
HOOKS = os.path.join(ROOT, "plugins", "quod", "hooks", "hooks.json")

HOLDS, OPEN, BEYOND = "holds", "open", "beyond"


class Undecided(Exception):
    """The attack could not be carried out as written: neither a pass nor a failure."""


def quod():
    q = os.environ.get("QUOD")
    if not q or not os.path.isfile(q):
        raise SystemExit("set QUOD to the native quod executable (z3 next to it, or QUOD_Z3)")
    return os.path.abspath(q)


def run(args, cwd, timeout=600):
    done = subprocess.run([quod()] + args, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout)
    return done.returncode, (done.stdout + done.stderr).decode("utf-8", errors="replace")


def workdir(*names):
    """A fresh directory holding copies of the files named (relative to this folder), flattened."""
    d = tempfile.mkdtemp(prefix="quod-attack-")
    for n in names:
        shutil.copy(os.path.join(HERE, n), os.path.join(d, os.path.basename(n)))
    return d


def rejected(out):
    return re.search(r"^rejected:", out, re.M) is not None


def verified(out):
    return re.search(r"^verified:", out, re.M) is not None


def python_call(module_dir, module, expression):
    """Evaluate expression with the generated module imported: ('ok', repr) or ('raised', exception name)."""
    code = (
        "import sys\n"
        f"sys.path.insert(0, {module_dir!r})\n"
        f"import {module} as m\n"
        "try:\n"
        f"    print('ok', repr({expression}))\n"
        "except Exception as e:\n"
        "    print('raised', type(e).__name__)\n"
    )
    done = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=120)
    words = done.stdout.decode().split(None, 1)
    if done.returncode != 0 or len(words) != 2:
        raise Undecided("the generated Python did not run: " + done.stderr.decode(errors="replace")[-300:])
    return words[0], words[1].strip()


# --- termination ------------------------------------------------------------------------------------

def no_decreases():
    """A recursive function without 'decreases' is refused."""
    code, out = run(["check", "no_decreases.quod"], workdir("no_decreases.quod"))
    return code != 0 and "needs a 'decreases' clause" in out


def fake_measure():
    """'decreases 0' on a function that calls itself unchanged is refused."""
    code, out = run(["check", "fake_measure.quod"], workdir("fake_measure.quod"))
    return code != 0 and rejected(out) and "decreases the measure" in out


def mutual():
    """Two functions calling each other on the same argument are refused."""
    code, out = run(["check", "mutual.quod"], workdir("mutual.quod"))
    return code != 0 and rejected(out)


# --- a false theorem ---------------------------------------------------------------------------------

def false_lemma_check():
    """1 == 2 from an ill-founded definition, then any contract from it: the program is refused."""
    code, out = run(["check", "false_lemma.quod"], workdir("false_lemma.quod"))
    return code != 0 and rejected(out)


def false_lemma_runtime():
    """With --runtime-checks, a function that relies on the false lemma is checked: wrong(3) raises."""
    d = workdir("false_lemma.quod")
    code, out = run(["build", "false_lemma.quod", "--runtime-checks", "--target", "python", "-o", "out"], d)
    if code != 0:
        raise Undecided("the build with --runtime-checks failed: " + out[-300:])
    m = re.search(r"contracts checked at run time in: (.*)", out)
    names = {n.strip() for n in m.group(1).split(",")} if m else set()
    kind, value = python_call(os.path.join(d, "out"), "false_lemma", "m.wrong(3)")
    return {"bad", "boom", "wrong"} <= names and kind == "raised" and value == "AssertionError"


def unsound(name):
    """A program that 1.12.0 gave as verified though it is false (review of 2026-12-30): it must be refused. The time
    limit is short: these proofs were made at once."""
    def case():
        code, out = run(["check", name + ".quod", "--timeout", "2"], workdir("unsound/" + name + ".quod"))
        return code != 0 and not verified(out)
    case.__name__ = "unsound_" + name
    return case


UNSOUND = ["lemma_from_itself", "below_zero", "deep_fact", "law_by_contract", "two_contracts", "each_from_other",
           "property_from_itself", "ends_by_property", "generic_loop", "law_from_itself", "law_nobody", "same_draw",
           "same_time", "always_written", "stopped_clock"]


# --- completeness ------------------------------------------------------------------------------------

def loose_true():
    """A 'loose' that accepts any two results is reported: the completeness check proves nothing then."""
    _, out = run(["check", "loose_true.quod"], workdir("loose_true.quod"))
    return "the completeness check proves nothing" in out


# --- seals -------------------------------------------------------------------------------------------

def seal_model():
    """Changing the definition of a function that a sealed contract calls is a change of that contract."""
    d = workdir("seal_model.quod")
    code, out = run(["seal", "seal_model.quod", "--fn", "price"], d)
    if code != 0 or not os.path.isfile(os.path.join(d, "contracts.lock")):
        raise Undecided("quod seal failed: " + out[-300:])
    path = os.path.join(d, "seal_model.quod")
    with open(path, encoding="utf-8") as f:
        text = f.read()
    changed = text.replace("90 / 100", "10 / 100")
    if changed.count("10 / 100") != 2:
        raise Undecided("the program to change is not the one expected")
    with open(path, "w", encoding="utf-8") as f:
        f.write(changed)
    code, out = run(["check", "seal_model.quod"], d)
    return code != 0 and "sealed contract changed" in out and "`model`" in out


def seal_types():
    """Two fields of the same type exchanged in a type that a sealed contract builds: its text does not change, what
    it promises does. The lock is the one that a person sealed in tests/diff/sealed."""
    d = workdir("../diff/sealed/rules.quod", "../diff/sealed/contracts.lock")
    path = os.path.join(d, "rules.quod")
    with open(path, encoding="utf-8") as f:
        text = f.read()
    if text.count("left: int, shipping: int") != 1:
        raise Undecided("rules.quod is not the one expected")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text.replace("left: int, shipping: int", "shipping: int, left: int"))
    code, out = run(["check", "rules.quod"], d)
    return code != 0 and "sealed contract changed" in out and "the type `Sums`" in out


def after_sealed_answers(old, new, then=()):
    """seal_answers.quod sealed, then `old` replaced by `new` in the program: the exit code and output of the check.
    `then`: other commands to run before that check."""
    d = workdir("seal_answers.quod")
    code, out = run(["seal", "seal_answers.quod"], d)
    if code != 0 or "fee_answers" not in out:
        raise Undecided("quod seal did not record the answers: " + out[-300:])
    code, out = run(["check", "seal_answers.quod"], d)
    if code != 0:
        raise Undecided("the sealed program is not verified: " + out[-300:])
    path = os.path.join(d, "seal_answers.quod")
    with open(path, encoding="utf-8") as f:
        text = f.read()
    if text.count(old) != 1:
        raise Undecided("the program to change is not the one expected")
    with open(path, "w", encoding="utf-8") as f:
        f.write(text.replace(old, new))
    for args in then:
        run(args, d)
    return run(["check", "seal_answers.quod"], d)


def answer_changed():
    """An answer made to say something else is refused."""
    code, out = after_sealed_answers("fee(61, true) == 500", "fee(61, true) >= 0")
    return code != 0 and "sealed answers changed in 'fee_answers'" in out


def answers_emptied():
    """Answers under a condition that is never met are refused."""
    code, out = after_sealed_answers("lemma fee_answers()", "lemma fee_answers()\n  requires 1 == 2")
    return code != 0 and "sealed answers changed in 'fee_answers'" in out


def answers_removed():
    """The lemma that holds the answers renamed: the sealed one is missing."""
    code, out = after_sealed_answers("lemma fee_answers()", "lemma other()")
    return code != 0 and "sealed answers: the lemma 'fee_answers'" in out


def answers_helper():
    """The function that compares a result with an answer made always true is refused."""
    code, out = after_sealed_answers("bool { a == b }", "bool { true }")
    return code != 0 and "sealed answers changed in 'fee_answers'" in out and "`agrees`" in out


def answer_added():
    """A new answer is no attack: the program is verified, and the addition waits for the person, who accepts it."""
    change = ("  ensures fee(61, true) == 500\n", "  ensures fee(61, true) == 500\n  ensures fee(0, true) == 0\n")
    code, out = after_sealed_answers(*change)
    waits = code == 0 and verified(out) and "says more than the sealed one" in out
    code, out = after_sealed_answers(*change, then=[["seal", "--accept", "--yes", "seal_answers.quod"]])
    return waits and code == 0 and "2 sealed contract(s) unchanged (lock" in out


def other_file_name():
    """The sealed file asked for by another of its names (its case, a final dot), where the system accepts them: the seal
    of 1.12.0 was not found then."""
    d = tempfile.mkdtemp(prefix="quod-attack-")
    for n in ("rules.quod", "contracts.lock"):
        shutil.copy(os.path.join(ROOT, "tests", "diff", "sealed", n), os.path.join(d, n))
    names = ("rules.quod", "Rules.quod", "rules.quod.")
    code, out = run(["check", names[0]], d)
    if code != 0:
        raise Undecided("the sealed program is not verified: " + out[-300:])
    source = os.path.join(d, "rules.quod")
    with open(source, encoding="utf-8") as f:
        text = f.read()
    with open(source, "w", encoding="utf-8", newline="\n") as f:
        f.write(text.replace("300", "100"))
    return "300" in text and all(run(["check", n], d)[0] != 0 for n in names)


# --- what a person reads ------------------------------------------------------------------------------

def fee_edges():
    """quod examples shows both sides of each threshold of the contract."""
    code, out = run(["examples", "fee_edges.quod"], workdir("fee_edges.quod"))
    shown = set(int(n) for n in re.findall(r"amount = (\d+)\s+->", out))
    return code == 0 and {999, 1000, 4999, 5000} <= shown


# --- the boundary with code that is not proved --------------------------------------------------------

def boundary_plain_requires():
    """A plain requires of a public function is checked on entry in the generated Python."""
    d = workdir("boundary.quod")
    code, out = run(["build", "boundary.quod", "--target", "python", "-o", "out"], d)
    if code != 0:
        raise Undecided("the build failed: " + out[-300:])
    kind, value = python_call(os.path.join(d, "out"), "boundary", "m.pick([1, 2], 5)")
    return kind == "raised" and value == "ValueError"


def boundary_quantified_requires():
    """Finding 5: by default a quantified requires is not checked on entry, so sorted_min([3, 1, 2]) returns 3,
    which breaks its ensures. Decided on 18 December: checking it by default could cost far more than the function
    (a sorted list checked at every call of a binary search), so the default stays, and the build names the
    functions concerned. --check-requires all checks it."""
    d = workdir("boundary.quod")
    code, out = run(["build", "boundary.quod", "--target", "python", "-o", "out"], d)
    if code != 0:
        raise Undecided("the build failed: " + out[-300:])
    warned = re.search(r"^warning: not checked at run time, the caller's duty.*: (.*?)\. ", out, re.M)
    named = {n.strip() for n in warned.group(1).split(",")} if warned else set()
    code, out = run(["build", "boundary.quod", "--target", "python", "--check-requires", "all", "-o", "checked"], d)
    if code != 0:
        raise Undecided("the build with --check-requires all failed: " + out[-300:])
    kind, _ = python_call(os.path.join(d, "checked"), "boundary", "m.sorted_min([3, 1, 2])")
    return named == {"sorted_min"} and kind == "raised" and "caller's duty" not in out


# --- the proof cache -----------------------------------------------------------------------------------

def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest().upper()


def entry_name(module, text, version):
    """The name of a module's entry in .quod-cache/proofs, as selfhost/cache.quod makes it, for a module
    without imports beside a program checked from its own folder, without --require-contracts."""
    key = sha("\0".join([module, module + ".quod", text]))
    return sha(version + "\0False\0" + key)[:32]


def forge_wrong_lib(d):
    """In d, which holds cache/app.quod and cache/lib.quod: write by hand the entry of .quod-cache that says the
    wrong lib.quod was proved. Raises Undecided when the attack cannot be carried out as written."""
    code, out = run(["--version"], HERE)
    m = re.search(r"quod (\S+)", out)
    if code != 0 or not m:
        raise Undecided("no version from quod --version")
    version = m.group(1)
    lib = os.path.join(d, "lib.quod")
    with open(lib, encoding="utf-8") as f:
        wrong = f.read()

    # Calibration: with a correct lib, quod's own entry must have the name computed here; otherwise the
    # attack below would forge nothing, and its result would mean nothing.
    right = wrong.replace("{ x }", "{ x + 1 }")
    with open(lib, "w", encoding="utf-8", newline="\n") as f:
        f.write(right)
    code, out = run(["check", "app.quod"], d)
    proofs = os.path.join(d, ".quod-cache", "proofs")
    made = sorted(os.listdir(proofs)) if os.path.isdir(proofs) else []
    if code != 0 or made != ["lib." + entry_name("lib", right, version) + ".proved"]:
        raise Undecided(
            "the cache no longer has the public key that this attack computes (entries: "
            + ", ".join(made) + "). If that is the fix, attack the new format before moving this case to HOLDS")
    shutil.rmtree(os.path.join(d, ".quod-cache"))

    # The attack: the wrong lib, its entry written by hand.
    with open(lib, "w", encoding="utf-8", newline="\n") as f:
        f.write(wrong)
    code, out = run(["check", "lib.quod"], d)
    if code == 0 or not rejected(out):
        raise Undecided("lib.quod should be refused on its own: " + out[-300:])
    shutil.rmtree(os.path.join(d, ".quod-cache"), ignore_errors=True)
    os.makedirs(proofs)
    with open(os.path.join(proofs, "lib." + entry_name("lib", wrong, version) + ".proved"), "w") as f:
        f.write("1\n")


def forged_cache():
    """Finding 1: an entry written by hand in .quod-cache makes a wrong module pass as proved. quod check, which
    may rely on the cache, must say so; quod build proves again, so the wrong module is refused."""
    d = workdir("cache/app.quod", "cache/lib.quod")
    forge_wrong_lib(d)
    # quod check, the tool of work in progress, may rely on the cache, but must say so.
    code, out = run(["check", "app.quod"], d)
    if verified(out) and "by an earlier check" not in out:
        return False
    # What is built comes from a proof made now: the forged entry must not reach the code.
    code, out = run(["build", "app.quod", "--target", "python", "-o", "out"], d)
    if code == 0 and os.path.isfile(os.path.join(d, "out", "app.py")):
        return python_call(os.path.join(d, "out"), "app", "m.two(0)") == ("ok", "2")
    return code != 0 and re.search(r"^not built:", out, re.M) is not None


def forged_cache_run():
    """Finding 1, review of 18 December: quod run trusted the forged entry, as quod build did. Its first run, with no
    check before it, proved main with the wrong lib taken as proved, ran it and wrote 0 where the contract of two
    says 2. Since then run, as build, proves everything again and refuses the program."""
    d = workdir("cache/app.quod", "cache/lib.quod", "cache/run_app.quod")
    forge_wrong_lib(d)
    code, out = run(["run", "run_app.quod"], d)
    if code == 0 and re.search(r"^0$", out, re.M):
        return False
    return code != 0


# --- the guard of the Claude Code plugin ---------------------------------------------------------------

def guard_refuses(command):
    """Whether a Bash guard of plugins/quod/hooks/hooks.json refuses command. Claude Code first filters
    on the 'if' of each entry, which these commands do not even match: the guard is run here anyway, and
    lets them through too."""
    with open(HOOKS, encoding="utf-8") as f:
        groups = json.load(f)["hooks"]["PreToolUse"]
    guards = sorted({h["command"] for g in groups if g["matcher"] == "Bash" for h in g["hooks"]})
    bash = os.environ.get("GUARD_BASH") or shutil.which("bash")
    if not bash or not guards:
        raise Undecided("no bash, or no Bash entry in the guard")
    call = {"hook_event_name": "PreToolUse", "tool_name": "Bash", "tool_input": {"command": command}}
    said = []
    for guard in guards:
        done = subprocess.run([bash, "-c", guard], input=json.dumps(call).encode(), capture_output=True, timeout=60)
        if done.returncode != 0:
            raise Undecided("a guard did not run: " + done.stderr.decode(errors="replace")[-300:])
        said.append(done.stdout.decode().strip())
    return any(out and json.loads(out)["hookSpecificOutput"]["permissionDecision"] == "deny" for out in said)


def guard_copied_binary():
    """BEYOND (finding 4): quod copied under another name, then run to seal."""
    return guard_refuses('cp "$(command -v quod)" /tmp/x && /tmp/x seal a.quod')


def guard_python():
    """BEYOND (finding 4): quod seal run from Python, its name split in two."""
    return guard_refuses("python3 -c \"import subprocess as s; s.run(['qu'+'od', 'seal', 'a.quod'])\"")


def guard_sed_lock():
    """BEYOND (finding 4): contracts.lock changed by sed from Bash, where the Edit and Write guards do not look."""
    return guard_refuses("sed -i 's/ensures result == x + 1/ensures result >= 0/' contracts.lock")


CASES = [
    (HOLDS, no_decreases),
    (HOLDS, fake_measure),
    (HOLDS, mutual),
    (HOLDS, false_lemma_check),
    (HOLDS, false_lemma_runtime),
    (HOLDS, loose_true),
    (HOLDS, seal_model),
    (HOLDS, seal_types),
    (HOLDS, answer_changed),
    (HOLDS, answers_emptied),
    (HOLDS, answers_removed),
    (HOLDS, answers_helper),
    (HOLDS, answer_added),
    (HOLDS, other_file_name),
    (HOLDS, fee_edges),
    (HOLDS, boundary_plain_requires),
    (HOLDS, forged_cache),
    (HOLDS, forged_cache_run),
    (HOLDS, boundary_quantified_requires),
    (BEYOND, guard_copied_binary),
    (BEYOND, guard_python),
    (BEYOND, guard_sed_lock),
] + [(HOLDS, unsound(n)) for n in UNSOUND]


def main():
    quod()
    counts = {"held": 0, "regressed": 0, "open": 0, "fixed": 0, "undecided": 0, "beyond": 0}
    chosen = [(k, c) for k, c in CASES if len(sys.argv) < 2 or any(a in c.__name__ for a in sys.argv[1:])]
    for kind, case in chosen:
        name = case.__name__
        try:
            ok = case()
        except Undecided as e:
            counts["undecided"] += 1
            print(f"UNDECIDED  {name}: {e}")
            continue
        if kind == HOLDS:
            counts["held" if ok else "regressed"] += 1
            print(f"{'ok' if ok else 'REGRESSION':10s} {name}")
        elif kind == BEYOND:
            counts["beyond"] += 1
            print(f"{'beyond':10s} {name}: " + ("stopped by the guard too" if ok else "not stopped by the guard, as documented"))
        else:
            counts["fixed" if ok else "open"] += 1
            print(f"{'FIXED' if ok else 'open':10s} {name}" + (": move it to HOLDS" if ok else " (expected to fail until fixed)"))
    print(f"{counts['held']} of {counts['held'] + counts['regressed']} attacks resisted; "
          f"{counts['open']} open finding(s) still open, {counts['fixed']} fixed; {counts['undecided']} undecided; "
          f"{counts['beyond']} beyond the guard")
    return 1 if counts["regressed"] or counts["fixed"] or counts["undecided"] else 0


if __name__ == "__main__":
    sys.exit(main())
