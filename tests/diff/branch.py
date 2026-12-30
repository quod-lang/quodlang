"""quod diff --git, in a git repository made for the test: python tests/diff/branch.py (QUOD: the executable)."""
import json, os, pathlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

QUOD = os.environ.get("QUOD", "quod")
SHOP = "enum C { A, B }\nfn rate(c: C) -> int ensures result == (match c { A => 1, B => %d }) { match c { A => 1, B => %d } }\n"
BILL = "import shop\nfn f(c: shop.C) -> int ensures result == shop.rate(c) { shop.rate(c) }\nfn g(x: int) -> int ensures result == x { x }\n"
ONE = "fn %s(x: int) -> int ensures result == %s { %s }\n"
failed = []


def run(where, *args, env=None):
    r = subprocess.run([QUOD, "diff", *args], cwd=where, capture_output=True, text=True, encoding="utf-8", env=env)
    return r.returncode, r.stdout + r.stderr


def expect(name, got, code, has=(), hasnt=()):
    bad = [h for h in has if h not in got[1]] + ["NOT " + h for h in hasnt if h in got[1]]
    print("ok    " if not bad and got[0] == code else "FAILED", name)
    if bad or got[0] != code:
        failed.append(name)
        print("  exit", got[0], "expected", code, bad, "\n" + got[1])


def main():
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        repo = pathlib.Path(tmp) / "a repo"
        rules = repo / "rules"
        rules.mkdir(parents=True)

        def git(*args):
            subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "core.autocrlf=false", *args], cwd=repo, check=True, capture_output=True)

        def write(name, text):
            (rules / name).write_text(text, encoding="utf-8", newline="\n")

        git("init", "-b", "main")
        write("shop.quod", SHOP % (2, 2))
        write("bill.quod", BILL)
        write("mid.quod", "import bill\nimport shop\nfn h(c: shop.C) -> int ensures result == bill.f(c) + 1 { bill.f(c) + 1 }\n")
        for n in ("other", "alone", "été", "leaves"):
            write(n + ".quod", ONE % ("k", "x", "x"))
        (repo / "far.quod").write_text(ONE % ("z", "x", "x"))
        git("add", "-A"); git("commit", "-m", "one"); git("tag", "v1")
        git("switch", "-c", "mine")
        write("shop.quod", SHOP % (3, 3))
        write("été.quod", ONE % ("k", "x + 1", "x + 1"))
        git("mv", "rules/alone.quod", "rules/renamed.quod")
        git("rm", "rules/leaves.quod")
        git("commit", "-am", "two")
        git("switch", "main")
        write("other.quod", ONE % ("k", "x + 7", "x + 7"))
        git("commit", "-am", "theirs")
        git("switch", "mine")
        write("draft.quod", ONE % ("n", "x", "x"))
        write("bill.quod", BILL.replace("== x { x }", "== x + 5 { x + 5 }"))

        no_git = dict(os.environ, PATH=os.path.dirname(os.environ.get("QUOD_Z3", "")))
        jobs = {
            "branch": lambda: run(repo, "--git", "main"),
            "head": lambda: run(repo, "--git"),
            "two": lambda: run(repo, "--git", "main..mine"),
            "three": lambda: run(repo, "main...mine", "--git"),
            "tag": lambda: run(repo, "--git", "v1", "rules/bill.quod"),
            "sub": lambda: run(rules, "--git", "HEAD", "bill.quod"),
            "abs": lambda: run(tmp, "--git", "HEAD", str(rules / "bill.quod")),
            "folder": lambda: run(tmp, "--git", "main", str(rules)),
            "function": lambda: run(rules, "--git", "bill.quod", "--function", "g"),
            "same": lambda: run(rules, "--git", "main", "other.quod"),
            "json": lambda: run(repo, "--git", "main", "--json"),
            "unknown": lambda: run(repo, "--git", "nope"),
            "option": lambda: run(repo, "--git", "--output=x"),
            "missing": lambda: run(repo, "--git", "main", "rules/none.quod"),
            "outside": lambda: run(tmp, "--git", "main"),
            "no function": lambda: run(repo, "--git", "main", "--function", "g"),
            "no git": lambda: run(repo, "--git", "main", env=no_git),
        }
        with ThreadPoolExecutor(5) as pool:
            got = dict(zip(jobs, pool.map(lambda j: j(), jobs.values())))
        b = got["branch"]
        expect("what my branch changes", b, 1,
               ["rules/bill.quod\n", "rules/mid.quod (the modules", "rules/shop.quod\n", "rules/été.quod\n", "rules/draft.quod: new", "rules/leaves.quod: only in the old version",
                "rules/renamed.quod (was rules/alone.quod): nothing changes (1 function)", "2  ->  3", "7 programs touched, 2 not; compared with", " ago, where this branch left main"],
               ["other.quod", "far.quod", "\nshop.rate"])
        expect("what is not committed", got["head"], 1, ["rules/bill.quod\n", "rules/draft.quod: new", "HEAD (", " ago)"], ["shop.quod\n", "rules/été", "2  ->  3"])
        expect("two versions, not the disk", got["two"], 1, ["rules/bill.quod (the module shop changed)", "where mine left main", "1 other function: nothing changes"], ["draft", "other.quod"])
        expect("A...B is A..B", got["three"], got["two"][0], [got["two"][1]])
        expect("one program, a tag", got["tag"], 1, ["bill.quod\n", "v1 (", "1 program touched, 0 not"], ["shop.quod\n"])
        expect("from a subfolder", got["sub"], 1, ["g: the result changes", "1 program touched, 0 not"], ["draft"])
        expect("an absolute path", got["abs"], 1, ["g: the result changes", "1 program touched, 0 not"], ["draft"])
        expect("a folder", got["folder"], 1, ["bill.quod\n", "draft.quod: new"], ["far.quod"])
        expect("one function", got["function"], 1, ["g: the result changes"], ["f:"])
        expect("nothing changed", got["same"], 0, ["nothing changed: no program differs"])
        expect("an unknown version", got["unknown"], 2, ["git knows no commit 'nope'"])
        expect("an option is not a version", got["option"], 2, ["git knows no commit '--output=x'"])
        expect("no such file", got["missing"], 2, ["is in neither version"])
        expect("no repository", got["outside"], 2, ["error: git"])
        expect("a function without its program", got["no function"], 2, ["--function needs the program"])
        expect("no git", got["no git"], 2, ["git was not found"])
        js = {x["program"]: x for x in json.loads(got["json"][1])}
        expect("json", (got["json"][0], json.dumps(js)), 1, ['"changed_modules": ["shop"]', '"old_program": "rules/alone.quod"'])

        # a program that no longer loads does not stop the others, and a renamed module is followed
        write("broken.quod", ONE % ("k", "x", "x"))
        git("add", "-A"); git("commit", "-m", "three")
        write("broken.quod", "fn (")
        write("été.quod", ONE % ("k", "x + 2", "x + 2"))
        git("mv", "rules/shop.quod", "rules/store.quod")
        for n in ("bill", "mid"):
            write(n + ".quod", (rules / (n + ".quod")).read_text(encoding="utf-8").replace("shop", "store"))
        expect("a program that does not load", run(repo, "--git"), 2, ["rules/broken.quod: not compared", "rules/été.quod\n", "rules/store.quod (was rules/shop.quod)"])
        # a definition that calls a function written with statements is set aside, and the others are compared
        one, two = pathlib.Path(tmp) / "one.quod", pathlib.Path(tmp) / "two.quod"
        one.write_text(ONE % ("k", "x", "x") + "fn m(x: int) -> int { s(x) }\nfn s(x: int) -> int { x }\n", encoding="utf-8")
        two.write_text(ONE % ("k", "x + 1", "x + 1") + "fn m(x: int) -> int { s(x) + 1 }\nfn s(x: int) -> int { let y = x; return y; }\n", encoding="utf-8")
        expect("a definition with statements under it", run(tmp, str(one), str(two)), 1, ["k: the result changes"], ["error"])
        status = subprocess.run(["git", "status", "--short"], cwd=repo, capture_output=True, text=True).stdout
        expect("nothing is written", (0, status), 0, [], ["??"])
    sys.exit(1 if failed else 0)


main()
