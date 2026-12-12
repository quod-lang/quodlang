// The host of the compiler in Quod, in C#: selfquod.py ported. It reads the files, runs z3 on the commands
// the verifier (smt.quod) writes, gives it z3's answers, and prints the reports. No rule of the language.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text;
using System.Numerics;
using Quod.Self;

static class Host
{
    const string VERSION = "1.2.0";
    static readonly string[] CAPABILITIES = { "console", "files", "clock", "rand", "net", "process" };
    static string Z3 = "";
    static string STDLIB = "";

    static string Read(string path) => File.ReadAllText(path, Encoding.UTF8).Replace("\r\n", "\n");

    // --- the modules a program imports, from its directory or the standard library ----------------
    static (Dictionary<string, Modules.Source>, Dictionary<string, (string, string)>) Gather(string path, Tree.Program root)
    {
        var d = Path.GetDirectoryName(path) ?? "";
        var here = new HashSet<string>(Directory.GetFiles(d == "" ? "." : d).Select(f => Path.GetFileName(f)!));
        var lib = new HashSet<string>(Directory.GetFiles(STDLIB).Select(f => Path.GetFileName(f)!));
        var mods = new Dictionary<string, Modules.Source>();
        var texts = new Dictionary<string, (string, string)>();
        var queue = new List<string>(root.Imports.Select(i => i.Name));
        var seen = new HashSet<string>();
        while (queue.Count > 0)
        {
            var n = queue[0]; queue.RemoveAt(0);
            if (!seen.Add(n)) continue;
            bool local = here.Contains(n + ".quod"), library = lib.Contains(n + ".quod");
            if (!local && !library) continue;
            var p = local ? Path.Combine(d, n + ".quod") : "stdlib/" + n + ".quod";
            var text = Read(local ? Path.Combine(d, n + ".quod") : Path.Combine(STDLIB, n + ".quod"));
            texts[n] = (p, text);
            var r = Parser.Parse(text);
            mods[n] = r.Match(
                prog => { queue.AddRange(prog.Imports.Select(i => i.Name)); return new Modules.Source(p, local, library, true, prog, "", 0); },
                (why, at) => new Modules.Source(p, local, library, false, new Tree.Program(new List<Tree.Import>(), new List<Tree.TypeDecl>(), new List<Tree.FnDecl>()), why, at));
        }
        return (mods, texts);
    }

    // Python's str positions are code points: the offsets Quod gives count code points too.
    static (int, int) LineCol(string src, BigInteger k)
    {
        int line = 1, col = 1, cp = 0;
        for (int i = 0; i < src.Length && cp < k; i++)
        {
            if (char.IsHighSurrogate(src[i]) && i + 1 < src.Length) i++;
            if (src[i] == '\n') { line++; col = 1; } else col++;
            cp++;
        }
        return (line, col);
    }

    // --- z3, as Smt.fs drives it ---------------------------------------------------------------------
    sealed class Session
    {
        readonly Process p;
        readonly StreamWriter input;
        readonly StreamReader output;
        readonly BigInteger timeout;
        readonly List<List<string>> frames = new() { new List<string>() };
        bool dirty;
        public bool TimedOut;

        public Session(BigInteger timeout)
        {
            var info = new ProcessStartInfo(Z3, "-in -smt2")
            {
                RedirectStandardInput = true, RedirectStandardOutput = true, UseShellExecute = false,
                StandardInputEncoding = new UTF8Encoding(false), StandardOutputEncoding = Encoding.UTF8
            };
            p = Process.Start(info)!;
            input = p.StandardInput; input.NewLine = "\n"; input.AutoFlush = false;
            output = p.StandardOutput;
            this.timeout = timeout;
        }

        void Raw(string c) => input.Write(c + "\n");

        List<string> Limits(BigInteger ms) => new() { "(set-option :rlimit " + (ms * 4000) + ")", "(set-option :timeout " + BigInteger.Min(int.MaxValue, ms * 16) + ")" };

        public void Init()
        {
            foreach (var c in new[] { "(set-option :print-success false)", "(set-option :produce-models true)", "(set-option :smt.mbqi false)" }
                         .Concat(Limits(timeout)).Concat(new[] { "(set-logic ALL)" }))
                Send(c);
        }

        void Restore()
        {
            if (!dirty) return;
            Raw("(reset)");
            for (int k = 0; k < frames.Count; k++)
            {
                if (k > 0) Raw("(push 1)");
                foreach (var c in frames[k]) Raw(c);
            }
            dirty = false;
        }

        public void Send(string c) { Restore(); frames[^1].Add(c); Raw(c); }
        public void Push() { Restore(); frames.Add(new List<string>()); Raw("(push 1)"); }
        public void Pop() { Restore(); if (frames.Count > 1) { frames.RemoveAt(frames.Count - 1); Raw("(pop 1)"); } }

        string Answer()
        {
            input.Flush();
            var text = new StringBuilder();
            int depth = 0;
            while (true)
            {
                var line = output.ReadLine() ?? throw new Exception("z3 stopped");
                text.Append(line).Append('\n');
                foreach (var ch in line) { if (ch == '(') depth++; else if (ch == ')') depth--; }
                if (depth <= 0 && text.ToString().Trim().Length > 0) return text.ToString().Trim();
            }
        }

        string Result()
        {
            var a = Answer();
            string r;
            if (a == "sat" || a == "unsat") r = a;
            else if (a == "unknown")
            {
                Raw("(get-info :reason-unknown)");
                var why = Answer();
                r = "unknown " + (why.Contains("timeout") || why.Contains("canceled") || why.Contains("resource limit") ? "timeout" : why);
            }
            else throw new Exception("unexpected answer from z3: " + a);
            TimedOut = r == "unknown timeout";
            return r;
        }

        public string Check() { Restore(); Raw("(check-sat)"); return Result(); }

        public string CheckBoth()
        {
            var first = Check();
            if (!first.StartsWith("unknown") || first == "unknown timeout") return first;
            Raw("(reset)");
            foreach (var frame in frames) foreach (var c in frame) Raw(c);
            foreach (var c in Limits(timeout)) Raw(c);
            Raw("(check-sat)");
            dirty = true;
            return Result();
        }

        public string GetValue(IEnumerable<string> terms) { Raw("(get-value (" + string.Join(" ", terms) + "))"); return Answer(); }

        public void Close()
        {
            try { Raw("(exit)"); input.Flush(); if (!p.WaitForExit(5000)) p.Kill(); } catch { try { p.Kill(); } catch { } }
        }
    }

    static List<Smt.Pair> Counterexample(Session z3, IReadOnlyDictionary<string, Typed.Data> data, Smt.Query q)
    {
        if (z3.TimedOut) return new();
        IReadOnlyDictionary<string, string> known = new Dictionary<string, string>();
        for (int i = 0; i < 100; i++)
        {
            var r = Smt.Counterexample(data, q.Params, known);
            if (r.Done) return r.Pairs.ToList();
            var k = Smt.Learned(known, r.Asks, z3.GetValue(r.Asks));
            var next = k.Match<IReadOnlyDictionary<string, string>?>(() => null, m => m);
            if (next == null) return new();
            known = next;
        }
        return new();
    }

    static void AddDiag(List<Smt.Diag> diags, Option.Option_smt_Diag d) => d.Match(() => 0, x => { diags.Add(x); return 0; });

    sealed class Run
    {
        public readonly Session Z3;
        public Session? Arith;
        readonly IReadOnlyDictionary<string, Typed.Data> data;
        readonly IReadOnlyDictionary<string, Typed.TFn> fns;
        readonly BigInteger timeout;
        int li, qi;
        public int Proved, Determined, WithContract;
        public readonly List<Smt.Diag> Diags = new();
        Typed.TFn? f;

        public Run(IReadOnlyDictionary<string, Typed.Data> data, IReadOnlyDictionary<string, Typed.TFn> fns, BigInteger timeout)
        {
            Z3 = new Session(timeout); Z3.Init();
            this.data = data; this.fns = fns; this.timeout = timeout;
        }

        public void SetFn(Typed.TFn? fn) => f = fn;

        (string, List<Smt.Pair>, List<Smt.Pair>)? Isolated(Smt.Query q, bool onlyComplete)
        {
            var iso = q.Iso;
            if (iso.Lines.Count == 0 || (onlyComplete && !iso.Complete)) return null;
            if (Arith == null) { Arith = new Session(timeout); Arith.Init(); }
            var a = Arith;
            a.Push();
            foreach (var l in iso.Lines) a.Send(l);
            var ans = a.Check();
            (string, List<Smt.Pair>, List<Smt.Pair>)? outv = null;
            if (ans == "unsat") outv = ("unsat", new(), new());
            else if (ans.StartsWith("unknown") && iso.Complete) outv = (ans, new(), new());
            else if (ans == "sat" && iso.Complete)
            {
                var cex = Smt.IsoCex(iso.Params, iso.Params.Count > 0 ? a.GetValue(Smt.SymTerms(iso.Params, 0)) : "()").ToList();
                var state = iso.State.Count > 0 ? Smt.LocalValues(iso.State, a.GetValue(Smt.LocalTerms(iso.State, 0))).ToList() : new List<Smt.Pair>();
                outv = ("sat", cex, state);
            }
            a.Pop();
            return outv;
        }

        public void Drain(Smt.V v)
        {
            var z3 = Z3;
            while (li < v.Lines.Count)
            {
                var line = v.Lines[li]; li++;
                if (line == "(push 1)") z3.Push();
                else if (line == "(pop 1)") z3.Pop();
                else if (line == "(check-sat)" && v.Queries[qi].Kind == "loose")
                {
                    qi++;
                    var a = z3.Check();
                    AddDiag(Diags, Smt.LooseVerdict(data, f!, a == "unsat"));
                }
                else if (line == "; run")
                {
                    var q = v.Queries[qi]; qi++;
                    Verdict(q, "", new(), "", new());
                }
                else if (line == "(check-sat)")
                {
                    var q = v.Queries[qi]; qi++;
                    var iso = q.Kind == "goal" ? Isolated(q, true) : null;
                    List<Smt.Pair>? state = null;
                    List<Smt.Pair> cex = new();
                    string a;
                    if (iso != null) (a, cex, state) = iso.Value;
                    else
                    {
                        a = q.Kind == "requires" ? z3.Check() : z3.CheckBoth();
                        if (q.Kind == "goal" && a.StartsWith("unknown") && a != "unknown timeout")
                        {
                            var second = Isolated(q, false);
                            if (second != null) (a, cex, state) = second.Value;
                        }
                        if (state == null)
                            cex = q.Kind == "goal" && a != "unsat" ? Counterexample(z3, data, q) : new();
                    }
                    if (q.Kind == "goal" && a == "unsat") Proved++;
                    var rep = a == "sat" && q.Kind == "goal" && f != null
                        ? Concrete.Replay(data, fns, f, q.Label, q.Start, q.Stop, cex.Select(p => p.Name).ToList(), cex.Select(p => p.Value).ToList())
                        : "";
                    if (state == null)
                        state = rep == "no" && q.State.Count > 0 ? Smt.LocalValues(q.State, z3.GetValue(Smt.LocalTerms(q.State, 0))).ToList() : new();
                    Verdict(q, a, cex, rep, state);
                }
                else z3.Send(line);
            }
        }

        void Verdict(Smt.Query q, string a, List<Smt.Pair> cex, string rep, List<Smt.Pair> state) =>
            AddDiag(Diags, Smt.Verdict(q, a, cex, rep, state, timeout));

        public Smt.Ps Runs(Smt.Ps ps, Typed.TFn fn, IReadOnlyList<BigInteger> consts, string text)
        {
            f = fn;
            var st = Concrete.FirstRuns(data, fns, consts, fn);
            var n = ps.V.N;
            if (st.RunsValue < 20)
            {
                var step = Concrete.SearchStart(Concrete.CtxOf(data, fns, consts, fn), st, n, timeout);
                while (true)
                {
                    foreach (var l in step.Lines)
                    {
                        if (l == "(push 1)") Z3.Push();
                        else if (l == "(pop 1)") Z3.Pop();
                        else Z3.Send(l);
                    }
                    if (step.Done) break;
                    var a = step.Check ? Z3.Check() : "unsat";
                    var vals = a != "unsat" && step.Asks.Count > 0 ? Z3.GetValue(step.Asks) : "";
                    step = Concrete.SearchAnswer(step.Search, a, vals);
                }
                n = step.Search.N;
                st = Concrete.RunAll(data, fns, consts, fn, st, step.Search.Found, 0);
            }
            var noCex = Concrete.NoCounterexample(st, Concrete.Untaken(fn, st, text));
            return Smt.WithRuns(ps, st.Hits, noCex, n);
        }

        List<string>? Model(IReadOnlyList<Smt.Sym> ps)
        {
            IReadOnlyDictionary<string, string> known = new Dictionary<string, string>();
            for (int i = 0; i < 100; i++)
            {
                var rd = Smt.Counterexample(data, ps, known);
                if (rd.Done) return rd.Pairs.Count == ps.Count ? rd.Pairs.Select(x => x.Value).ToList() : null;
                var next = Smt.Learned(known, rd.Asks, Z3.GetValue(rd.Asks)).Match<IReadOnlyDictionary<string, string>?>(() => null, m => m);
                if (next == null) return null;
                known = next;
            }
            return null;
        }

        List<string> Confirmed(Typed.TFn fn, IReadOnlyList<Smt.Sym> ps, bool acceptedOnly)
        {
            var shown = Model(ps);
            return shown == null ? new() : Concrete.Confirm(data, fns, fn, shown, acceptedOnly).ToList();
        }

        static List<Smt.Pair> WitnessPairs(Typed.TFn fn, List<string> texts)
        {
            var names = fn.Params.Select(p => p.Name).Concat(new[] { "result_a", "result_b" }).ToList();
            return names.Zip(texts, (n, t) => new Smt.Pair(n, t)).ToList();
        }

        public (Smt.V, bool) Completeness(Smt.Ctx cx, Smt.V v, Typed.TFn fn)
        {
            var z3 = Z3; var t = timeout;
            f = fn;
            var c = Smt.Completeness(cx, v, fn, t);
            Drain(c.V);
            var a = z3.Check();
            var w = new List<string>();
            if (a != "unsat")
            {
                w = Confirmed(fn, c.Ps, false);
                if (w.Count == 0)
                {
                    foreach (var l in Smt.Mbqi(true, t)) z3.Send(l);
                    if (z3.Check() != "unsat") w = Confirmed(fn, c.Ps, false);
                    foreach (var l in Smt.Mbqi(false, t)) z3.Send(l);
                    if (w.Count == 0) w = Concrete.CompSearch(data, fns, fn, false).ToList();
                }
            }
            AddDiag(Diags, Smt.CompVerdict(fn, a, WitnessPairs(fn, w), t));
            z3.Pop();
            if (fn.Relax.Match(() => false, _ => true))
            {
                var w2 = Concrete.CompSearch(data, fns, fn, true).ToList();
                if (w2.Count == 0)
                {
                    z3.Push(); z3.Send("(assert (not " + c.Same + "))");
                    foreach (var l in Smt.Mbqi(true, t)) z3.Send(l);
                    if (z3.Check() != "unsat") w2 = Confirmed(fn, c.Ps, true);
                    foreach (var l in Smt.Mbqi(false, t)) z3.Send(l);
                    z3.Pop();
                }
                AddDiag(Diags, Smt.LooseWitness(fn, WitnessPairs(fn, w2)));
            }
            z3.Pop();
            li = c.V.Lines.Count; qi = c.V.Queries.Count;
            return (c.V, a == "unsat");
        }

        public Smt.V Pinned(Smt.Ctx cx, Smt.V v, Typed.TFn fn)
        {
            var z3 = Z3;
            var p = Smt.PinnedOf(cx, v, fn, timeout);
            Drain(p.V);
            if (p.Rest.Count == 0) return p.V;
            if (z3.Check() != "unsat")
            {
                foreach (var pin in p.Pins)
                {
                    z3.Push(); z3.Send("(assert " + pin.Differ + ")"); var a = z3.Check(); z3.Pop();
                    bool degenerate;
                    if (pin.IsSeq && a == "unsat")
                    {
                        z3.Push(); z3.Send("(assert " + pin.Small + ")"); var small = z3.Check(); z3.Pop();
                        degenerate = small != "unsat";
                    }
                    else degenerate = a == "unsat";
                    if (degenerate) Diags.Add(Smt.PinDiag(fn, pin));
                }
                foreach (var arg in p.Args)
                {
                    foreach (var l in arg.Lines) { if (l == "(push 1)") z3.Push(); else z3.Send(l); }
                    var a = z3.Check(); z3.Pop();
                    if (a == "unsat") Diags.Add(Smt.ArgDiag(fn, arg));
                }
            }
            foreach (var l in p.Rest) { if (l == "(pop 1)") z3.Pop(); else z3.Send(l); }
            return p.V;
        }
    }

    static readonly string[] Plain = { "console", "files", "clock", "rand", "net", "process", "strings", "option" };

    static Run RunProgram(IReadOnlyDictionary<string, Typed.Data> data, IReadOnlyList<Typed.TFn> fnsList, BigInteger timeout, Func<Typed.TFn, string> textOf, bool requireContracts)
    {
        var fns = new Dictionary<string, Typed.TFn>();
        foreach (var f in fnsList) fns[f.Name] = f;
        var consts = Concrete.ProgramConstants(fnsList);
        var r = new Run(data, fns, timeout);
        try
        {
            var b = Smt.Begin(data, fnsList);
            var cx = b.Cx; var v = b.V;
            r.Drain(v);
            foreach (var f in fnsList)
                if (Smt.Terminating(f))
                {
                    var ps = Smt.Head(cx, v, f); r.Drain(ps.V);
                    v = Smt.TerminationFrom(cx, r.Runs(ps, f, consts, textOf(f)), f); r.Drain(v);
                }
            r.SetFn(null);
            v = Smt.RecursiveDefs(cx, v, fnsList, 0); r.Drain(v);
            foreach (var f in fnsList)
            {
                var ps = Smt.Head(cx, v, f); r.Drain(ps.V);
                v = Smt.FunctionFrom(cx, r.Runs(ps, f, consts, textOf(f)), f, timeout); r.Drain(v);
            }
            foreach (var f in fnsList)
                if (f.Post.Count > 0 && !f.IsLemma)
                {
                    bool det;
                    (v, det) = r.Completeness(cx, v, f);
                    if (!Plain.Contains(f.Name.Split('.')[0]) || !f.Name.Contains('.'))
                    {
                        r.WithContract++; if (det) r.Determined++;
                    }
                }
            if (requireContracts)
                foreach (var f in fnsList)
                    if (!f.IsLemma) v = r.Pinned(cx, v, f);
        }
        finally
        {
            r.Z3.Close();
            r.Arith?.Close();
        }
        return r;
    }

    // --- diagnostics -----------------------------------------------------------------------------------
    sealed class Dg
    {
        public string File = "", Fn = "", Kind = "", Status = "", Severity = "", Property = "", Message = "", Evidence = "", Reason = "";
        public int Line, Col;
        public List<(string, string)>? Pairs;
        public bool IsWitness;
    }

    sealed class Texts
    {
        public readonly Dictionary<string, (string, string)> Mods = new();
        public (string, string) Root;
        public (string, string) Of(string? mod) => mod != null && Mods.TryGetValue(mod, out var t) ? t : Root;
    }

    static (Typed.TProgram?, Texts?, List<Dg>) Load(string path)
    {
        var src = Read(path);
        var r = Parser.Parse(src);
        Tree.Program? root = r.Match<Tree.Program?>(p => p, (_, _) => null);
        if (root == null)
        {
            var (why, at) = r.Match(_ => ("", BigInteger.Zero), (w, a) => (w, a));
            var (l, c) = LineCol(src, at);
            return (null, null, new() { new Dg { File = path, Line = l, Col = c, Kind = "parse", Severity = "error", Message = why } });
        }
        var (mods, modTexts) = Gather(path, root);
        var ld = Modules.Load(path, Path.GetFileNameWithoutExtension(path), root, mods);
        var texts = new Texts { Root = (path, src) };
        foreach (var kv in modTexts) texts.Mods[kv.Key] = kv.Value;
        Dg At(string? fileOrMod, BigInteger start, string msg, string kind, string fn)
        {
            var hit = texts.Mods.Values.Where(t => t.Item1 == fileOrMod).Select(t => ((string, string)?)t).FirstOrDefault();
            var (file, text) = hit ?? texts.Of(fileOrMod);
            var (l, c) = LineCol(text, start);
            return new Dg { File = file, Line = l, Col = c, Kind = kind, Severity = "error", Message = msg, Fn = fn };
        }
        if (!ld.Ok)
            return (null, null, ld.Errors.Select(e => At(e.File, e.Start, e.Message, e.Syntax ? "syntax" : "module", e.FnName)).ToList());
        var ch = Typecheck.CheckProgram(ld.Program);
        if (ch.Errs.Count > 0)
            return (null, null, ch.Errs.Select(e => At(e.Owner.Contains('.') ? e.Owner.Split('.')[0] : null, e.Start, e.Message, "type", e.FnName)).ToList());
        return (ch.Program, texts, new());
    }

    static readonly string[] COMPLETENESS = { "the contract determines a unique result", "the 'loose' relation restricts the results" };

    static string Severity(Smt.Diag d)
    {
        if (d.Status == "witness") return "info";
        if (d.Status == "loose-accepts-all") return "warning";
        if (COMPLETENESS.Contains(d.Label) && (d.Status == "inconclusive" || d.Status == "not-attempted")) return "warning";
        return "error";
    }

    static bool Standard(string name) => name.Contains('.') && File.Exists(Path.Combine(STDLIB, name.Split('.')[0] + ".quod"));

    static Dg Place(Texts texts, string fnName, BigInteger start, BigInteger stop)
    {
        var mod = fnName.Contains('.') ? fnName.Split('.')[0] : null;
        var (file, text) = texts.Of(mod);
        var (l1, c1) = LineCol(text, start);
        return new Dg { File = file, Fn = fnName, Line = l1, Col = c1 };
    }

    static Dg Note(Texts texts, Style.Note n)
    {
        var j = Place(texts, n.FnName, n.Start, n.Stop);
        j.Kind = n.Kind; j.Status = n.Status; j.Severity = n.Severity; j.Property = n.Property; j.Message = n.Message;
        return j;
    }

    sealed class Verified
    {
        public int Proved, Determined, WithContract, Lemmas;
        public Typed.TProgram Program = null!;
    }

    static (Verified?, List<Dg>) Verify(string path, BigInteger timeout, bool requireContracts)
    {
        var (prog, texts, errs) = Load(path);
        if (prog == null) return (null, errs);
        var fns = prog.Fns;
        var refused = Style.BeforeProofs(fns).Concat(Capabilities.Check(prog.Types, fns)).Select(n => Note(texts!, n)).ToList();
        if (refused.Count > 0) return (null, refused);
        var data = new Dictionary<string, Typed.Data>();
        foreach (var d in prog.Types) data[d.Name] = d;
        string TextOf(Typed.TFn f) => texts!.Of(f.Name.Contains('.') ? f.Name.Split('.')[0] : null).Item2;
        var r = RunProgram(data, fns, timeout, TextOf, requireContracts);
        var ds = new List<Dg>();
        foreach (var d in r.Diags)
        {
            var kd = d.Status == "pinned-input" || d.Status == "returns-argument" ? "contract" : d.Status == "witness" ? "loose"
                : COMPLETENESS.Contains(d.Label) ? "completeness" : "proof";
            var j = Place(texts!, d.FnName, d.Start, d.Stop);
            j.Kind = kd; j.Status = d.Status; j.Severity = Severity(d); j.Property = d.Label;
            if (d.Cex.Count > 0) { j.Pairs = d.Cex.Select(p => (p.Name, p.Value)).ToList(); j.IsWitness = kd == "completeness"; }
            j.Evidence = d.Evidence; j.Reason = d.Reason; j.Message = d.Message;
            ds.Add(j);
        }
        ds.AddRange(Style.Diagnostics(data, fns).Select(n => Note(texts!, n)));
        if (requireContracts) ds.AddRange(Style.Required(fns).Select(n => Note(texts!, n)));
        ds.AddRange(Style.Review(data, fns).Select(n => Note(texts!, n)));
        return (new Verified { Proved = r.Proved, Determined = r.Determined, WithContract = r.WithContract, Lemmas = fns.Count(f => f.IsLemma), Program = prog }, ds);
    }

    static string TextOfDiag(Dg j)
    {
        var s = new StringBuilder();
        s.Append(j.File).Append('(').Append(j.Line).Append(',').Append(j.Col).Append("): ").Append(j.Severity).Append(": ");
        if (j.Fn != "") s.Append("in ").Append(j.Fn).Append(": ");
        s.Append(j.Message);
        if (j.Pairs != null && j.Pairs.Count > 0)
            s.Append(j.IsWitness ? "\n    witness: " : "\n    counterexample: ").Append(string.Join(", ", j.Pairs.Select(p => p.Item1 + " = " + p.Item2)));
        if (j.Reason != "" && j.Reason != "timeout" && j.Reason != "budget") s.Append("\n    solver: ").Append(j.Reason);
        return s.ToString();
    }

    const string REVIEW = "used by the contracts of ";
    static readonly (string, string)[] STYLES = {
        ("properties", " by properties"), ("model", " by a model"), ("restated", " restating the body"),
        ("none", " missing (no ensures)"), ("lemma-as-function", " lemma written as a function"),
        ("pinned-input", " input fixed by its requires"), ("returns-argument", " already guaranteed by its requires") };

    static string Summary(Verified r, List<Dg> ds)
    {
        var errors = ds.Where(d => d.Severity == "error").ToList();
        int failed = errors.Count(d => d.Kind == "proof" && d.Status != "inconclusive");
        int unproved = errors.Count(d => d.Kind == "proof" && d.Status == "inconclusive");
        int under = errors.Count(d => d.Kind == "completeness" && d.Status != "loose-accepts-all");
        int looseAll = errors.Count(d => d.Status == "loose-accepts-all");
        var styles = string.Join(", ", STYLES.Select(st => (ds.Count(d => d.Kind == "contract" && d.Status == st.Item1 && !Standard(d.Fn)), st.Item2)).Where(x => x.Item1 > 0).Select(x => x.Item1 + x.Item2));
        string Freedom(string fn)
        {
            var w = ds.FirstOrDefault(d => d.Kind == "loose" && d.Status == "witness" && d.Fn == fn);
            if (w == null || w.Pairs == null) return fn;
            var pairs = w.Pairs;
            var inputs = pairs.Where(p => p.Item1 != "result_a" && p.Item1 != "result_b").ToList();
            string Get(string k) => pairs.First(p => p.Item1 == k).Item2;
            return fn + " (" + string.Join(", ", inputs.Select(p => p.Item1 + " = " + p.Item2)) + (inputs.Count > 0 ? ": " : "") + Get("result_a") + " or " + Get("result_b") + ")";
        }
        var loose = ds.Where(d => d.Kind == "loose" && d.Status == "declared").Select(d => Freedom(d.Fn)).ToList();
        var models = new List<string>();
        foreach (var d in ds)
        {
            if (d.Kind != "review") continue;
            var listed = d.Property.Substring(REVIEW.Length);
            var users = listed.Split(", ").Where(u => !Standard(u)).ToList();
            if (Standard(d.Fn) && users.Count == 0) continue;
            models.Add(d.Fn + " (" + (Standard(d.Fn) ? string.Join(", ", users) : listed) + ")");
        }
        return r.Proved + " proof obligation(s) proved" + (failed > 0 ? ", " + failed + " failed" : "")
            + (unproved > 0 ? ", " + unproved + " not proved (inconclusive: no counterexample either)" : "")
            + "; " + r.Determined + " of " + r.WithContract + " contract(s) determine their result"
            + (under > 0 ? ", " + under + " underspecified" : "")
            + (looseAll > 0 ? ", " + looseAll + " with a 'loose' that accepts every result" : "")
            + (styles != "" ? "; contracts: " + styles : "")
            + (r.Lemmas > 0 ? "; " + r.Lemmas + " lemma(s)" : "")
            + (loose.Count > 0 ? "; loose: " + string.Join(", ", loose) : "")
            + (models.Count > 0 ? "; to review with the contracts: " + string.Join(", ", models) : "");
    }

    static List<Dg> Shown(List<Dg> ds) => ds.Where(d => d.Severity == "error" || !d.File.StartsWith("stdlib/")).ToList();

    static string? FindZ3(string? given)
    {
        foreach (var z in new[] { given, Environment.GetEnvironmentVariable("QUOD_Z3") })
            if (!string.IsNullOrEmpty(z) && File.Exists(z)) return z;
        return null;
    }

    // the compiler recurses deeply (a tail call is a loop, not every recursion is): a large stack, as the Python host has
    static int Main(string[] argv)
    {
        int code = 2;
        var th = new System.Threading.Thread(() => code = Go(argv), 1 << 30);
        th.Start(); th.Join();
        return code;
    }

    static int Go(string[] argv)
    {
        var stdout = new StreamWriter(Console.OpenStandardOutput(), new UTF8Encoding(false)) { AutoFlush = true, NewLine = "\n" };
        var stderr = new StreamWriter(Console.OpenStandardError(), new UTF8Encoding(false)) { AutoFlush = true, NewLine = "\n" };
        if (argv.Length < 2 || (argv[0] != "check" && argv[0] != "build"))
        {
            stderr.WriteLine("usage: selfquod check|build FILE [-o DIR] [--timeout S] [--z3 PATH] [--require-contracts] [--target python|csharp]");
            return 2;
        }
        var command = argv[0]; var path = argv[1];
        var opts = argv.Skip(2).ToList();
        string? Opt(string name, string? dflt = null) { var i = opts.IndexOf(name); return i >= 0 && i + 1 < opts.Count ? opts[i + 1] : dflt; }
        // the standard library is copied next to the program by the project (QUOD_STDLIB for another one)
        STDLIB = Environment.GetEnvironmentVariable("QUOD_STDLIB") ?? Path.Combine(AppContext.BaseDirectory, "stdlib");
        var target = Opt("--target", "python")!;
        if (target != "python" && target != "csharp") { stderr.WriteLine("error: unknown target '" + target + "' (python or csharp)"); return 2; }
        var timeout = BigInteger.Parse(Opt("--timeout", "10")!) * 1000;
        var z3 = FindZ3(Opt("--z3"));
        if (z3 == null) { stderr.WriteLine("error: z3 not found; set QUOD_Z3 or pass --z3 PATH"); return 2; }
        Z3 = z3;
        if (!File.Exists(path)) { stderr.WriteLine("error: no file " + path); return 2; }
        var (r, ds) = Verify(path, timeout, opts.Contains("--require-contracts"));
        foreach (var d in Shown(ds))
            if (d.Severity != "info") stderr.WriteLine(TextOfDiag(d));
        if (r == null) { stderr.WriteLine("rejected: the program does not load or type-check"); return 1; }
        var ok = !ds.Any(d => d.Severity == "error");
        if (command == "check")
        {
            if (ok) stdout.WriteLine("verified: " + Summary(r, ds));
            else stderr.WriteLine("rejected: " + Summary(r, ds));
            return ok ? 0 : 1;
        }
        if (!ok) { stderr.WriteLine("not built: " + Summary(r, ds) + ". Fix the proofs, or build with quod build --runtime-checks"); return 1; }
        var prog = r.Program;
        var imported = Codegen.ImportedModules(prog).ToList();
        var caps = imported.Where(m => CAPABILITIES.Contains(m)).ToList();
        if (caps.Count > 0) { stderr.WriteLine("not built: the runtime of " + string.Join(", ", caps) + " is not written in Quod; build it with quod build"); return 1; }
        var outDir = Opt("-o", Path.GetDirectoryName(Path.GetFullPath(path)))!;
        Directory.CreateDirectory(outDir);
        var name = Path.GetFileNameWithoutExtension(path);
        if (target == "csharp")
        {
            BigInteger lang = Csharp.LatestLangVersion();
            if (Opt("--csharp-version") != null)
            {
                var parsed = Csharp.ParseLangVersion(Opt("--csharp-version")!);
                var err = parsed.Match(v => { lang = v; return ""; }, e => e);
                if (err != "") { stderr.WriteLine("error: " + err); return 2; }
            }
            var o = new Csharp.Options(Opt("--namespace", "Quod.Generated")!, Opt("--check-requires") == "all", lang, Opt("--int") == "big");
            var why = Csharp.Collision(path, prog);
            if (why != "") { stderr.WriteLine(why); return 1; }
            var codes = new List<(string, string)>();
            foreach (var (m, source) in new[] { ("", path) }.Concat(imported.Select(m => (m, m + ".quod"))))
            {
                var built = Csharp.ModuleCsharp(prog, path, m, source, o, VERSION);
                var (text, error) = built.Match(t => (t, ""), e => ("", e));
                if (error != "") { stderr.WriteLine(error); return 1; }
                codes.Add((Csharp.OutputFile(source), text));
            }
            foreach (var (file, code) in codes) File.WriteAllText(Path.Combine(outDir, file), code, new UTF8Encoding(false));
            stdout.WriteLine("built " + Path.Combine(outDir, codes[0].Item1) + " (" + Summary(r, ds) + ")");
            return 0;
        }
        foreach (var (m, source) in new[] { ("", Path.GetFileName(path)) }.Concat(imported.Select(m => (m, m + ".quod"))))
        {
            var code = Codegen.ModuleCode(prog, m, source, VERSION, "proved");
            File.WriteAllText(Path.Combine(outDir, (m == "" ? name : m) + ".py"), code, new UTF8Encoding(false));
        }
        stdout.WriteLine("built " + Path.Combine(outDir, name + ".py") + " (" + Summary(r, ds) + ")");
        return 0;
    }
}
