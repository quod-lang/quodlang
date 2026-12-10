#r "../../src/Quod/bin/Release/net10.0/Quod.dll"
open System
open System.IO
open System.Reflection

// The runtime texts of the Rust generator (CodegenRust.fs), read from the compiler and written as Quod
// functions for rust.quod, so that the two cannot drift: dotnet fsi rust_runtime.fsx out.quod
let t = typeof<Quod.Typed.Ty>.Assembly.GetType("Quod.CodegenRust")
let flags = BindingFlags.NonPublic ||| BindingFlags.Public ||| BindingFlags.Static
let read (name: string) =
    match t.GetProperty(name, flags) with
    | null ->
        match t.GetField(name, flags) with
        | null -> failwithf "no %s" name
        | f -> f.GetValue(null) :?> string
    | p -> p.GetValue(null) :?> string
let quod (s: string) =
    let b = Text.StringBuilder("\"")
    for c in s do
        match c with
        | '\\' -> b.Append("\\\\") |> ignore
        | '"' -> b.Append("\\\"") |> ignore
        | '\n' -> b.Append("\\n") |> ignore
        | '\t' -> b.Append("\\t") |> ignore
        | '\r' -> b.Append("\\r") |> ignore
        | c when int c < 32 || int c > 126 -> failwithf "char %d" (int c)
        | c -> b.Append(c) |> ignore
    b.Append("\"").ToString()
let out = Text.StringBuilder()
for name, fn in [ "runtimeHead", "runtime_head"; "runtimeI64", "runtime_i64"; "runtimeBig", "runtime_big"; "runtimeTail", "runtime_tail" ] do
    out.Append("fn ").Append(fn).Append("() -> string {\n  ").Append(quod (read name)).Append("\n}\n\n") |> ignore
File.WriteAllText(fsi.CommandLineArgs.[1], out.ToString())
