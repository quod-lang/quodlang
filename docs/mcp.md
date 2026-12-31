# Quodlang as a tool for AI agents (MCP)

*English · [Français](mcp.fr.md)*

`quod mcp` is a [Model Context Protocol](https://modelcontextprotocol.io) server: an agent checks,
builds and runs Quod programs through it, without a shell, and reads the language reference from
it. It is part of the `quod` binary of the [release](https://github.com/quod-lang/quodlang/releases/latest),
with z3 next to it: nothing else to install.

## Tools

| Tool | What it does |
|---|---|
| `quod_check` | Types, proofs (z3) and completeness of a program given as `source` (its text) or `path`. Returns the diagnostics, with counterexamples, and a summary line that starts with `verified` or `rejected` and ends with the version of quod that answered. Options: `timeout`, `budget`. |
| `quod_build` | Checks, then writes the generated Python, C# or Rust in `output_dir`, or returns it as text when there is none. A file that quod did not generate is never replaced. Only a verified program is built, unless `runtime_checks` is true. |
| `quod_run` | Runs one function on given arguments (JSON numbers, booleans, arrays), checking every assertion, invariant, bound and contract on the way. Returns the result, or the obligation that fails, with its text (and the value returned, for a postcondition). |
| `quod_examples` | Checks, then shows what each contract says on inputs at the edges of its comparisons, with the result of each, for the person who approves it. A program that is not verified has no examples. `function` shows more of them, for one function. |
| `quod_diff` | *New in 1.11.* Says whose result changes between the contracts sealed in `contracts.lock` and the program as it is now, between two versions (`old_path`), or since a version in Git (`git`: `HEAD` for the work not committed, `main` for what the branch changes, `A..B`; `path` may then be a folder): where, what z3 proved of it, and inputs with the two results. `path` is required; `function` looks at one function only; `budget` is in seconds for each question put to z3. It seals nothing, and does not check the code. |
| `quod_reference` | The language reference, or one `section` of it (`Hints and lemmas`, `Contract style`...). Also a resource: `quod://reference`. |

Each tool returns a text for the agent and the same facts as JSON (`structuredContent`).

## Install

With [uv](https://docs.astral.sh/uv/), nothing to install first: the command is `uvx quodlang mcp`. After `pip install quodlang`, it is
`quod mcp`. The configurations below use a release that you unpacked: replace `/path/to/quod` with where it is (`quod.exe` on Windows), or
write `uvx` as the command and `quodlang`, `mcp` as its arguments.

**Claude Code**, with the [plugin](../plugins/quod/README.md): the server, a skill that tells the agent how to use it,
`/quod:prove` for a function of your project, and a guard that keeps the agent from writing `contracts.lock`.

```
/plugin marketplace add quod-lang/quodlang
/plugin install quod@quodlang
```

Or the server alone:

```bash
claude mcp add quod -- uvx quodlang mcp        # or: -- /path/to/quod mcp
```

### Other agents

Quod works with any agent that can start a local MCP server (over stdio). We use it with Claude Code and Claude Desktop, and tried the
plugin in Codex on Windows with a simulated model, not yet with a real one. The configurations of the other clients follow their format, but we have not tried them ourselves: if one needs a change, or works as it is,
[tell us](https://github.com/quod-lang/quodlang/issues). Add the [section for AGENTS.md](#for-the-agent-a-section-for-agentsmd-or-claudemd)
to your project: it tells the agent how to work with Quod, as the skill of the plugin does in Claude Code.

The guard that keeps an agent from sealing a contract is part of the plugin, for Claude Code and Codex. With another agent, start the server with
`--lock` (below), and reserve `contracts.lock` to the people who approve it (CODEOWNERS).

**Clients that read `mcpServers`** (Claude Desktop, Cursor in `.cursor/mcp.json`, Gemini CLI,
a project `.mcp.json`):

```json
{
  "mcpServers": {
    "quod": { "command": "/path/to/quod", "args": ["mcp"] }
  }
}
```

**VS Code**: the [extension](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang), from its version 0.2, starts the server by itself. Without it,
with GitHub Copilot (`.mcp.json` at the root of the project, the format that its
[documentation](https://code.visualstudio.com/docs/agents/reference/mcp-configuration) gives since it replaced `.vscode/mcp.json`):

```json
{
  "mcpServers": {
    "quod": { "type": "stdio", "command": "/path/to/quod", "args": ["mcp"], "tools": ["*"] }
  }
}
```

**Codex**: the [plugin](../plugins/quod/README.md#with-codex) brings the server, the skills and the guards. For the server
alone (`~/.codex/config.toml`):

```toml
[mcp_servers.quod]
command = "/path/to/quod"
args = ["mcp"]
```

The server speaks MCP over stdio (one JSON-RPC message per line). It needs no environment
variable: z3 is found next to `quod` (or in `QUOD_Z3`, then on the `PATH`). A `path` argument is
absolute, or relative to the server's working directory: the one the client starts it in, usually the
project (a file that is not found is reported with that directory).

A check through the server has a **time budget of 60 s** by default, since an agent waits for
the tool call (the command line has 300 s): obligations left when it is used up are reported as
`not-attempted`, not as failures. An agent can ask for more with the `budget` argument, and
`quod mcp --budget 120` changes the default (`--timeout` too, 10 s per obligation).

For a program given by its `path`, the proofs of its imported modules are remembered in `.quod-cache/proofs`
next to it: for `quod_check`, a module that has not changed, nor any module it imports, is not proved again. `quod_build` proves
everything again, so that what it builds comes from a proof made now. `quod_check` takes a
`function` argument to prove one function only, the others taken as proved; the summary says so.

`quod mcp --require-contracts` makes a function without a contract, a `loose` that accepts every result, a lemma
written as a function, or a `requires` that fixes a parameter, an error, so an agent cannot stop at a file that verifies because it states nothing. It is set on the server: the agent has no
argument to turn it off.

`quod mcp --lock path/to/contracts.lock` makes the server read that lock for every program it checks or builds, and refuse one whose
sealed contract differs: the person who starts the server gives the lock, out of the agent's reach. The lock is written with
`quod seal`, a command that the server does not offer (see "Sealed contracts" in the reference). Without `--lock`, a
`contracts.lock` next to the file given as `path` is read. The entries are those of files, by their path from the lock: a program that
does not hold a sealed file is not concerned, and a `source` sent as a draft is compared by the file name it gives. When a lock
applies, the summary line says so: `2 sealed contract(s) unchanged (lock: PATH)`; a refusal names the lock too.

Tool calls run one at a time, while the server keeps reading: `ping`, `tools/list` and the
resources are answered at once, `notifications/cancelled` stops the call it names (z3 is killed,
and no response is sent), and a call that gives a `progressToken` gets progress notifications:
when each function and each completeness check starts and ends, and when a try of the solver has
run for a second (`f: invariant #2, solver, up to 10 s`).

## For the agent: a section for AGENTS.md or CLAUDE.md

Copy it into the instructions file of your project, and adapt the last step.

```markdown
## Quod: proved functions

When asked to write a function in Quod, or a function that must be proved correct:

1. Read the language reference once with `quod_reference`.
2. Write the function with a contract that determines its result: state what the result is
   (bounds, order, membership...), not how to compute it. Declare an intended freedom with
   `loose`; never weaken a contract to make it pass.
3. Call `quod_check` until the summary starts with `verified`. A counterexample gives inputs
   that break the code or the contract: fix one or the other. When the solver gives up without a
   counterexample, add an `assert`, an invariant or a `lemma` (see the reference).
4. Call `quod_build` with, as `output_dir`, the folder of the code that uses the module.
5. Tell me which functions the contracts rely on (the summary lists them under "to review with
   the contracts"), and every `loose`: the proofs show that the code agrees with them, not that
   they say what was meant.
6. If a `contracts.lock` sits next to the code, the contracts it lists are sealed: read them, do
   not weaken them, and do not change their signature or a function they call. When
   `quod_check` refuses a sealed contract, put it back and make the code meet it; if it cannot,
   tell me what is in the way. You may write a stronger contract in place of a sealed one:
   `quod_check` proves that it refines the sealed one and says `proposal`; tell me, and I accept
   it with `quod seal --accept`.
```
