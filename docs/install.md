# Installing Quodlang

With Python on your machine:

```bash
pip install quodlang
```

You get the `quod` command (z3 is inside, and what Quod generates does not need the package), for Windows x64, macOS on Apple silicon and
Linux x64 (glibc 2.35 or later: Ubuntu 22.04, Debian 12). Start with `quod start`, which writes a small rule with a mistake in it and says what to do,
then write [your first rule](first-rule.md).

Without Python: [download the package for your system](https://github.com/quod-lang/quodlang/releases/latest) (Windows x64, Linux x64,
macOS on Apple silicon), unpack it, and run `quod` from that folder: z3 is next to it, nothing else
to install. `quod` is not on your `PATH`: from the unpacked folder, run `./quod` (`.\quod` in PowerShell), or add the folder to your `PATH`. The `examples/` below are in the package. On macOS the binaries are not signed: run `xattr -d com.apple.quarantine quod z3` in
the folder first.

```bash
./quod start
./quod check examples/binary_search.quod
./quod build examples/prefix_sums.quod --target python
```

Then write one of your own: [Your first rule](first-rule.md).

From an AI agent, without a shell: `quod mcp` is an MCP server. The [guide](mcp.md) has the configuration for
each agent, and a [section to copy into AGENTS.md](mcp.md#for-the-agent-a-section-for-agentsmd-or-claudemd). We use
Quod with Claude Code and Claude Desktop; if you try it with another agent, [tell us how it went](https://github.com/quod-lang/quodlang/issues).
