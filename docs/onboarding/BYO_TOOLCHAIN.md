# Bring your own toolchain

Use whatever gets you to a correct proof. The requirements in
[CONTRIBUTING.md](../../CONTRIBUTING.md#what-a-proof-needs) are the same for every
toolchain, and they are checked by the Lean build and the validation scripts.

| Lane | Setup | Good for |
| :--- | :--- | :--- |
| [An editor](#an-editor) | Minutes | A first contribution with the least to set up |
| [Claude Code with the in-repo plugin](#claude-code-with-the-in-repo-plugin) | About 15 minutes, once | Running the project's own commands and review agents |
| [Other agent command lines](#other-agent-command-lines) | Minutes | Teams with their own setup |
| [Chat assistants](#chat-assistants) | None | Planning and review, not building |

## An editor

Follow [Lane 1 of the quickstart](QUICKSTART.md#lane-1-lean-only-start-here), install the
Lean 4 extension for VS Code, and open the `lean/` folder. It is a standard Lean project.

## Claude Code with the in-repo plugin

The repository ships the `skeft-qa` plugin in
[`.claude/plugins/skeft-qa/`](../../.claude/plugins/skeft-qa/README.md): review agents,
commands and session hooks. Cloning the repository doesn't turn it on, because a plugin
with hooks should never start by itself. To turn it on, run these from the repository root
and then restart Claude Code:

```bash
claude plugin marketplace add ./
claude plugin install skeft-qa@skeft-local --scope local
```

`/skeft-qa:frontier` then lists the open assumptions and the routes already ruled out. The
[harness guide](../dev-loops/HARNESS_GUIDE.md) covers the rest. Agents working in this
repository also read [`CLAUDE.md`](../../CLAUDE.md), which describes the maintainers'
machines as well as the project's rules. Two sections don't apply to your computer: skip
the one about stopping Lean servers at the start of a session, and the ones about shared
Lean slots.

**Live goal state (optional).** The
[`lean-lsp-mcp`](https://github.com/oOo0oOo/lean-lsp-mcp) server lets an agent see the
goal at any point in a proof without a full build. Build the module you are working on
first, then run this from the repository root:

```bash
claude mcp add lean-lsp -- uvx lean-lsp-mcp --lean-project-path "$PWD/lean"
```

**Web research (optional).** The plugin blocks web requests that contain private details
you list. Run `.claude/plugins/skeft-qa/scripts/install_egress_denylist.sh` and fill in
the marked rows before you use an agent that searches the web.

## Other agent command lines

Everything a contribution needs is plain files and commands.

- **Point your agent at** [CONTRIBUTING.md](../../CONTRIBUTING.md), the
  [atlas heatmap](../ATLAS_HEATMAP.md) and the source of the module you are changing.
- **The loop** is edit, `lake build SKEFTHawking.<Module>`, repeat. The Lean server above
  works with any client that supports MCP.
- **The checks** are the ones in
  [Check your change](../../CONTRIBUTING.md#check-your-change).
- **Keep it away from dead ends.** An agent that retries a refuted statement burns its
  budget on a goal that can't be closed. The refuted ones are marked `OBSTRUCTION` in
  [`lean/atlas_view.json`](../../lean/atlas_view.json), and other settled routes are in
  [`SETTLED_FORKS.md`](../dev-loops/SETTLED_FORKS.md).

## Chat assistants

Without access to files these can't build or check a proof, but they are useful for
planning and review. Paste in the atlas heatmap and the source of a module, work out a
strategy, then carry it out in one of the other lanes.

## Two rules for every lane

However the proof was made, it must not raise `maxHeartbeats` in a proof, and it must not
add an `axiom` without a maintainer's agreement.
