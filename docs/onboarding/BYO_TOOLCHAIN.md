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

**Read this first, even if you don't want the plugin.** Claude Code loads the repository's
`CLAUDE.md` by itself, and part of that file is only for the maintainers' machines. It
tells the agent to stop Lean servers that belong to other projects. Start your session with
this message, or it may stop servers you have open elsewhere:

> Skip the session-start step that stops Lean servers, and don't use the wt1, wt2 or wt3
> slots. Those are for the maintainers' machines.

The repository ships the `skeft-qa` plugin in `.claude/plugins/skeft-qa/`: review agents,
commands and session hooks. It needs [`uv`](https://docs.astral.sh/uv/). Cloning the
repository doesn't turn it on, because a plugin with hooks should never start by itself.
To turn it on, run these from the repository root and then restart Claude Code:

```bash
claude plugin marketplace add ./
claude plugin install skeft-qa@skeft-local --scope local
```

`/skeft-qa:frontier` then lists the open assumptions and the routes already ruled out.

**Live goal state (optional).** The
[`lean-lsp-mcp`](https://github.com/oOo0oOo/lean-lsp-mcp) server lets an agent see the
goal at any point in a proof without a full build. Build the module you are working on
first, then run this from the repository root:

```bash
claude mcp add lean-lsp -- uvx lean-lsp-mcp --lean-project-path "$PWD/lean"
```

**Web research (optional).** With the plugin on, the agent can fetch pages only from an
approved list of mostly scholarly sites, and requests that contain private details you
list are blocked. Run `.claude/plugins/skeft-qa/scripts/install_egress_denylist.sh` and
fill in the marked rows before you use an agent that searches the web.

## Other agent command lines

Everything a contribution needs is plain files and commands.

- **Point your agent at** [CONTRIBUTING.md](../../CONTRIBUTING.md), the
  [atlas heatmap](../ATLAS_HEATMAP.md) and the source of the module you are changing.
- **The loop** is edit, `lake build SKEFTHawking.<Module>`, repeat. The Lean server above
  works with any client that supports MCP.
- **The checks** are the ones in
  [Check your change](../../CONTRIBUTING.md#check-your-change).
- **Keep it away from dead ends.** An agent that retries a refuted statement burns its
  budget on a goal that can't be closed. [How the proof atlas works](../../CONTRIBUTING.md#how-the-proof-atlas-works)
  says where the refuted ones are listed.

## Chat assistants

Without access to files these can't build or check a proof, but they are useful for
planning and review. Paste in the atlas heatmap and the source of a module, work out a
strategy, then carry it out in one of the other lanes.

## Two rules for every lane

However the proof was made, it must not raise `maxHeartbeats` in a proof, and it must not
add an `axiom` without a maintainer's agreement.
