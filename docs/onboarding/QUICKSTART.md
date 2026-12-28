# Quickstart: from a clone to a theorem you checked yourself

This takes you from `git clone` to checking a result, and then to a first contribution.
There are two lanes. **Lean only** is enough for any proof contribution and needs no
Python. The **full stack** adds the numerics and the validation suite.

The rules for contributions are in [CONTRIBUTING.md](../../CONTRIBUTING.md). Editors and
agents are covered in [Bring your own toolchain](BYO_TOOLCHAIN.md).

## Lane 1: Lean only (start here)

You need `git`, [`elan`](https://github.com/leanprover/elan) and about 10 GB of free disk
space. Elan installs the Lean version named in
[`lean/lean-toolchain`](../../lean/lean-toolchain).

```bash
git clone --depth 1 https://github.com/NetRxn/SK_EFT_Hawking.git
cd SK_EFT_Hawking/lean
lake exe cache get                                    # prebuilt Mathlib. Don't skip this.
lake build SKEFTHawking.DKMBootstrap.ReceiverKernel   # one module, not the whole library
```

Without the cache, Lake compiles Mathlib from source. With it, the download takes minutes
and this module builds in seconds.

**Check a result.** Save this as `Scratch.lean` in the `lean/` folder:

```lean
import SKEFTHawking.DKMBootstrap.ReceiverKernel

#check SKEFTHawking.DKMBootstrap.receiverKernel_integral
#print axioms SKEFTHawking.DKMBootstrap.receiverKernel_integral
```

Then run `lake env lean Scratch.lean`, or open the `lean/` folder in VS Code with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
and look at the file there.

Lean prints the statement, that the receiver kernel integrates to 1, and every axiom the
proof uses. Here they are Lean's three standard ones: `propext`, `Classical.choice` and
`Quot.sound`. That is the bar for a new proof here, and you have now checked it for one
theorem instead of taking our word for it. Delete `Scratch.lean` when you are
done, because the project's checks treat leftover files as part of your change.

**Work on a module.** Build it first with `lake build SKEFTHawking.<Module>`, then open it
in your editor. You rarely need the whole library. A full `lake build` compiles thousands
of files, takes well over an hour on four cores, and can run out of memory on a 16 GB
machine.

**Pick something to prove.** Read the [atlas heatmap](../ATLAS_HEATMAP.md), which ranks the
open assumptions, then see
[how to claim one](../../CONTRIBUTING.md#how-the-proof-atlas-works). Most of them are hard.
Before you send changes, run `git fetch --unshallow`, because the checks compare your
branch with the history of `main`.

## Lane 2: the full stack

You also need [`uv`](https://docs.astral.sh/uv/), which installs Python 3.14 for you, and
a Rust toolchain from [`rustup`](https://rustup.rs). Installing builds a small Monte Carlo
extension from source.

```bash
cd SK_EFT_Hawking                                      # the repository root
uv sync                                                # Python packages and the extension
uv run python scripts/verify_scope.py --profile lean   # source checks, no Lean build needed
uv run python scripts/verify_scope.py --plan           # list the checks your change needs
uv run python scripts/validate.py --list               # every validation check
```

[Check your change](../../CONTRIBUTING.md#check-your-change) says which checks you can
expect to run outside the maintainers' machines.

If the extension fails to rebuild after you edit `rust/`, run
`PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 uv pip install -e rust/ --force-reinstall --no-deps`.

## What you can skip

| Component | What it is for | You need it if |
| :--- | :--- | :--- |
| Rust | The lattice Monte Carlo extension | you use Lane 2 |
| Docker with Postgres and AGE | An optional database copy of the knowledge graph | you want to query the graph in a database |
| `ARISTOTLE_API_KEY` | An automated theorem prover the maintainers use | never, for a contribution |
| `scripts/provenance_dashboard.py` | A local dashboard on port 8050 | you want to browse sources and claims |
| The Claude Code plugin | Tools for long agent sessions | you want the setup in [the toolchain guide](BYO_TOOLCHAIN.md#claude-code-with-the-in-repo-plugin) |

## Platforms

The project is developed on macOS. Both lanes' commands above also work on Linux. Windows
has not been tried.
