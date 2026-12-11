#!/usr/bin/env bash
# Execute staged notebook contents with each kernel in its notebook's directory.
# Imported code and data come from the invoking worktree. Git can invoke this
# script directly, or a shared pre-commit wrapper can invoke it.
set -euo pipefail

# A shared wrapper may already have changed directory to the primary checkout.
# Git exports the linked worktree's GIT_DIR to the hook. Its gitdir backlink
# identifies the checkout even after that directory change.
git_dir=$(git rev-parse --absolute-git-dir)
if [[ -f "$git_dir/gitdir" ]]; then
    IFS= read -r checkout_gitfile < "$git_dir/gitdir"
    if [[ "$checkout_gitfile" != /* ]]; then
        checkout_gitfile="$git_dir/$checkout_gitfile"
    fi
    cd "${checkout_gitfile%/*}"
else
    repo_root=$(git rev-parse --show-toplevel)
    cd "$repo_root"
fi

scratch=$(mktemp -d "${TMPDIR:-/tmp}/skeft-notebooks.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
# Treat a rename as a deletion plus an addition. Only the destination executes.
git diff --cached --no-renames --name-only -z --diff-filter=AMT -- '*.ipynb' > "$scratch/staged"
[[ -s "$scratch/staged" ]] || exit 0

# A shared editable install can point to a different checkout. Keep user
# imports available after this root, including when the kernel cwd is nested.
# A custom kernelspec can explicitly override this environment variable.
export PYTHONPATH="$PWD${PYTHONPATH:+:$PYTHONPATH}"

failed=0
while IFS= read -r -d '' nb; do
    printf 'Executing staged notebook %q ... ' "$nb"
    path="./$nb"
    if git cat-file blob ":0:$nb" | (
        cd "${path%/*}" && uv run jupyter nbconvert --to notebook --execute \
            --stdin --stdout --ExecutePreprocessor.timeout=120
    ) > /dev/null 2> "$scratch/diagnostic"; then
        echo "OK"
    else
        echo "FAILED"
        tail -n 20 "$scratch/diagnostic" >&2
        failed=1
    fi
done < "$scratch/staged"

exit "$failed"
