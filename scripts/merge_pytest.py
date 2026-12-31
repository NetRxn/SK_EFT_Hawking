"""Require evidence from each selected pytest target during scoped verification."""

from pathlib import Path


def pytest_configure(config):
    config.pluginmanager.register(_Coverage(config), "scoped-merge-coverage")


class _Coverage:
    def __init__(self, config):
        self.targets = set(config.args)
        # A passing sibling must not conceal a changed file that now collects zero cases.
        for arg in config.args:
            directory = Path(arg)
            if directory.is_dir():
                self.targets.update(p.as_posix() for p in directory.rglob("test_*.py"))
        self.skipped = set()

    def pytest_collectreport(self, report):
        if report.skipped:
            self.skipped.add(report.nodeid)

    def pytest_itemcollected(self, item):
        # A named test expands to one node per parameter or parametrized
        # fixture. Measure every variant, even if later deselected.
        original = getattr(item, "originalname", None)
        if original and item.name != original:
            target = f"{item.parent.nodeid}::{original}"
            if target in item.config.args:
                self.targets.discard(target)
                self.targets.add(item.nodeid)

    def pytest_runtest_logreport(self, report):
        if report.skipped:
            self.skipped.add(report.nodeid)
        if report.when == "call" and report.passed:
            # A file, directory or class may be the explicit target.
            parts = report.nodeid.split("::")
            self.targets.difference_update(p.as_posix() for p in Path(parts[0]).parents)
            for end in range(1, len(parts) + 1):
                self.targets.discard("::".join(parts[:end]))

    def pytest_sessionfinish(self, session, exitstatus):
        missing = self.targets
        if exitstatus == 0 and (missing or self.skipped):
            print("Explicit review required. Unmeasured pytest inputs:",
                  ", ".join(sorted(missing | self.skipped)))
            session.exitstatus = 1
