"""Requests that the source fetcher sends to outside sites identify no person."""
from __future__ import annotations

import sys
from pathlib import Path

import httpx

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))

import back_fill_primary_sources as fetcher  # noqa: E402


def test_requests_carry_only_the_generic_client_name(monkeypatch, tmp_path):
    sent = []

    def answer(request):
        sent.append(request)
        return httpx.Response(200, content=b"%PDF-1.4")

    real_client = httpx.Client
    monkeypatch.setattr(
        httpx, "Client",
        lambda **kw: real_client(transport=httpx.MockTransport(answer), **kw),
    )
    monkeypatch.setattr(fetcher, "PROJECT_ROOT", tmp_path)
    monkeypatch.setattr(fetcher, "LIT_SEARCH", tmp_path)
    entry = fetcher.Entry("Key2020", "Phase-0", False, "2001.00001", None, False, "registry")
    fetcher.run_fetch([entry], fetcher.Sidecar(tmp_path / "state.json"), sleep_s=0)

    assert [r.headers["user-agent"] for r in sent] == ["primary-source-cache/1.0"]
    assert not any("@" in v for r in sent for v in r.headers.values())
    assert "from" not in sent[0].headers
