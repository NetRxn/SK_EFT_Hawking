"""Phase 3 — Paper Provenance tab: the sentence-level chain-of-backing inspector
(Datastar SSE). Real-corpus cases only read; writer controls are exercised solely
against the independent disposable dummy-paper server."""
from __future__ import annotations

import json

import pytest
from tests.e2e import expect


@pytest.mark.e2e
def test_paper_selector_present(page, dashboard_url):
    page.goto(f"{dashboard_url}/?tab=paper", wait_until="load")
    sel = page.locator("#pp-wrap select").first
    expect(sel).to_be_visible()
    assert sel.locator("option").count() > 10


@pytest.mark.e2e
def test_selecting_paper_loads_prose(page, console_errors, dashboard_url):
    page.goto(f"{dashboard_url}/?tab=paper", wait_until="load")
    page.locator("#pp-wrap select").first.select_option("D1")
    # Banner + prose body morph in via /api/papers/D1/provenance SSE.
    page.wait_for_function(
        "() => (document.getElementById('pp-banner-title-block')?.textContent || '').trim().length > 5",
        timeout=20000,
    )
    expect(page.locator("#pp-banner-title-block")).to_contain_text("Hawking")
    assert len(page.locator("#pp-paper-body").inner_text().strip()) > 100
    assert console_errors == [], console_errors


@pytest.mark.e2e
def test_sentence_controls_persist_only_to_dummy_papers(
        page, console_errors, dummy_paper_dashboard):
    fixture = dummy_paper_dashboard
    url, root = fixture["url"], fixture["root"]
    sid = fixture["sentences"]["paper_a"]
    other_sid = fixture["sentences"]["paper_b"]
    a, b = root / "papers" / "paper_a", root / "papers" / "paper_b"
    original_b = (b / "prose_state.json").read_bytes()
    outside = root / "outside_claims.json"
    outside_before = outside.read_bytes()
    page.goto(url + "/?tab=paper&paper=paper_a", wait_until="load")
    expect(page.locator("#pp-paper-body .pp-sentence")).to_have_count(1)
    page.locator("#pp-paper-body .pp-sentence").click()
    expect(page.locator("#pp-sentence-inspector .pp-state-btn")).to_have_count(4)

    writes = 0

    def verify(action, state):
        nonlocal writes
        with page.expect_response(lambda response: response.request.method == "POST"
                                  and response.url.endswith("/verify")) as pending:
            action()
        response = pending.value
        assert response.status == 200
        assert response.request.post_data_json == {"state": state, "actor": "user:dashboard"}
        assert response.json()["ok"] is True
        expect(page.locator(f"#pp-paper-body .pp-sentence--{state}")).to_be_visible()
        saved = json.loads((a / "prose_state.json").read_text())
        assert saved["sentences"][sid]["human_state"] == "human_" + state
        assert not (a / "prose_state.json").is_symlink()
        assert (b / "prose_state.json").read_bytes() == original_b
        writes += 1
        audit = [json.loads(line) for line in (a / "audit_log.jsonl").read_text().splitlines()]
        assert len(audit) == writes
        assert audit[-1]["meta"]["target_id"] == sid
        assert audit[-1]["meta"]["new_state"] == "human_" + state

    for state in ("verified", "interpretive", "needs_fix", "needs_recheck"):
        verify(lambda state=state: page.locator(f".pp-state-btn--{state}").click(), state)
    for key, state in (("v", "verified"), ("i", "interpretive"), ("r", "needs_recheck")):
        expect(page.locator("#pp-paper-body .pp-sentence--active")).to_be_visible()
        verify(lambda key=key: page.keyboard.press(key), state)

    # Keys that belong to the browser or to a text field must not write a state.
    posts = []
    page.on("request", lambda r: posts.append(r.url) if r.method == "POST" else None)
    page.evaluate('''() => {
        const send = (target, init) => target.dispatchEvent(
            new KeyboardEvent('keydown', {bubbles: true, cancelable: true, ...init}));
        for (const mod of ['ctrlKey', 'metaKey', 'altKey', 'repeat'])
            send(document.body, {key: 'r', [mod]: true});
        for (const tag of ['input', 'textarea', 'select']) {
            const field = document.body.appendChild(document.createElement(tag));
            send(field, {key: 'v'});
            field.remove();
        }
        send(document.body, {key: 'x'});
    }''')
    page.wait_for_timeout(500)
    assert posts == []
    assert len((a / "audit_log.jsonl").read_text().splitlines()) == writes

    page.once("dialog", lambda dialog: dialog.accept("verified"))
    with page.expect_response(lambda response: response.request.method == "POST"
                              and response.url.endswith("/propagate")) as pending:
        page.locator(".pp-cluster-banner__btn").click()
    propagated = pending.value
    assert propagated.status == 200
    assert propagated.request.post_data_json == {
        "state": "verified", "source_sentence": sid, "actor": "user:dashboard"}
    assert propagated.json()["propagated_count"] == 1
    assert propagated.json()["failed_count"] == 0
    other = json.loads((b / "prose_state.json").read_text())
    assert other["sentences"][other_sid]["human_state"] == "human_verified"
    assert len((b / "audit_log.jsonl").read_text().splitlines()) == 1
    assert len((a / "audit_log.jsonl").read_text().splitlines()) == 7
    page.reload(wait_until="load")
    expect(page.locator("#pp-paper-body .pp-sentence--needs_recheck")).to_be_visible()

    unsafe = page.request.get(url + "/api/papers/paper_unsafe/provenance")
    assert unsafe.status == 404 and "OUTSIDE_DUMMY_MARKER" not in unsafe.text()
    escaped_sid = fixture["sentences"]["paper_escape"]
    refused = page.request.post(url + f"/api/papers/paper_escape/sentences/{escaped_sid}/verify",
                                data={"state": "verified", "actor": "user:dummy_browser"})
    assert refused.status == 400
    assert "prerequisite" in refused.json()["stderr"]
    assert outside.read_bytes() == outside_before
    escaped = root / "papers" / "paper_escape"
    assert (escaped / "audit_log.jsonl").read_bytes() == b""
    assert not list(escaped.glob("*.lock"))
    assert console_errors == [], console_errors


@pytest.mark.e2e
def test_keys_pressed_during_a_slow_save_do_not_cancel_it(page, console_errors, dummy_paper_dashboard):
    """All shortcuts share one element, and Datastar cancels an element's earlier request."""
    import time

    url, root = dummy_paper_dashboard["url"], dummy_paper_dashboard["root"]
    sid = dummy_paper_dashboard["sentences"]["paper_a"]
    paper = root / "papers" / "paper_a"
    page.goto(url + "/?tab=paper&paper=paper_a", wait_until="load")
    page.locator("#pp-paper-body .pp-sentence").click()
    expect(page.locator("#pp-sentence-inspector .pp-state-btn")).to_have_count(4)
    before = len((paper / "audit_log.jsonl").read_text().splitlines())

    seen, failed = [], []

    def slow(route):
        time.sleep(0.7)
        route.continue_()

    page.route("**/verify", slow)
    page.on("requestfinished", lambda r: seen.append((r.method, r.url)) if "/api/papers/" in r.url else None)
    page.on("requestfailed", lambda r: failed.append((r.method, r.url)))
    with page.expect_response(lambda r: "nav=next" in r.url, timeout=15000):
        page.keyboard.press("v")
        page.keyboard.press("i")
        page.keyboard.press("ArrowRight")
    page.wait_for_timeout(500)

    assert failed == []
    assert [method for method, _ in seen] == ["POST", "GET", "POST", "GET", "GET"]
    audit = [json.loads(line) for line in (paper / "audit_log.jsonl").read_text().splitlines()][before:]
    assert [e["meta"]["new_state"] for e in audit] == ["human_verified", "human_interpretive"]
    saved = json.loads((paper / "prose_state.json").read_text())
    assert saved["sentences"][sid]["human_state"] == "human_interpretive"
    assert console_errors == [], console_errors


@pytest.mark.e2e
def test_escape_during_a_slow_save_takes_effect_at_once(page, console_errors, dummy_paper_dashboard):
    """A key after Escape must not ratify the sentence that Escape deselected."""
    import time

    url, root = dummy_paper_dashboard["url"], dummy_paper_dashboard["root"]
    paper = root / "papers" / "paper_a"
    sentence = page.locator("#pp-paper-body .pp-sentence")
    buttons = page.locator("#pp-sentence-inspector .pp-state-btn")
    page.goto(url + "/?tab=paper&paper=paper_a", wait_until="load")
    sentence.click()
    expect(buttons).to_have_count(4)
    before = len((paper / "audit_log.jsonl").read_text().splitlines())
    navigations = []
    page.on("request", lambda r: navigations.append(r.url) if "nav=" in r.url else None)

    def slow(route):
        time.sleep(1)
        route.continue_()

    page.route("**/verify", slow)
    with page.expect_response("**/verify", timeout=15000):
        for key in ("v", "ArrowRight", "Escape", "r"):
            page.keyboard.press(key)
    page.wait_for_timeout(1000)
    audit = [json.loads(line) for line in (paper / "audit_log.jsonl").read_text().splitlines()][before:]
    assert [e["meta"]["new_state"] for e in audit] == ["human_verified"]
    assert navigations == []
    expect(buttons).to_have_count(0)

    sentence.click()
    expect(buttons).to_have_count(4)
    with page.expect_response("**/verify", timeout=15000):
        page.keyboard.press("v")
        page.keyboard.press("Escape")
        sentence.click()
    page.wait_for_timeout(1000)
    expect(buttons).to_have_count(4)
    assert console_errors == [], console_errors


@pytest.mark.e2e
def test_a_page_change_that_never_answers_does_not_block_later_keys(page, dummy_paper_dashboard):
    url = dummy_paper_dashboard["url"]
    page.goto(url + "/?tab=paper&paper=paper_a", wait_until="load")
    page.locator("#pp-paper-body .pp-sentence").click()
    expect(page.locator("#pp-sentence-inspector .pp-state-btn")).to_have_count(4)
    page.route("**/provenance?nav=next*", lambda route: None)
    with page.expect_response("**/verify", timeout=10000):
        page.keyboard.press("ArrowRight")
        page.keyboard.press("v")
