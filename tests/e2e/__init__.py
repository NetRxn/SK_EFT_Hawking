"""Browser assertion support that keeps pytest discovery independent of Playwright."""


def expect(*args, **kwargs):
    from playwright.sync_api import expect as playwright_expect

    return playwright_expect(*args, **kwargs)
