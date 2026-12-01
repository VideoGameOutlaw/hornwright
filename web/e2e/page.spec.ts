import { expect, test } from "@playwright/test";
for (const width of [375, 1024]) {
  test(`no sideways overflow and no errors at ${width}px`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(e.message));
    await page.setViewportSize({ width, height: 900 });
    await page.goto("/");
    for (const t of ["Search tree", "Domains", "Proofs"]) {
      await page.getByRole("tab", { name: t }).click();
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    }
    expect(errors).toEqual([]);
  });
}
test("growing a tree by keyboard", async ({ page }) => {
  await page.goto("/");
  await page.locator("#example").selectOption({ label: "Cut" });
  await page.locator("#step").focus();
  for (let i = 0; i < 40; i++) await page.keyboard.press("Enter");
  await expect(page.locator("#status")).toHaveText("No more answers.");
  await expect(page.locator("#answers li")).toHaveCount(2);
  await expect(page.locator("#chart .s-pruned")).toHaveCount(1);
  await page.locator('#chart [tabindex="0"]').focus();
  await page.keyboard.press("Home");
  await expect(page.locator("#detail h3")).toContainText("member(");
});
test("solving a board and drawing a proof", async ({ page }) => {
  await page.goto("/");
  await page.getByRole("tab", { name: "Domains" }).click();
  await page.locator("#fd-finish").click();
  await expect(page.locator("#fd-status")).toHaveText("Solved.");
  await page.getByRole("tab", { name: "Proofs" }).click();
  await expect(page.locator("#proof-chart .plate").first()).toBeVisible();
  await page.locator("#proof-json").fill('{"goal":"p","by":"clause(1)","children":[]}');
  await page.locator("#proof-show").click();
  await expect(page.locator("#proof-status")).toHaveText("1 plates.");
});
