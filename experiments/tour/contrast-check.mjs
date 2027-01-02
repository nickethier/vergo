// Measure computed text contrast on the tour. Exit 1 if any pair is below 4.5:1.
// Usage: node experiments/tour/contrast-check.mjs http://127.0.0.1:8096
const base = process.argv[2] || "http://127.0.0.1:8096";
const pages = ["/", "/?fn=accept&ver=miss", "/?res=bug&step=12", "/?cert=damaged", "/?wal=1&step=12"];

function parse(color) {
  const m = color.match(/rgba?\(([^)]+)\)/);
  if (!m) return null;
  const p = m[1].split(",").map((x) => Number(x.trim()));
  return { r: p[0], g: p[1], b: p[2], a: p.length > 3 ? p[3] : 1 };
}
function lin(c) {
  c /= 255;
  return c <= 0.04045 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4;
}
function lum({ r, g, b }) {
  return 0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b);
}
function over(fg, bg) {
  const a = fg.a;
  return { r: fg.r * a + bg.r * (1 - a), g: fg.g * a + bg.g * (1 - a), b: fg.b * a + bg.b * (1 - a), a: 1 };
}
function ratio(a, b) {
  const L1 = lum(a), L2 = lum(b);
  return (Math.max(L1, L2) + 0.05) / (Math.min(L1, L2) + 0.05);
}

const scan = `(() => {
  const parse = (color) => {
    const m = color.match(/rgba?\\(([^)]+)\\)/);
    if (!m) return null;
    const p = m[1].split(",").map((x) => Number(x.trim()));
    return { r: p[0], g: p[1], b: p[2], a: p.length > 3 ? p[3] : 1 };
  };
  const bgOf = (el) => {
    let n = el;
    let acc = { r: 255, g: 255, b: 255, a: 1 };
    const layers = [];
    while (n && n.nodeType === 1) {
      const s = getComputedStyle(n);
      const c = parse(s.backgroundColor);
      if (c && c.a > 0) layers.push(c);
      n = n.parentElement;
    }
    for (let i = layers.length - 1; i >= 0; i--) {
      const fg = layers[i];
      acc = { r: fg.r * fg.a + acc.r * (1 - fg.a), g: fg.g * fg.a + acc.g * (1 - fg.a), b: fg.b * fg.a + acc.b * (1 - fg.a), a: 1 };
    }
    if (el.closest("svg")) {
      const svg = el.closest("svg");
      const box = el.getBoundingClientRect();
      const hit = [...svg.querySelectorAll("rect")].find((r) => {
        const b = r.getBoundingClientRect();
        return box.left >= b.left - 1 && box.right <= b.right + 1 && box.top >= b.top - 1 && box.bottom <= b.bottom + 1;
      });
      if (hit) {
        const fill = parse(getComputedStyle(hit).fill);
        if (fill) return fill;
      }
    }
    return acc;
  };
  const out = [];
  const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
  while (walker.nextNode()) {
    const text = walker.currentNode.textContent.trim();
    if (!text) continue;
    const el = walker.currentNode.parentElement;
    if (!el || el.closest("script, style")) continue;
    const s = getComputedStyle(el);
    if (s.display === "none" || s.visibility === "hidden" || Number(s.opacity) === 0) continue;
    let hidden = false;
    for (let n = el; n; n = n.parentElement) {
      const cs = getComputedStyle(n);
      if (cs.display === "none" || cs.visibility === "hidden") { hidden = true; break; }
    }
    if (hidden) continue;
    const fg = parse(el.closest("svg") ? s.fill : s.color);
    if (!fg) continue;
    out.push({ text: text.slice(0, 48), fg, bg: bgOf(el) });
  }
  return out;
})()`;

async function cdp() {
  const port = process.env.CDP_PORT || "9223";
  const targets = await (await fetch(`http://127.0.0.1:${port}/json/list`)).json();
  const page = targets.find((t) => t.type === "page") || targets[0];
  const ws = new WebSocket(page.webSocketDebuggerUrl);
  await new Promise((res, rej) => { ws.onopen = res; ws.onerror = rej; });
  let id = 0;
  const pending = new Map();
  ws.onmessage = (ev) => {
    const msg = JSON.parse(ev.data);
    if (msg.id && pending.has(msg.id)) {
      const p = pending.get(msg.id);
      pending.delete(msg.id);
      if (msg.error) p.rej(new Error(JSON.stringify(msg.error)));
      else p.res(msg.result);
    }
  };
  const send = (method, params = {}) => new Promise((res, rej) => {
    const n = ++id;
    pending.set(n, { res, rej });
    ws.send(JSON.stringify({ id: n, method, params }));
  });
  return { send, ws };
}

const { send, ws } = await cdp();
await send("Page.enable");
await send("Runtime.enable");
let min = Infinity;
const fails = [];
let checked = 0;
for (const theme of ["light", "dark"]) {
  await send("Emulation.setEmulatedMedia", { features: [{ name: "prefers-color-scheme", value: theme }] });
  for (const width of [1280, 390]) {
    await send("Emulation.setDeviceMetricsOverride", { width, height: width === 390 ? 844 : 900, deviceScaleFactor: 1, mobile: width === 390 });
    for (const path of pages) {
      await send("Page.navigate", { url: base + path });
      await new Promise((r) => setTimeout(r, 450));
      await send("Runtime.evaluate", { expression: "document.querySelectorAll('details').forEach(d => d.open = true)" });
      const rows = (await send("Runtime.evaluate", { expression: scan, returnByValue: true })).result.value;
      for (const row of rows) {
        const fg = row.fg.a < 1 ? over(row.fg, row.bg) : row.fg;
        const r = ratio(fg, row.bg);
        checked++;
        if (r < min) min = r;
        if (r < 4.5) fails.push({ theme, width, path, text: row.text, ratio: Number(r.toFixed(2)) });
      }
    }
  }
}
ws.close();
console.log(JSON.stringify({ checked, min: Number(min.toFixed(2)), fails: fails.slice(0, 30), failCount: fails.length }, null, 2));
if (fails.length) process.exit(1);
