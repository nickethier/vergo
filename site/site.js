// Colors and copy buttons for code blocks. The pages read fine without this file.
{
  const escape = s => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  const mark = (name, s) => `<span class="${name}">${s}</span>`;
  const go = /(\/\/.*)|("[^"\n]*")|\b(package|import|func|return|if|for|range|select|case|defer|var|type|struct|map|string|error|nil|any|int|int64|uint64|bool|true|false)\b/g;
  const quint = /(\/\/.*)|("[^"\n]*")|\b(module|var|val|pure|def|action|nondet|all|any|if|else|and|or|int|str|bool|true|false|Set|List)\b/g;
  const words = (s, pattern) => s.replace(pattern, (m, comment, string) => mark(comment ? "c" : string ? "s" : "k", m));
  const color = {
    go: s => words(s, go),
    quint: s => words(s, quint),
    console: s => s
      .replace(/^\$ .*$/gm, m => mark("k", m))
      .replace(/^( +)(broken|proved|passed)(?= )/gm, (_, space, word) => space + mark(word === "broken" ? "bad" : "good", word))
      .replace(/^[✓✗]|&lt;-- they differ here$/gm, m => mark(m === "✓" ? "good" : "bad", m)),
    yaml: s => s.replace(/^( *(?:- )?)([\w-]+:)/gm, (_, space, key) => space + mark("k", key)).replace(/#.*$/gm, m => mark("c", m)),
  };
  for (const code of document.querySelectorAll("pre code[data-lang]")) {
    const text = code.textContent, lang = code.dataset.lang;
    if (color[lang]) code.innerHTML = color[lang](escape(text));
    const block = code.closest(".block");
    if (!block || !navigator.clipboard) continue;
    const button = document.createElement("button");
    button.className = "copy";
    button.type = "button";
    button.textContent = "Copy";
    button.onclick = async () => {
      try {
        await navigator.clipboard.writeText(text.trim() + "\n");
        button.textContent = "Copied";
      } catch {
        button.textContent = "Not copied";
      }
      setTimeout(() => { button.textContent = "Copy"; }, 1500);
    };
    block.append(button);
  }
}

// The picture of inputs on the home page. Each square calls the page function
// from the guide with total = 25.
const map = document.getElementById("map");
if (map) {
  const total = 25, sizes = 20, pages = 10;
  const tested = (size, page) => size === 10 && (page === 0 || page === 2);
  const first = (size, page) => [page * size, Math.min(page * size + size, total)];
  const clamped = (size, page) => {
    const start = Math.min(page * size, total);
    return [start, Math.min(start + size, total)];
  };
  const versions = {
    first: { bounds: first, say: map.dataset.first, title: map.dataset.firstTitle },
    second: { bounds: clamped, say: map.dataset.second, title: map.dataset.secondTitle },
    // The final code returns the same bounds as the second for these inputs.
    final: { bounds: clamped, say: map.dataset.final, title: map.dataset.finalTitle },
  };
  const say = document.getElementById("say");
  let version = versions.first;
  for (let page = 0; page < pages; page++)
    for (let size = 1; size <= sizes; size++) {
      const cell = document.createElement("i");
      cell.dataset.size = size;
      cell.dataset.page = page;
      map.append(cell);
    }
  const draw = () => {
    let broken = 0;
    for (const cell of map.children) {
      const size = +cell.dataset.size, page = +cell.dataset.page;
      const [start, end] = version.bounds(size, page);
      const bad = start > end;
      broken += bad;
      cell.className = tested(size, page) ? "t" : bad ? "x" : "";
    }
    map.setAttribute("aria-label", `${pages * sizes} inputs with a total of 25. Two are tested and pass. ${broken} break the rule.`);
    say.textContent = version.say;
    document.getElementById("finding").textContent = version.title;
  };
  map.onpointerover = event => {
    const { size, page } = event.target.dataset;
    if (!size) return;
    const [start, end] = version.bounds(+size, +page);
    say.textContent = `Page(25, ${size}, ${page}) returns ${start}, ${end}. ` +
      (start > end ? `The page starts after it ends, so items[${start}:${end}] panics.` :
        tested(+size, +page) ? "This is one of the two inputs that the test tries." : "That is inside the list.");
  };
  map.onpointerleave = () => { say.textContent = version.say; };
  const buttons = document.querySelectorAll(".tabs button");
  for (const button of buttons)
    button.onclick = () => {
      version = versions[button.dataset.version];
      for (const other of buttons) other.setAttribute("aria-pressed", other === button);
      draw();
    };
  draw();
}
