(function () {
  const REPO_BLOB_BASE = "https://github.com/safken-lab/optlean4/blob/main/";
  const root = document.documentElement;
  const savedTheme = localStorage.getItem("optlean4-theme");
  if (savedTheme === "dark" || savedTheme === "light") {
    root.setAttribute("data-theme", savedTheme);
  }

  const themeBtn = document.getElementById("theme-toggle");
  function syncThemeLabel() {
    if (!themeBtn) return;
    const isDark = root.getAttribute("data-theme") === "dark";
    themeBtn.textContent = isDark ? "Light" : "Dark";
  }
  syncThemeLabel();

  if (themeBtn) {
    themeBtn.addEventListener("click", () => {
      const next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
      root.setAttribute("data-theme", next);
      localStorage.setItem("optlean4-theme", next);
      syncThemeLabel();
    });
  }

  document.querySelectorAll(".copy-btn").forEach((btn) => {
    btn.addEventListener("click", async () => {
      const targetId = btn.getAttribute("data-copy");
      const el = document.getElementById(targetId);
      if (!el) return;
      try {
        await navigator.clipboard.writeText(el.textContent.trim());
        const prev = btn.textContent;
        btn.textContent = "Copied";
        setTimeout(() => (btn.textContent = prev), 1400);
      } catch {
        btn.textContent = "Failed";
      }
    });
  });

  const catalog = window.OPTLEAN4_CATALOG;
  if (!catalog) return;

  const statModules = document.getElementById("stat-modules");
  const statTheorems = document.getElementById("stat-theorems");
  const statDefs = document.getElementById("stat-defs");
  const leanBadge = document.getElementById("lean-version-badge");
  if (statModules) statModules.textContent = catalog.moduleCount;
  if (statTheorems) statTheorems.textContent = catalog.theoremCount;
  if (statDefs) statDefs.textContent = catalog.defCount;
  if (leanBadge) leanBadge.textContent = catalog.leanVersion;

  const searchInput = document.getElementById("explorer-search");
  const kindSelect = document.getElementById("explorer-kind");
  const filterContainer = document.getElementById("category-filters");
  const listContainer = document.getElementById("module-list");
  const statusEl = document.getElementById("explorer-status");

  const categories = ["All", ...Array.from(new Set(catalog.modules.map((m) => m.category))).sort()];
  let activeCategory = "All";

  function renderFilterPills() {
    if (!filterContainer) return;
    filterContainer.innerHTML = "";
    categories.forEach((cat) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "filter-pill" + (cat === activeCategory ? " active" : "");
      btn.textContent = cat;
      btn.addEventListener("click", () => {
        activeCategory = cat;
        renderFilterPills();
        renderModules();
      });
      filterContainer.appendChild(btn);
    });
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function renderModules() {
    if (!listContainer) return;
    const q = (searchInput ? searchInput.value : "").trim().toLowerCase();
    const kind = kindSelect ? kindSelect.value : "all";

    let matchedModules = 0;
    let matchedDecls = 0;
    const fragments = [];

    catalog.modules.forEach((mod) => {
      if (activeCategory !== "All" && mod.category !== activeCategory) return;

      const filteredDecls = (mod.declarations || []).filter((d) => {
        if (kind === "theorem" && d.kind !== "theorem") return false;
        if (kind === "def" && d.kind === "theorem") return false;
        if (!q) return true;
        return (
          d.name.toLowerCase().includes(q) ||
          (d.doc && d.doc.toLowerCase().includes(q)) ||
          mod.module.toLowerCase().includes(q)
        );
      });

      const modMatchesSelf =
        !q ||
        mod.module.toLowerCase().includes(q) ||
        (mod.summary && mod.summary.toLowerCase().includes(q));

      if (filteredDecls.length === 0 && !(modMatchesSelf && kind === "all")) return;

      matchedModules += 1;
      matchedDecls += filteredDecls.length;

      const autoOpen = Boolean(q);
      const summaryLine = (mod.summary || "").replace(/^#\s*/, "");
      const fileUrl = mod.path ? REPO_BLOB_BASE + encodeURI(mod.path) : "";

      const declHtml = filteredDecls
        .map((d) => {
          const lineLink = fileUrl
            ? `<a class="decl-line" href="${fileUrl}#L${d.line}" target="_blank" rel="noopener">L${d.line}</a>`
            : `<span class="decl-line">L${d.line}</span>`;
          return `
          <div class="decl-row">
            <div class="decl-top">
              <span class="decl-name">${escapeHtml(d.name)}</span>
              <span class="decl-right">
                <span class="decl-kind ${escapeHtml(d.kind)}">${escapeHtml(d.kind)}</span>
                ${lineLink}
              </span>
            </div>
            ${d.doc ? `<p class="decl-doc">${escapeHtml(d.doc)}</p>` : ""}
          </div>`;
        })
        .join("");

      const sourceLink = fileUrl
        ? `<a class="module-source-link" href="${fileUrl}" target="_blank" rel="noopener">source ↗</a>`
        : "";

      fragments.push(`
        <article class="module-item${autoOpen ? " open" : ""}">
          <button type="button" class="module-header" aria-expanded="${autoOpen}">
            <span class="module-name">${escapeHtml(mod.module)}</span>
            <span class="module-meta">
              <span>${escapeHtml(mod.category)}</span>
              <span>·</span>
              <span>${mod.theoremCount} thm</span>
              <span>·</span>
              <span>${mod.defCount} def</span>
            </span>
          </button>
          <div class="module-body">
            ${summaryLine ? `<p class="module-summary">${escapeHtml(summaryLine)}${sourceLink}</p>` : sourceLink ? `<p class="module-summary">${sourceLink}</p>` : ""}
            <div class="decl-list">${declHtml}</div>
          </div>
        </article>
      `);
    });

    listContainer.innerHTML =
      fragments.length > 0
        ? fragments.join("")
        : `<p class="empty-state">No matching modules or declarations.</p>`;

    if (statusEl) {
      statusEl.textContent = `${matchedModules} modules · ${matchedDecls} declarations`;
    }

    listContainer.querySelectorAll(".module-header").forEach((header) => {
      header.addEventListener("click", () => {
        const item = header.closest(".module-item");
        if (!item) return;
        const isOpen = item.classList.toggle("open");
        header.setAttribute("aria-expanded", String(isOpen));
      });
    });
  }

  if (searchInput) searchInput.addEventListener("input", renderModules);
  if (kindSelect) kindSelect.addEventListener("change", renderModules);

  renderFilterPills();
  renderModules();
})();
