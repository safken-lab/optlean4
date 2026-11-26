# OptLean4 Website & Documentation

This directory contains the static documentation website and guides for **OptLean4**.

## Structure

- `index.html`, `styles.css`, `app.js` — Static documentation portal with light/dark mode, KaTeX math rendering, and an interactive searchable explorer of all 40 modules and 441 theorems.
- `assets/logo.jpeg` — Official OptLean4 logo.
- `data/catalog.json` & `data/catalog.js` — Auto-generated module and theorem catalog extracted from `OptLean4/`.
- `guides/` — Standalone Markdown documentation (`getting-started.md`, `architecture.md`, `mathematical-scope.md`).

## Viewing Locally

Open `docs/index.html` directly in any browser (works over `file://` thanks to `data/catalog.js`), or serve locally:

```sh
python -m http.server 8000 --directory docs
```

## Deploying to GitHub Pages

In your GitHub repository settings, go to **Settings → Pages**, set **Source** to **Deploy from a branch**, select `main` and the `/docs` folder, and save.
