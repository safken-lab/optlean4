#!/usr/bin/env python3
"""Download freely available open-access reference PDFs into papers/pdfs/.

PDFs are saved locally under papers/pdfs/ (gitignored) so contributors can read
the source publications offline without bloating the Git repository.
"""

from __future__ import annotations

import pathlib
import sys
import urllib.error
import urllib.request

OUT_DIR = pathlib.Path(__file__).resolve().parent / "pdfs"

OPEN_ACCESS_PAPERS: dict[str, str] = {
    "boyd2004_convex_optimization.pdf": "https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf",
    "bauschke2010_baillon_haddad.pdf": "https://arxiv.org/pdf/0906.0807.pdf",
    "nesterov2003_introductory_lectures.pdf": "https://hengshuaiyao.github.io/papers/nesterov03.pdf",
    "jaggi2013_frank_wolfe.pdf": "https://proceedings.mlr.press/v28/jaggi13.pdf",
    "korpelevich1976_extragradient.pdf": "https://cs.uwaterloo.ca/~y328yu/classics/extragrad.pdf",
    "chambolle2011_pdhg.pdf": "https://optimization-online.org/wp-content/uploads/2010/06/2646.pdf",
    "boyd2011_admm.pdf": "https://web.stanford.edu/~boyd/papers/pdf/admm_distr_stats.pdf",
    "nesterov2006_cubic_newton.pdf": "https://webdoc.sub.gwdg.de/ebook/serien/e/CORE/dp2003-41.pdf",
    "bottou2018_optml.pdf": "https://leon.bottou.org/publications/pdf/tr-optml-2016.pdf",
    "johnson2013_svrg.pdf": "https://proceedings.neurips.cc/paper/2013/file/ac1dd209cbcc5e5d1c6e28598e8cbbe8-Paper.pdf",
    "defazio2014_saga.pdf": "https://proceedings.neurips.cc/paper_files/paper/2014/file/937964195d6fb3a55cd7cc578165f058-Paper.pdf",
    "nguyen2017_sarah.pdf": "https://proceedings.mlr.press/v70/nguyen17b/nguyen17b.pdf",
    "nemirovski2009_smd.pdf": "https://www2.isye.gatech.edu/~nemirovs/JudLanNemShap.pdf",
    "hazan2016_oco.pdf": "https://arxiv.org/pdf/1909.05207.pdf",
    "duchi2011_adagrad.pdf": "https://jmlr.org/papers/volume12/duchi11a/duchi11a.pdf",
    "reddi2018_amsgrad.pdf": "https://www.satyenkale.com/papers/amsgrad.pdf",
    "gorbunov2020_clipped_sgd.pdf": "https://proceedings.neurips.cc/paper_files/paper/2020/file/abd1c782880cc59759f4112fda0b8f98-Paper.pdf",
    "neri2024_robbins_siegmund.pdf": "https://arxiv.org/pdf/2410.15986.pdf",
    "attouch2013_kl.pdf": "https://bolte.perso.math.cnrs.fr/MPA.pdf",
    "lian2017_dpsgd.pdf": "https://proceedings.neurips.cc/paper_files/paper/2017/file/f75526659f31040afeb61cb7133e4e6d-Paper.pdf",
}


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    failed: list[str] = []
    for filename, url in OPEN_ACCESS_PAPERS.items():
        dest = OUT_DIR / filename
        if dest.exists() and dest.stat().st_size > 0:
            print(f"[skip] {filename} (already downloaded)")
            continue
        print(f"[get ] {filename} <- {url}")
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "OptLean4-PaperFetcher/1.0"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                dest.write_bytes(resp.read())
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            print(f"[warn] failed {filename}: {exc}", file=sys.stderr)
            failed.append(filename)
    print(f"\nDone. Saved to {OUT_DIR} ({len(OPEN_ACCESS_PAPERS) - len(failed)}/{len(OPEN_ACCESS_PAPERS)} succeeded).")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
