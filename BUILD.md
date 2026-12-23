# Rebuild the preprint

The source loads the [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This is an independent manuscript. The style does not imply submission, acceptance or endorsement.

Use the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) beside [paper.tex](paper.tex). The release excludes this third-party file. Use the pinned URL or supply `--fetch-style` as shown below. Preserve LF line endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The upstream file retains its own notices. The MIT terms in STYLE-LICENSE apply to [build.py](build.py), [check_pdf.py](check_pdf.py) and the blank starter. They do not cover the official style or paper.

The tested engine is Tectonic 0.17.0. Install Tectonic on PATH and use Python 3.11 or newer. In the manuscript directory run the following commands.

~~~sh
python -m pip install -r requirements.txt
python -B build.py paper.tex --fetch-style
python -B check_pdf.py paper.pdf
~~~

Tectonic fetches missing TeX components on first use. Run `python -B build.py paper.tex --cached` to use a populated cache offline. The script puts intermediate files in a fresh, automatically disposed build directory. A failed build does not replace the previous PDF. Check any TeX warnings and inspect each page, especially wide equations, proofs, figures, citations and page breaks. The checker tests common PDF problems and cannot validate the mathematics or all visible text.

The explicit download option verifies the file before saving it and leaves existing files in place. All builds check the digest. The PDF checks use the two Python packages listed in [requirements.txt](requirements.txt). The finite verifier does not use them. To keep the release manifest intact, pass `--output rebuilt.pdf` and check that copy with `python -B check_pdf.py rebuilt.pdf`.

The release uses Tectonic 0.17.0 with a default `SOURCE_DATE_EPOCH` of 1797984000 for reproducible timestamps. Different engines, TeX bundles or environment overrides can affect the PDF bytes. Compare the distributed files against [SHA256SUMS](SHA256SUMS) before rebuilding. The reference PDF has 34 US Letter pages. See the [project README](README.md) for the proof checks, data provenance and licenses.
