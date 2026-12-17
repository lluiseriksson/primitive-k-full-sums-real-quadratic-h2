# Primitive k-full sums in real quadratic rings of class number two

**Lluis Eriksson**

[![CI](https://github.com/lluiseriksson/primitive-k-full-sums-real-quadratic-h2/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/primitive-k-full-sums-real-quadratic-h2/actions/workflows/ci.yml)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Concordance](STATEMENT_CONCORDANCE.md) · [Cycle transcript](verify/cycles.txt) · [Search results](verify/results.txt) · [Lean audit](verify/axioms.txt) · [Endpoints](verify/endpoints.txt) · [Manifest](SHA256SUMS)

## Main result

The first five fundamental discriminants with wide class number two are **40, 60, 65, 85 and 104**. The [signed cycle transcript](verify/cycles.txt) covers every eligible discriminant through 120. Both 105 and 120 have wide class number two and narrow class number four.

For a primitive triple let \(M\) be the square root of the product of the two archimedean maxima. All entries must be nonzero, every pair must generate the unit ideal and every positive prime ideal order must be at least \(k\). We identify permutations and common unit multiples.

**Unconditionally through \(M\le2^{41}\)** there is one class at five and six and none at higher orders. At \(D=60\) the triple is
\[
  (4+\sqrt{15},\,4-\sqrt{15},\,-8).
\]
Its height is eight. The first two terms are inverse units and \((8)=Q^6\) for the nonprincipal prime over two. This example and the exclusion of three units hold without any height restriction. In the two-unit sieve the other surviving norm is 256 at 65, where the actual orders are four and four.

**Assuming (S)** the same classification holds globally for \(k\ge6\), and at five for triples with at least two unit entries. At five with at most one unit the open interval under (S) is \(2^{41}<M<\exp(\mathcal H_D(5))\). The exact rational endpoints are in the transcript. No general exclusion above the search window is claimed without (S). Orders two through four are not classified at all heights.

| \(D\) | \(\varepsilon\) | norm | \(h^+\) | strict outer bound at 5 | strict outer bound at 6 | two-unit range tested |
|---:|---|---:|---:|---:|---:|---:|
|40|\(3+\sqrt{10}\)|-1|2|\(2^{68}\)|\(2^{32}\)|\(0\le j<52\)|
|60|\(4+\sqrt{15}\)|1|4|\(2^{80}\)|\(2^{38}\)|\(0\le j<54\)|
|65|\(8+\sqrt{65}\)|-1|2|\(2^{76}\)|\(2^{37}\)|\(0\le j<38\)|
|85|\((9+\sqrt{85})/2\)|-1|2|\(2^{78}\)|\(2^{39}\)|\(0\le j<49\)|
|104|\(5+\sqrt{26}\)|-1|2|\(2^{79}\)|\(2^{37}\)|\(0\le j<48\)|

Both outer-bound columns depend on (S). The two-unit ranges are unconditional tests of both signs at five. Section 9 of the paper also gives the exact smaller orders for all squareful two-unit examples through exponent 24.

## Checks and limitations

The Lean library proves the ideal reduction bound, wide quotient isomorphism, narrow sign distinction, signed unit generation, prime-power certificates for the positive examples and rational endpoint calculations. The [concordance](STATEMENT_CONCORDANCE.md) explains the explicit premises of the final implication. The cycle correspondence, analytic argument and exhaustive C++ computation remain outside Lean.

Five joins visit 8,027,579 nodes and emit 4,017,092 principal anchors. There are 62,923,995,426 pairs, 5,904,307 exact sums and one primitive occurrence. The verifier checks the entire norm histogram by a separate genus calculation. The brute-force coefficient enumerator checks both generator and solution sets in 30 small windows. The separate SymPy and mpmath program imports no verifier code and works at 100 decimal digits or exactly.

The conditional statements use the **unrefereed external preprint [E]**. The [pinned source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex) matching the digest in [foundations.sha256](verify/foundations.sha256) was compared with Appendix A. Only cross-references, equation numbering and typography are adapted. Replay checks the quotation digest offline. To repeat the edition check, pass the downloaded source path to `python3 checks/check_quotations.py`. The digest checks text integrity only; authentication of the text does not prove (S).

## Reproduction

Run the following command at the package root.

    bash verify/replay.sh

It checks the manifest, copies the sources to a fresh temporary directory, builds with warnings fatal, compares the full audit and endpoint reports, runs 107 pytest cases, repeats all searches and the independent checker, and makes three pdfLaTeX passes. It requires a clean final log, exact author and title, the punctuation checks, and PDF byte equality. Temporary files are removed on exit.

The reference tools are Lean 4.36.0, GNU C++ 13.3 with signed 128-bit arithmetic, Python 3.12, pytest 9.2.0, SymPy 1.14.0, mpmath 1.3.0, Poppler, GNU core utilities and TeX Live 2023 with Latin Modern, microtype and booktabs. Matching PDF bytes requires a compatible TeX installation. No network is needed once the toolchain and dependencies are installed.

The manifest covers all shipped files except itself.

## Continuous integration

The GitHub Actions workflow checks the manifest, the absence of forbidden Lean tokens and the allowed imports, builds the Lean library with Lean 4.36.0 and warnings fatal, typechecks Audit.lean and Report.lean and compares their output with the shipped axiom and endpoint reports. It then replays the cycle transcript, runs the test suite, the independent symbolic checker, the quotation digest and all five searches.

## License

MIT. Copyright (c) 2026 Lluis Eriksson.
