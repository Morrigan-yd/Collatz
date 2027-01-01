Paradoxical Collatz sequences and their number of runs: a report on a Lean 4 formalization
============================================================================================

This folder holds the LaTeX source of a write-up of the chain of results on paradoxical
sequences that the Lean files of this repository state and prove, for readers who do not read
Lean. It is a report and an exposition, not a research announcement, and it does not prove the
Collatz conjecture.

Files

  main.tex          the document (preamble, abstract, the sections in order)
  sections/*.tex    one file per section, and the appendix with the table of results
  references.tex    the bibliography, written out by hand (no BibTeX)
  check_numbers.py  recomputes every number of the text that is neither quoted from a cited
                    source nor read from the Lean files
  README.txt        this file

Building

  From this folder, run pdflatex three times (from a clean folder the first run has no
  table of contents or references yet, and the second may still move a page number):

    pdflatex main.tex
    pdflatex main.tex
    pdflatex main.tex

  Nothing else is needed: no latexmk, no BibTeX. The packages used (lmodern, fontenc,
  inputenc, geometry, amsmath, amssymb, array, longtable, url, hyperref) are part of any
  standard TeX distribution.

  The PDF is not committed. The GitHub workflow .github/workflows/paper.yml builds it on every
  push and pull request that changes this folder, and on a manual start, and attaches it to the
  workflow run as an artifact named "paradoxical-sequences".

Checking the numbers

  python3 check_numbers.py

  It needs Python 3.8 or later and nothing beyond the standard library, takes a few minutes,
  and stops with an AssertionError if a number of the text is wrong. The workflow
  .github/workflows/paper.yml runs it before building the PDF. It is a cross-check of the
  text, not part of any proof: what counts as proved is decided by the checks described in the
  repository's README, section "What verified means".
