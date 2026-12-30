# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for Planar Angle Realizability. | Sections 5, 6 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Files that the paper promises

Files named in the paper or its accompanying notes:

- `hughes-article.cls`: a copy; the comments in the source are taken out. SHA-256 of the original: `1ed7fd9c5d768b42d0d49806dc541fffa729388d67b1f70606a6b23473b832da`; of this copy: `52069720c10705a9b5dabaedb354ccbc4862aca5ab9d812f6247fbb7f4920575`.
- `figures/fig_counts_and_budgets.png`: the original.
- `figures/fig_witness_and_semicircle.png`: the original.
- `figures/hero_graphic.png`: the original.
- `numbers.gen.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `44e31c583ec1fd13c3a4591de18f30962cb39a61f793391286a8bff5fa1580c6`; of this copy: `c2de78db7cd32f27ffc5c195e15b0e747fc3540e3e6084bedb1314aca2700ea8`.

These files belong to the edition 2026-12-30-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `a5318265cea6c1a48af808ac59c78958d32ad4e16adf28d15338110e25514fa5`; of this copy: `04d3c3dd7e94890c8246a8426e9d9a4f590b31bb7e65b063b18865f7aaa7c6e3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
