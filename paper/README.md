# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for Planar Angle Realizability (Draft 2). | Sections 5, 6 | 2 s |
| `paper/figures/make_figures.py` | Generate publication-grade 300-DPI PNG figures for Planar Angle Realizability. | not named in the text | 21 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

## Files that the paper promises

"verification receipts, computational scripts, and manuscript source"

- `hughes-article.cls`: a copy; the comments in the source are taken out. SHA-256 of the original: `1ed7fd9c5d768b42d0d49806dc541fffa729388d67b1f70606a6b23473b832da`; of this copy: `52069720c10705a9b5dabaedb354ccbc4862aca5ab9d812f6247fbb7f4920575`.
- `figures/fig_counts_and_budgets.png`: the original.
- `figures/fig_witness_and_semicircle.png`: the original.
- `figures/hero_graphic.png`: the original.
- `hughes-arxiv-2005-04469-realizability-of-planar-point-e-prove-draft3-ams.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `9eb69cceeb46f715a26887edeec2b1605394a771f60a83e5efa431203fccf907`; of this copy: `11e7060b98e41a8b1728109de1c079e0b93a659bf4c426dc15251f1c2d12e118`.
- `hughes-arxiv-2005-04469-realizability-of-planar-point-e-prove-draft3-dossier.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `742b1d5b0351e04e9d612d8b08a90d5f3cc9875b718467a187a1e615088ef408`; of this copy: `2b2a1aa2bed29b104c2250a1d3d059157d9ac8833097d178b9c76b525009adea`.
- `hughes-arxiv-2005-04469-realizability-of-planar-point-e-prove-draft3.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `8bf175a3c61cce5db4ea890f1ecb2f9b0d318dc193b0c9f931578917b87fdad3`; of this copy: `7d66b046d9689f8dabb5eb5ca085f999f98333c55e2304e6d43d22df2ae5f8df`.
- `numbers.gen.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `44e31c583ec1fd13c3a4591de18f30962cb39a61f793391286a8bff5fa1580c6`; of this copy: `c2de78db7cd32f27ffc5c195e15b0e747fc3540e3e6084bedb1314aca2700ea8`.
- `trust-boundary.gen.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `0a1b324211cfc3e0738ba2ed5b9645e9de6451aa5eee241d88c9b3c664b5935f`; of this copy: `5f8c5299202bde8cb87bb84affee625b76e00e8f985133e5d0d1193c122519db`.

These files belong to the edition 2026-12-23-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `a5318265cea6c1a48af808ac59c78958d32ad4e16adf28d15338110e25514fa5`; of this copy: `04d3c3dd7e94890c8246a8426e9d9a4f590b31bb7e65b063b18865f7aaa7c6e3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
