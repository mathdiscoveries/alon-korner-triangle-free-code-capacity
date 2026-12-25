# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of the finite computations of the paper (Draft 4). | Sections 1, 3, 4 | 24 s |
| `paper/figures/make_discovery_architecture.py` | Results, main steps and proof tiers, drawn at print scale (7.10 in x 2.95 in). | not named in the text | 305 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner, drawn at 1:1 print scale (6.42 in x 1.60 in, 300 DPI). | not named in the text | 6 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

`figures/make_discovery_architecture.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s . lean` in the main folder of this repository.

These files belong to the edition 2026-12-25-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `94bbee7e07f6f084d609d95b1ee33ccc7f5baae39533fa3734a701ff6fec48bf`; of this copy: `9362340cae92ca3b126debc0f5ed9d05712d8cab9b4eb14e621284b040025746`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `5a8ab11777303448004b94925ebb231f738cbb836a46c30d29b7f054735aa4ef`; of this copy: `4220690bddb5c348c053755c3d0d7f8f91c439196a34f956dc0110e0776bbb4a`.
