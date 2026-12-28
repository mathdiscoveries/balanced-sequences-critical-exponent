# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact replay of the numbers that the paper prints through value macros. | Sections 1, 4, 7 | 2 s |
| `paper/figures/figstyle.py` | Shared style and receipt helper for the figure scripts of this paper. | not named in the text | 1 s |
| `paper/figures/make_colouring_v7.py` | Section 2 figure: the initial 32 letters of v7 and its Sturmian skeleton. | not named in the text | 1 s |
| `paper/figures/make_discovery_architecture.py` | Section 1 figure: what was found, how it was found, how it is proved. | not named in the text | 1 s |
| `paper/figures/make_hero_graphic.py` | Page-1 banner: the three thresholds that move, on one number line. | not named in the text | 1 s |
| `paper/figures/make_tree_profiles.py` | Section 4 figure: words by length in the three lower-bound trees. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-28-v11 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `fb11babaeded7083edaa70e6b96a3fe9dd46f3e72c48ab010348c0163ac2e0c3`; of this copy: `d8e0746d2c86fd16d1319ac3915a8eba5cdedff3a67d93ab0c2d1ef2d1449e0f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
