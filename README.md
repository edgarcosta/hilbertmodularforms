# hilbertmodularforms

A [Magma](http://magma.maths.usyd.edu.au/magma/) package for computing with Hilbert modular forms over totally real number fields, and with Hilbert modular surfaces. It extends Magma's built-in `ModFrmHil` with q-expansion bases, surface invariants, Hirzebruch–Zagier divisors, and canonical rings.

## Papers

This package accompanies two papers:

- *Computing with Fourier expansions of Hilbert modular forms* (in preparation).
- *A database of basic numerical invariants of Hilbert modular surfaces*, LuCaNT proceedings; arXiv:[2301.10302](https://arxiv.org/abs/2301.10302).

## Loading the package

Requires Magma.
The relative paths below assume the repository root as the current directory.
CI uses the Magma cache version key `2.30-1`; this is not a minimum supported version.
Attach the package via its top-level `spec` file:

```magma
AttachSpec("spec");
```

A convenience file `config.m` is also provided, which attaches the spec and sets a few sensible defaults (e.g. `SetClassGroupBounds("GRH")`).

## Tests

Tests live in `Tests/` and are run via the included `Makefile`, which expects `magma` on `PATH`:

```bash
make check                  # Tests/ and examples/, using all CPU cores
make check-slow             # Tests/slow/ and examples/slow/
make check/<testfile.m>      # one file; check/slow/<testfile.m> for a slow file
make debug/<testfile.m>     # run a single test with debug-on-error
make clean                  # clear cached precomputed data
```

CI runs `Tests/` and `examples/` on master pushes and pushes to every PR, draft or ready, without merge conflicts.
Files taking over about 20 minutes belong in `Tests/slow/` or `examples/slow/`, run nightly on master.
Start the Tests workflow from the Actions tab to run both tiers on any branch.
CI skips known failures whose filenames start with an underscore.

Each test file is a Magma script that uses `assert`. Individual tests can also be run directly:

```bash
magma -b filename:=Tests/<testfile.m> exitsignal:='' run_tests.m
```

## Source code

Brief explanations of each top-level directory.
See the [coefficient-field reference](docs/coefficient-fields.md) for fields, embeddings, and coercion constraints in the two form packages.

### ModFrmHil

Patches and extensions to Magma's built-in [Hilbert modular forms](http://magma.maths.usyd.edu.au/magma/handbook/hilbert_modular_forms) implementation (Hecke and diamond operators, the definite case, precomputation hooks).

### ModFrmHilD

The core of the package — the `D` stands for *Dartmouth*, where the project originated. The type hierarchy is

```
ModFrmHilDGRng  >  ModFrmHilD  >  ModFrmHilDElt  >  ModFrmHilDEltComp
```

with subdirectories for form creation (`Creation/` — Eisenstein, theta, base change, dihedral, trace forms), canonical rings (`CanonicalRing/`), and trace formula data (`Trace/`).

### Verification

Code to verify computed equations against equations in the literature.

### spec files

Package specification files; see the Magma [handbook section on packages](http://magma.maths.usyd.edu.au/magma/handbook/text/24#181).

## Examples and work in progress

- `examples/` holds the papers' worked examples; `examples/slow/` holds the expensive cases, run nightly. See `examples/README.md` for the files by paper section.
- `WorkInProgress/` contains demonstrations and exploratory scripts that may or may not currently run end-to-end, including the unfinished [Hilbert-series prototype](WorkInProgress/HilbertSeriesFormulas.m).

## Scripts and data

Scripts in `scripts/` generate data for [hilbertmodularsurfacesdata](https://github.com/edgarcosta/hilbertmodularsurfacesdata), which in turn feeds [https://alpha.lmfdb.xyz/HilbertModularSurface/Q/](https://alpha.lmfdb.xyz/HilbertModularSurface/Q/).
The [script guide](scripts/README.md) lists arguments, prerequisites, and output destinations.
For example, to compute cusp-form Hilbert series:

```bash
magma -b D:=13 scripts/generate_hs.m
```

For parallel runs of the subgroup-based invariant generator across many discriminants, use GNU Parallel:

```bash
parallel -j 64 magma -b D:={} ambient:=GL gamma:=Gamma0 scripts/generate_inv.m ::: {1..3000}
```

## License

BSD 3-Clause. See [`LICENSE`](LICENSE).

## Authors

- [Eran Assaf](https://math.dartmouth.edu/~eassaf/)
- [Angelica Babei](https://angelicababei.com/)
- [Ben Breen](http://www.benbreenmath.com/)
- [Sara Chari](https://www.bates.edu/mathematics/faculty-profile/sara-l-chari/)
- [Edgar Costa](https://edgarcosta.org)
- [Juanita Duque-Rosero](https://math.dartmouth.edu/~jduque/)
- [Aleksander Horawa](https://people.maths.ox.ac.uk/horawa/)
- [Jean Kieffer](https://scholar.harvard.edu/kieffer)
- [Avinash Kulkarni](https://math.dartmouth.edu/~akulkarn/)
- [Grant Molnar](https://www.grantmolnar.com/)
- [Abhijit Mudigonda](https://cs.uchicago.edu/people/abhijit-mudigonda/)
- [Michael Musty](https://michaelmusty.github.io/)
- [Sam Schiavone](https://math.mit.edu/~sschiavo/)
- [Shikhin Sethi](https://www.math.princeton.edu/people/shikhin-sethi)
- [Samuel Tripp](https://samueltripp.github.io/)
- [John Voight](http://www.math.dartmouth.edu/~jvoight/)
