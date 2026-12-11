# Data generation scripts

These scripts produce labels, surface data, cusp-form Hilbert series, and summaries of canonical-ring weights.
Run the commands from the repository root with `magma` on `PATH`.
The generators attach the root `spec` and set the class-group bound to GRH.
The weight-summary script instead requires `config.m` to be loaded first.
CI uses the Magma cache version key `2.30-1`; this does not specify the oldest supported release.

## Discriminant and subgroup arguments

Except for `generate_box.m`, the discriminant-based generators require `D` and default to `cut:=1000`.
They skip nonfundamental discriminants and enumerate integral ideals with norm at most `Ceiling(cut*D^(-3/2))`.
An optional `label` selects one object instead of enumerating by discriminant; when supplied, it takes precedence over `D`, `cut`, `ambient`, and `gamma`.

The subgroup-based generators are `generate_cusps.m`, `generate_ellipticpts.m`, `generate_inv.m`, and `generate_kposs.m`.
Without `label`, they require `ambient` and `gamma`, and enumerate every narrow ideal-class representative at each level.
The ambient values are `GL+`, `GL` (an alias for `GL+`), and `SL`.
The gamma values are `Gamma`, `Gamma0`, and `Gamma1`, except that `generate_kposs.m` accepts `Gamma0` only.
For these scripts, `label` is a full congruence-subgroup label emitted by `generate_box.m`.
The `generate_hs.m` script instead takes a field-level label, such as `2.2.13.1-1.1`, and does not read `ambient` or `gamma`.

The cusp, elliptic-point, Hilbert-series, invariant, Kodaira-dimension, and table generators accept `debug:=1` to enable Magma's debugger on errors.
The value of this switch is not parsed; its presence enables debugging.
These generators print their data to standard output; redirect it to a file to keep it.
Magma startup output may also appear there.
The subgroup and table generators report caught errors to standard error; subgroup generators also print a `FAILED` row.

## `generate_box.m`

This script prints congruence-subgroup labels for both `GL+` and `SL`, with `Gamma0`.
It accepts optional `D` (default range `0..10000`) and `cut` (default `10000`).
For `D:=0`, it prints the special label `header`, used by the table generator.
It writes no files itself.

```bash
magma -b D:=13 cut:=1000 scripts/generate_box.m
```

## `generate_cusps.m`

Required arguments are either `label` or the triple `D`, `ambient`, and `gamma`.
Optional arguments are `cut`, `debug`, and `narrowclassone`.
In discriminant mode, the presence of `narrowclassone` skips fields whose narrow class number is not 1.
It prints one row per resolved cusp using `WriteCuspDataToRow`.

```bash
magma -b D:=13 ambient:=SL gamma:=Gamma0 scripts/generate_cusps.m
```

## `generate_ellipticpts.m`

Required arguments are either `label` or the triple `D`, `ambient`, and `gamma`.
Optional arguments are `cut` and `debug`.
It prints `WriteEllipticPointDataToRow` rows, grouped by elliptic-point order.
In discriminant mode, it prints `SKIPPED` for nonsquarefree `Gamma1` levels.

```bash
magma -b D:=13 ambient:=SL gamma:=Gamma0 scripts/generate_ellipticpts.m
```

## `generate_hs.m`

Required arguments are either a field-level `label` or `D`.
Optional arguments are `cut` and `debug`.
It prints a field-level label followed by the numerator and denominator of `HilbertSeriesCusp`, separated by colons.

```bash
magma -b label:=2.2.13.1-1.1 scripts/generate_hs.m
magma -b D:=13 scripts/generate_hs.m
```

## `generate_inv.m`

Required arguments are either `label` or the triple `D`, `ambient`, and `gamma`.
Optional arguments are `cut`, `debug`, and `testarithmeticgenus`.
It prints `WriteGeometricInvariantsToRow` rows and, in discriminant mode, skips nonsquarefree `Gamma1` levels.
For `GL+` with `Gamma0`, the presence of `testarithmeticgenus` compares the summed arithmetic genus with the cusp Hilbert series and reports discrepancies to standard error.

```bash
magma -b D:=13 ambient:=GL gamma:=Gamma0 scripts/generate_inv.m
```

## `generate_kposs.m`

Required arguments are either `label` or the triple `D`, `ambient`, and `gamma:=Gamma0`.
Optional arguments are `cut` and `debug`.
It prints each subgroup label and its `KodairaDimensionPossibilities` value, separated by a colon.

```bash
magma -b D:=13 ambient:=SL gamma:=Gamma0 scripts/generate_kposs.m
```

## `generate_lmfdb_tables.m`

Required arguments are `table` (`invs`, `elliptic`, or `cusps`) and `label` (a congruence-subgroup label or `header`).
The optional argument is `debug`.
It prints a table header for `label:=header` or the selected table's rows for a subgroup label.
Create output directories before redirecting data; the script does not create them.
This example also requires GNU Parallel:

```bash
mkdir -p data data/joblog
magma -b D:=0 scripts/generate_box.m > data/group_labels.txt
magma -b D:=13 scripts/generate_box.m >> data/group_labels.txt
parallel -j 4 -a data/group_labels.txt --joblog data/joblog/lmfdb_invs_table.log \
  magma -b table:=invs label:={} scripts/generate_lmfdb_tables.m > data/lmfdb_invs_table.txt
```

## `compute_gen_weight_data.m`

This script accepts no command-line arguments.
Load `config.m` first, and place the data repository's `CanonicalRingEquations` directory at `../hilbertmodularsurfacesdata/CanonicalRingEquations` relative to the package root.
The input files must define `R`, `A`, `eqns`, and `S`, with the field and level as the first two parts of their hyphen-separated filenames.
It prints input filenames and the tuples `[discriminant, level norm, maximum generator weight, maximum relation degree]`.
It appends the sorted tuples to `ModFrmHilD/CanonicalRing/gen_weight_data.txt`; repeated runs append repeated rows.

```magma
load "config.m";
load "scripts/compute_gen_weight_data.m";
```
