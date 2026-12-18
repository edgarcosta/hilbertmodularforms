# Worked examples

These scripts accompany the papers. CI runs `examples/` on PRs and `examples/slow/` nightly.
Use `make check-slow` for all slow cases, or `make check/slow/<file>.m` for one.
To run Magma directly: `magma -b filename:=examples/slow/<file>.m exitsignal:='' run_tests.m`.

CI skips filenames starting with an underscore. The D=24,28,33 cases in `slow/_Surface_Qsqrt*.m`
fail the row-sum assertion in `precompute_tps` (`ModFrmHil/precompute.m`).

## Computing with Fourier expansions of Hilbert modular forms

| Paper section | Example | File | Status |
|---|---|---|---|
| Modular curve X0(11) | X0(11) model is an elliptic curve of conductor 11 | `modular_curve_X0_11.m` | CI |
| Igusa invariants | Igusa invariants for Q(sqrt 12) and Q(sqrt 21) | `slow/igusa_invariants.m` | nightly |
| Hilbert modular threefolds | cyclic cubic field Q(zeta_7 + zeta_7^-1): trace-formula dimensions (builtin-confirmed through weight 8), Eisenstein + split-prime trace-form model at full precision, exact dependence of the third trace form, sound Jacobian threefold certificate, and relation ideal certified zero through degree 16 (degree 26 in `slow/_cyclic_cubic_threefold_certify.m`); the formerly displayed degree-16 equations are refuted, with witness pinned in `Tests/cyclic_cubic_threefold_regression.m` | `slow/cyclic_cubic_threefold.m` | nightly |
| Hilbert modular threefolds | cyclic cubic relation hunt at precisions 450 and 700: unconditional relation-freeness of the 7-generator model through degree 26, phantom-kernel table (spurious relations at the truncation frontier at every precision), free-count vs dimension table through degree 40 | `slow/_cyclic_cubic_threefold_certify.m` | skipped |
| Hilbert modular threefolds | D=49 level (2) weight 4 defect-to-q-expansion bridge, both cusps: full four-row vanishing matrix via the Fricke involution, rank 4, surviving dimension 2, witnessing the arXiv:2501.15719 positive Kodaira-dimension row | `d49_level2_defect_bridge.m` | CI |
| D=5 | Q(sqrt 5) canonical ring vs Gundlach/Hirzebruch, deterministic witness map | `canonical_ring_Qsqrt5.m` | CI |
| D=5 | Q(sqrt 5) symmetric even ring vs Gundlach and Hammond: free on weights 2, 6, 10, equal to the swap-fixed subring of the stored ring | `symmetric_ring_Qsqrt5.m` | CI |
| D=5, level (2) | Q(sqrt 5) canonical ring vs A4 invariants of Hirzebruch's principal-level ring, deterministic witness map | `canonical_ring_Qsqrt5_level2.m` | CI |
| D=5, level (sqrt5) | Q(sqrt 5) canonical ring vs even D5 invariants of Hirzebruch's principal-level ring (c^2 = 5*C), deterministic witness map | `canonical_ring_Qsqrt5_level_sqrt5.m` | CI |
| D=8 | Q(sqrt 8) canonical ring vs Hirzebruch double cover (rational sign c^2 = -C), deterministic witness map | `canonical_ring_Qsqrt2.m` | CI |
| D=8 | Q(sqrt 2) symmetric even ring vs Hammond: free on weights 2, 4, 6, equal to the swap-fixed subring of the stored ring | `symmetric_ring_Qsqrt2.m` | CI |
| D=8, Gamma0(p2) | Q(sqrt 2) canonical ring vs the even Gamma0(p2) invariants of van der Geer's level-(2) ring, deterministic witness map | `canonical_ring_Qsqrt2_gamma0_p2.m` | CI |
| D=5 and D=8 integral generators | Nagaoka's normalized symmetric generators, coefficient dictionaries and diagonal restrictions | `symmetric_rings_Nagaoka_D5_D8.m` | CI |
| D=13 | Q(sqrt 13) canonical ring vs van der Geer-Zagier, deterministic witness map | `canonical_ring_Qsqrt13.m` | CI |
| D=13 level (2) | van der Geer-Zagier Theorem 9 with eta0 adjoined, in the generated swap-fixed quotient | `symmetric_ring_Qsqrt13_level2.m` | CI |
| D=13 symmetric ring | van der Geer-Zagier Theorem 7, geometric swap and exact Hilbert series | `symmetric_ring_Qsqrt13.m` | CI |
| D=17 | Q(sqrt 17) canonical ring vs even, trivial-multiplier subring of Mayer's literal Thm 6.5.1 presentation, deterministic witness maps | `canonical_ring_Qsqrt17.m` | CI |
| D=17 | Q(sqrt 17) symmetric even ring vs Hermann: abstract presentation and exact inclusion into the swap-fixed subring of the stored ring | `symmetric_ring_Qsqrt17.m` | CI |
| Elkies-Kumar, D=5 | Q(sqrt 5) level 1 vs Elkies-Kumar's Y_-(5): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `slow/elkies_kumar_D5.m` | nightly |
| Elkies-Kumar, D=8 | Q(sqrt 8) level 1 vs Elkies-Kumar's Y_-(8): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `elkies_kumar_D8.m` | CI |
| Elkies-Kumar, D=13 | Q(sqrt 13) level 1 vs Elkies-Kumar's Y_-(13): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `elkies_kumar_D13.m` | CI |
| Elkies-Kumar, D=17 | Q(sqrt 17) level 1 vs Elkies-Kumar's Y_-(17): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `elkies_kumar_D17.m` | CI |
| Elkies-Kumar, D=29 | Q(sqrt 29) level 1 vs Elkies-Kumar's Y_-(29): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `elkies_kumar_D29.m` | CI |
| Elkies-Kumar, D=37 | Q(sqrt 37) level 1 vs Elkies-Kumar's Y_-(37): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `elkies_kumar_D37.m` | CI |
| Elkies-Kumar, D=41 | Q(sqrt 41) level 1 vs Elkies-Kumar's Y_-(41): function fields isomorphic over Q, Siegel pullbacks give their Igusa-Clebsch map | `slow/elkies_kumar_D41.m` | nightly |
| heavy cases (D=12,21 are h+=2) | end-to-end recompute | `slow/Surface_Qsqrt*.m`, `slow/GradedRing_Qsqrt*.m` | nightly |
| six-hour CI timeout (D=41) | end-to-end recompute | `slow/_Surface_Qsqrt41.m` | skipped |
| known h+=2 failures (D=24,28,33) | end-to-end recompute | `slow/_Surface_Qsqrt*.m` | skipped |

## numerical-invariants paper (LuCaNT)

| Example | File | Status |
|---|---|---|
| Examples 1-4: surface invariants by label | `numerical_surface_invariants.m` | CI |

## X_0(p31) over Q(sqrt 5): a properly elliptic surface with K3 invariants

The prime `p31` above 31 (norm 31, LMFDB `31.2`). The minimal smooth model `Y`
has the numerical invariants of a K3 (`chi=2`, `p_g=1`, `q=0`, `K^2=0`, `e=24`)
yet `kappa(Y)=1`. See the accompanying note `WorkInProgress/X0p31_Qsqrt5.tex`.

| Result | File | Status |
|---|---|---|
| Certificate that the stored presentation (`Verification/CanonicalRingEquations/2.2.5.1-31.2-gl-0.m`) is `M(Gamma_0(p31))`: the weight-8 and weight-12 relations determine the generators of weight 6 and 10 from `e2, e2', f`; they hold exactly because truncation is injective on `M_d` for `d <= 12`, and `x1^2 I` lies in the ideal they generate. With the Hilbert series, freeness of rank 64 over `Q[u,v,w]` (so `A` is a domain) and algebraic independence of `e2, e2', f`, Lemma hilb-comm-alg applies (`~11 min`). | `slow/X0p31_certificate.m` | nightly |
| Exact `P_1=1`, `P_2=2` and `kappa=1`; conic-pencil discriminant `l1*l2^2` and rank-1 member `Omega^2`. | `X0p31_plurigenera.m` | CI |
| Exact multiplicity `m=2` of the multiple fibre, hence `P_3=2` and `P_n = 1 + floor(n/2)`: on the diagonal `X_0(31)`, `Psi/Omega^2` has a single pole, of order 2, and every pole order is a multiple of `m`. | `X0p31_multiplicity.m` | CI |
| Configuration `I_6 + 2 I_4 + I_2 + 8 I_1` proved unconditionally over Q by exact interpolation of `j(t)=N/D` and factorization of `D` (`~1h`). The multiple fibre has type `_mI_0`, with `m=2` from `X0p31_multiplicity.m`. | `slow/X0p31_elliptic_fibres.m` | nightly |
| The Fricke involution acts on the fibration by translation by a 2-torsion section of the Jacobian (`a_p(f)=-1`, `W Psi = Psi`), fixing the nodes of the eight `I_1` fibres; its resolved quotient has fibres `I_3 + 10 I_2 + I_1` and again a double fibre. Under `tau = (495t - 525)/(3 - t)` Logan's K3 surface (Res. Number Theory 2025, Prop. 4.44) has the same `j`, and comparing one fibre over Q shows the twist is trivial, so it is the Jacobian of the fibration over Q. | `X0p31_fricke_logan.m` | CI |

## Paper Pointer Snippets

Repath the existing Igusa comments in the paper source:

    % For verification of the above formulas, see examples/slow/igusa_invariants.m
    % Code that verifies the above is in examples/slow/igusa_invariants.m

New pointer, after the X0(11) model:

    % Verified in examples/modular_curve_X0_11.m (model is an elliptic curve of conductor 11, isomorphic to X_0(11)).

Canonical-ring worked examples (each certifies our stored ring is graded-isomorphic
over Q to the literature equations, via a stored witness map in
`Verification/LiteratureEquations/` checked deterministically by `VerifyGradedIsomorphism`):

    % Verified in examples/canonical_ring_Qsqrt5.m  (our canonical ring is graded-isomorphic over Q to Hirzebruch's, via a stored witness map).
    % Verified in examples/symmetric_ring_Qsqrt5.m  (D=5 symmetric even ring; Gundlach and Hammond, as the swap-fixed subring of our ring).
    % Verified in examples/canonical_ring_Qsqrt5_level2.m (level (2); A4 invariants of Hirzebruch's Gamma(2) ring).
    % Verified in examples/canonical_ring_Qsqrt5_level_sqrt5.m (level (sqrt5); even D5 invariants of Hirzebruch's Gamma(sqrt5) ring, c^2 = 5*C).
    % Verified in examples/canonical_ring_Qsqrt2.m  (D=8; Hirzebruch's double cover, rational sign c^2 = -C).
    % Verified in examples/symmetric_ring_Qsqrt2.m  (D=8; Hammond, as the swap-fixed subring of our ring).
    % Verified in examples/canonical_ring_Qsqrt13.m (van der Geer and Zagier).
    % Verified in examples/canonical_ring_Qsqrt17.m (even, trivial-multiplier subring of Mayer's literal Thm 6.5.1 presentation).
    % Verified in examples/symmetric_ring_Qsqrt17.m  (D=17; Hermann, as an abstract presentation of the swap-fixed subring of our ring).

The canonical-ring examples cover level 1 for D=5, 8, 13 and 17 and levels (2) and (sqrt5) for D=5.
For D=17, the abstract presentation is certified; its Fourier normalization remains unresolved.

    % Verified in examples/symmetric_ring_Qsqrt13_level2.m (Theorem 9 with eta0 adjoined; full generation remains conditional on the quotient being a domain).
    % Verified in examples/symmetric_ring_Qsqrt13.m (van der Geer and Zagier, Theorem 7, for the level-one symmetric ring).

    % Verified in examples/symmetric_rings_Nagaoka_D5_D8.m (Nagaoka's normalized generators, with integral coefficients checked at precision 80).
