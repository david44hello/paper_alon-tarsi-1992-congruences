# The Alon–Tarsi (1992) conjecture: for n > 2, congruences modulo divisors of (n!)³ can prove it only at Drisko's orders

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version:** v2 (December 20, 2026; Lean wording standardized, mathematics unchanged from v1.60, Lean files unchanged from v1.61)  
**First Public Release:** v1.60 (November 26, 2026 ET / November 27, 2026, 03:16 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24575578](https://doi.org/10.5281/zenodo.24575578)  
**Preprint (Zenodo, v2):** [https://doi.org/10.5281/zenodo.25461864](https://doi.org/10.5281/zenodo.25461864)  
**Preprint (Zenodo, v1.60):** [https://doi.org/10.5281/zenodo.24575579](https://doi.org/10.5281/zenodo.24575579)  
**Lean 4 Formalization (tag `v1.60`):** [https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/v1.60/lean](https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/v1.60/lean)  
**Palomar Registration (Theorems A, B, and C on tag `v1.61`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000004&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000004&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/main/timestamps](https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/main/timestamps)

## Summary

A Latin square of even order is even or odd according to the product of the signs of its rows and columns, read as permutations. The Alon–Tarsi conjecture (1992) states that for every even n the numbers L^e_n and L^o_n of even and odd Latin squares of order n are different. Drisko proved it for n = p + 1, p an odd prime (Drisko's orders), by showing that p^3 does not divide L^e_n - L^o_n. Stones and Wanless observed that a congruence modulo a divisor of (n!)^3 can prove the conjecture at order n only through a prime factor of c_n = (n!)^3 / gcd(L^e_n - L^o_n, (n!)^3). We determine c_n for every even n >= 8: c_n = n - 1 if n - 1 is prime, and c_n = 1 otherwise. Thus, for n > 2, such congruences can prove the conjecture at Drisko's orders and only there, and the smallest open order (n = 26) requires a different method. The paper settles a limitation of the congruence method modulo divisors of (n!)^3 while the general Alon–Tarsi conjecture remains open.

## Lean 4 Formalization

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-29-000004 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000004&version=1) for the three main theorems.

- **Lean source (tag `v1.60`):** [tree/v1.60/lean](https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/v1.60/lean)
- **Scope details:** The paper comparison on tag `v1.60` covers 43 statements, including the results of Drisko and of Stones and Wanless used here, proved unconditionally from Lean's three standard axioms with zero custom axioms. The Palomar registration on tag `v1.61` covers Theorems A, B, and C.

## Contents

- `paper/Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v2.pdf` — Preprint (v2, 25 pages; mathematics unchanged from v1.60).
- `paper/tex/` — Complete LaTeX source (`Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v2.tex`, section files, `refs.tex`, and `fig/`).
- `lean/` — Unconditional Lean 4 formalization (unchanged from tag `v1.61`; tag `v1.60` holds the 43-statement standalone comparison snapshot). See `lean/README.md` for details and verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v1.61`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (36 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 20:32:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980979** (`2026-12-20 20:49:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
