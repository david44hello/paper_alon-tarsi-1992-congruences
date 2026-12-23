# Cryptographic Timestamp Proof — paper_alon-tarsi-1992-congruences (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_alon-tarsi-1992-congruences (v3)`
- **Proof Package Generated:** `2026-12-23 03:39:36 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `044d0b14475c999fce24bac75483718d11db9d604353731ce9ab41e126cd637f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:39:30 UTC** (signed by DigiCert, serial `0xA23532AEEEDDA4760DDAF237F118F6F6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf` | 687,891 | `5fa1f1be367e5fd550dc5f105b90fcc27aa57463486f442a439df0ffa555973c` |
| `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3.tex` | 6,241 | `6d7ba7b4851ce7d6d2a740521b06773842e806eece329488dc4be5e618b111ba` |
| `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_source.zip` | 47,504 | `596685f957817467593245ac84f630c03f960d1bffb1af39c8dda135838387d8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `044d0b14475c999fce24bac75483718d11db9d604353731ce9ab41e126cd637f`) at **`2026-12-23 03:39:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf.tsr` certifies `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf` (SHA-256 `5fa1f1be367e5fd550dc5f105b90fcc27aa57463486f442a439df0ffa555973c`) at **`2026-12-23 03:39:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `044d0b14475c999fce24bac75483718d11db9d604353731ce9ab41e126cd637f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf.ots` certifies `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf` (SHA-256 `5fa1f1be367e5fd550dc5f105b90fcc27aa57463486f442a439df0ffa555973c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550728
- **GitHub:** https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550728`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_alon-tarsi-1992-congruences`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf` and `Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
