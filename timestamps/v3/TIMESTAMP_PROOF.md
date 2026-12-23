# Cryptographic Timestamp Proof — paper_curve-dynamical-mordell-lang (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_curve-dynamical-mordell-lang (v3)`
- **Proof Package Generated:** `2026-12-23 22:40:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `81e2204d29e22c8fcb767b8d63948dd8000e602841e963fb079fce68fb95e597`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:40:14 UTC** (signed by DigiCert, serial `0xC07C47B0BC833058146B1C41AB40FA0A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `curve_dynamical_mordell_lang_v3_frozen.pdf` | 687,085 | `4285cf2bd76c0b8b6eb09d81c15fd9d890417072303d02eab093c5169bdd6902` |
| `curve_dynamical_mordell_lang_v3_source.zip` | 106,697 | `ef84b86ea0f46287478541a41e194237fbae81225aa028a713de32c06fa54b52` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `81e2204d29e22c8fcb767b8d63948dd8000e602841e963fb079fce68fb95e597`) at **`2026-12-23 22:40:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `curve_dynamical_mordell_lang_v3_frozen.pdf.tsr` certifies `curve_dynamical_mordell_lang_v3_frozen.pdf` (SHA-256 `4285cf2bd76c0b8b6eb09d81c15fd9d890417072303d02eab093c5169bdd6902`) at **`2026-12-23 22:40:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `81e2204d29e22c8fcb767b8d63948dd8000e602841e963fb079fce68fb95e597`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `curve_dynamical_mordell_lang_v3_frozen.pdf.ots` certifies `curve_dynamical_mordell_lang_v3_frozen.pdf` (SHA-256 `4285cf2bd76c0b8b6eb09d81c15fd9d890417072303d02eab093c5169bdd6902`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25583028
- **GitHub:** https://github.com/david44hello/paper_curve-dynamical-mordell-lang/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25583028`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_curve-dynamical-mordell-lang/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_curve-dynamical-mordell-lang`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_curve-dynamical-mordell-lang (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `curve_dynamical_mordell_lang_v3_frozen.pdf` and `curve_dynamical_mordell_lang_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
