# Verified Differential Testing (VDT) — Empirical Benchmark Summary

All results below are measured directly from exact rational (`fractions.Fraction`) executions of `experiments/run_benchmarks.py`.
Random differential testing is explicitly marked **refutation-only** (`NoCE` never implies equivalence).

## 1. End-to-End Comparative Benchmarks (Suite A)

| Case | Expected | Static $(d, s)$ | True $(d, s)$ | Gap | Expansion | Grid | Random (200) | P0 Sparse (Queries / Time / Cert) | P5 Structured (Queries / Time / Cert) |
|---|---|---:|---:|---:|---|---|---|---|---|
| `E01_sq_sum_eq` | Equivalent | (2, 4) | (2, 3) | 1.33x | Equivalent (0.20 ms) | Equivalent (9q, 0.47 ms) | NoCE (Incomp.) (200q) | Equivalent (22q, 30.12 ms, 1,304 B, chk 0.77 ms) | N/A |
| `E02_sq_sum_neq` | NotEquivalent | (2, 4) | (2, 3) | 1.33x | NotEquivalent (0.15 ms) | NotEquivalent (5q, 0.21 ms) | NotEq (1q) | NotEquivalent (1q, 0.54 ms, 113 B, chk 0.02 ms) | N/A |
| `E03_zero_cancel` | Equivalent | (1, 2) | (0, 0) | — | Equivalent (0.03 ms) | Equivalent (2q, 0.06 ms) | NoCE (Incomp.) (200q) | Equivalent (4q, 1.18 ms, 230 B, chk 0.05 ms) | N/A |
| `E04_const_d0` | Equivalent | (0, 1) | (0, 1) | 1.0x | Equivalent (0.02 ms) | Equivalent (1q, 0.04 ms) | NoCE (Incomp.) (200q) | Equivalent (2q, 0.19 ms, 191 B, chk 0.03 ms) | N/A |
| `E05_x1_minus_x2` | NotEquivalent | (1, 2) | (1, 2) | 1.0x | NotEquivalent (0.04 ms) | NotEquivalent (2q, 0.07 ms) | NotEq (1q) | NotEquivalent (2q, 0.16 ms, 113 B, chk 0.01 ms) | N/A |
| `SLP_dag_cancel_eq` | Equivalent | (2, 7) | (0, 0) | — | Equivalent (0.12 ms) | Equivalent (9q, 0.36 ms) | NoCE (Incomp.) (200q) | Equivalent (40q, 160.79 ms, 3,082 B, chk 2.84 ms) | N/A |
| `SLP_hd_n4_d16_eq` | Equivalent | (16, 2) | (16, 2) | 1.0x | Equivalent (0.19 ms) | Unknown (>20,000q / 83,521) | NoCE (Incomp.) (200q) | Equivalent (364q, 53.60 ms, 515,108 B, chk 15.06 ms) | N/A |
| `SLP_hd_n4_d16_neq` | NotEquivalent | (16, 2) | (16, 2) | 1.0x | NotEquivalent (0.22 ms) | NotEquivalent (3q, 0.19 ms) | NotEq (1q) | NotEquivalent (2q, 0.67 ms, 149 B, chk 0.02 ms) | N/A |
| `E06_prod_m4_eq` | Equivalent | (4, 16) | (1, 16) | 1.0x | Equivalent (0.56 ms) | Equivalent (625q, 34.95 ms) | NoCE (Incomp.) (200q) | Unknown (962q / 190,496) | Equivalent (137q, 131.36 ms, 6,250 B, chk 6.08 ms) |
| `E06_prod_m6_eq` | Equivalent | (6, 64) | (1, 64) | 1.0x | Equivalent (2.10 ms) | Unknown (>20,000q / 117,649) | NoCE (Incomp.) (200q) | Unknown (8,701q / 18,727,040) | Equivalent (301q, 431.32 ms, 17,637 B, chk 19.37 ms) |
| `E06_prod_m6_neq` | NotEquivalent | (6, 64) | (1, 64) | 1.0x | NotEquivalent (1.78 ms) | NotEquivalent (1q, 0.08 ms) | NotEq (1q) | NotEquivalent (1q, 1553.52 ms, 171 B, chk 0.05 ms) | NotEquivalent (1q, 0.44 ms, 171 B, chk 0.04 ms) |
| `P5_k2_diag_vanish_neq` | NotEquivalent | (2, 2) | (1, 2) | 1.0x | NotEquivalent (0.10 ms) | NotEquivalent (2q, 0.11 ms) | NotEq (1q) | NotEquivalent (5q, 0.41 ms, 113 B, chk 0.01 ms) | NotEquivalent (2q, 0.50 ms, 113 B, chk 0.02 ms) |
| `P5_k3_cancel_eq` | Equivalent | (3, 16) | (1, 8) | 2.0x | Equivalent (0.41 ms) | Equivalent (64q, 3.14 ms) | NoCE (Incomp.) (200q) | Equivalent (218q, 3480.65 ms, 38,156 B, chk 56.16 ms) | Equivalent (724q, 2192.06 ms, 27,427 B, chk 52.70 ms) |
| `P5_k3_diag_vanish_neq` | NotEquivalent | (3, 6) | (1, 5) | 1.2x | NotEquivalent (0.29 ms) | NotEquivalent (2q, 0.12 ms) | NotEq (1q) | NotEquivalent (24q, 4.61 ms, 131 B, chk 0.02 ms) | NotEquivalent (7q, 1.53 ms, 127 B, chk 0.03 ms) |
| `P5_mv_d8_eq` | Equivalent | (16, 4) | (8, 4) | 1.0x | Equivalent (0.39 ms) | Unknown (>20,000q / 83,521) | NoCE (Incomp.) (200q) | Equivalent (3,928q, 1948.66 ms, 33,913,155 B, chk 1248.64 ms) | Equivalent (121q, 160.48 ms, 8,159 B, chk 6.78 ms) |

## 2. High-Degree Sparse Scaling (`n = 4, s = 2`, $x_0^d + x_3^d$ vs Grid & P5)

| Degree $d$ | Grid $(d+1)^4$ | P0 $K$ | P0 Points ($2sK$) | P0 Max Bits | P5 (2×2 blocks, $k=2$) Points | Live P0 Queries / Time / Max Bits |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 81 | 49 | 196 | 679 | 1,813 | 31q / 8.34 ms / 82b |
| 4 | 625 | 73 | 292 | 1,099 | 2,701 | 94q / 15.87 ms / 376b |
| 8 | 6,561 | 97 | 388 | 1,525 | 3,589 | 292q / 35.76 ms / 1087b |
| 16 | 83,521 | 121 | 484 | 1,981 | 4,477 | 364q / 54.89 ms / 1783b |
| 32 | 1,185,921 | 145 | 580 | 2,485 | 5,365 | 433q / 91.58 ms / 2119b |
| 64 | 17,850,625 | 169 | 676 | 3,025 | 6,253 | (analytical) |
| 256 | 4.36e+9 | 217 | 868 | 3,979 | 8,029 | (analytical) |
| 1024 | 1.10e+12 | 265 | 1,060 | 5,089 | 9,805 | (analytical) |
| 65536 | 1.84e+19 | 409 | 1,636 | 8,407 | 15,133 | (analytical) |

## 3. Factorized Benchmark Scaling — E06 ($\prod_{j=1}^m (x_j^d + 1)$, $k=2$)

### 3.1 Degree $d = 1$ Factors: $\prod_{j=1}^m (x_j + 1)$

| $m$ | Expansion ($2^m$) | Grid $(d+1)^m$ | P0 Static $s=2^m$ | P0 Points | P5 Theory Points | Live P5 Eq (Dedup Q / Time / Cert / Check) | Live P5 Neq (CE Q) |
|---:|---:|---:|---:|---:|---:|---|---|
| 2 | 4 | 4 | 4 | 904 | 481 | 25q / 23.05 ms / 970 B / 0.76 ms | 1q (0.26 ms) |
| 4 | 16 | 16 | 16 | 190,496 | 3,425 | 137q / 135.76 ms / 6,250 B / 6.05 ms | 1q (0.32 ms) |
| 6 | 64 | 64 | 64 | 18,727,040 | 11,137 | 301q / 434.98 ms / 17,637 B / 19.26 ms | 1q (0.40 ms) |
| 8 | 256 | 256 | 256 | 2.14e+9 | 25,921 | 529q / 1067.40 ms / 38,666 B / 48.73 ms | 1q (0.48 ms) |
| 10 | 1,024 | 1,024 | 1,024 | 1.72e+11 | 50,081 | 821q / 1999.40 ms / 72,935 B / 92.67 ms | 1q (0.63 ms) |
| 12 | 4,096 | 4,096 | 4,096 | 1.32e+13 | 85,921 | (analytical) | — |
| 16 | 65,536 | 65,536 | 65,536 | 9.01e+16 | 201,857 | (analytical) | — |
| 20 | 1,048,576 | 1,048,576 | 1,048,576 | 4.61e+20 | 392,161 | (analytical) | — |

### 3.2 Degree $d = 4$ Factors: $\prod_{j=1}^m (x_j^4 + 1)$

| $m$ | Expansion ($2^m$) | Grid $(d+1)^m$ | P0 Static $s=2^m$ | P0 Points | P5 Theory Points | Live P5 Eq (Dedup Q / Time / Cert / Check) | Live P5 Neq (CE Q) |
|---:|---:|---:|---:|---:|---:|---|---|
| 2 | 4 | 25 | 4 | 1,800 | 1,369 | 25q / 60.82 ms / 1,104 B / 1.42 ms | 1q (0.29 ms) |
| 4 | 16 | 625 | 16 | 317,472 | 10,001 | 137q / 369.61 ms / 7,212 B / 10.91 ms | 1q (0.54 ms) |
| 6 | 64 | 15,625 | 64 | 31,211,648 | 32,809 | 301q / 1199.37 ms / 21,045 B / 37.69 ms | 1q (0.86 ms) |
| 8 | 256 | 390,625 | 256 | 3.21e+9 | 76,705 | 529q / 2708.90 ms / 47,526 B / 86.96 ms | 1q (1.25 ms) |
| 10 | 1,024 | 9,765,625 | 1,024 | 2.58e+11 | 148,601 | (analytical) | — |
| 12 | 4,096 | 244,140,625 | 4,096 | 1.98e+13 | 255,409 | (analytical) | — |
| 16 | 65,536 | 1.53e+11 | 65,536 | 1.26e+17 | 601,409 | (analytical) | — |

## 4. Budget Sweep (`Unknown` Rate & Zero False-Equivalence Guarantee, T15d)

### 4.1 Varying Query Budget (`max_queries`)

| `max_queries` | Total Cases | Equivalent | NotEquivalent | Unknown | `Unknown` Rate | False Equivalent |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 15 | 0 | 2 | 13 | 86.7% | 0 |
| 5 | 15 | 2 | 5 | 8 | 53.3% | 0 |
| 10 | 15 | 2 | 5 | 8 | 53.3% | 0 |
| 25 | 15 | 3 | 6 | 6 | 40.0% | 0 |
| 50 | 15 | 4 | 6 | 5 | 33.3% | 0 |
| 100 | 15 | 4 | 6 | 5 | 33.3% | 0 |
| 500 | 15 | 5 | 6 | 4 | 26.7% | 0 |
| 2000 | 15 | 5 | 6 | 4 | 26.7% | 0 |

### 4.2 Varying Coordinate Bit-Length Budget (`max_coord_bits`)

| `max_coord_bits` | Total Cases | Equivalent | NotEquivalent | Unknown | `Unknown` Rate | False Equivalent |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 15 | 2 | 5 | 8 | 53.3% | 0 |
| 16 | 15 | 2 | 6 | 7 | 46.7% | 0 |
| 64 | 15 | 4 | 6 | 5 | 33.3% | 0 |
| 256 | 15 | 4 | 6 | 5 | 33.3% | 0 |
| 1024 | 15 | 4 | 6 | 5 | 33.3% | 0 |
| 4096 | 15 | 5 | 6 | 4 | 26.7% | 0 |
