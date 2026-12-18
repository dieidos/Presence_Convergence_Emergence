# results

The outputs of the scripts of § 7.4.b, compared by their steps.

- [`band.json`](band.json): Best squares on a band, 24 wheels (band.py -> band.json; Figure 34)
- [`cert_triples_rt_stretches.json`](cert_triples_rt_stretches.json): Squares of three, stretches (cert_triples.py stretches)
- [`cert_triples_rt_windows.json`](cert_triples_rt_windows.json): Squares of three, windows (cert_triples.py windows)
- [`export_long_T5000_N360.json`](export_long_T5000_N360.json): Regeneration of the Lean instance of the stretch of 360 wheels at t = 5000 (blocks on 4 wheels) from the published triples (export_long.py, proto_long.py, gen_long_lean.py): byte-identical to the module T12_28_BandStretch360T5000 of proof/
- [`high.json`](high.json): Triples higher up, zeros side (high.py -> high.json; Figure 34)
- [`high2.json`](high2.json): Triples higher up, zeros side (high2.py -> high2.json; Figure 34)
- [`triples_rt_T1000_N360.json`](triples_rt_T1000_N360.json): Long stretch certified in triples, T = 1000, 360 wheels (long.py)
- [`triples_rt_T5000_N360.json`](triples_rt_T5000_N360.json): Long stretch in triples, T = 5000, 360 wheels, squares of 3, same family and same width rule as the 120-wheel stretch at T = 5000 (long.py 5000 360): the blocks are positive definite but the row bound does not conclude (certified lower bound negative)
- [`triples_rt_T5000_N360_k4.json`](triples_rt_T5000_N360_k4.json): Same stretch, T = 5000, 360 wheels, squares of 4 (long.py 5000 360 4): certified lower bound positive
