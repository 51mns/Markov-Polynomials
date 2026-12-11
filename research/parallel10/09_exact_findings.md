# Independent exact transfer findings

All computations use [09_exact_transfer.py](09_exact_transfer.py). It imports no workspace code. The path transfer is built from the Markov strip's binary state definition: for selected set `S`, occupancy `m`, end indicators `l,r`, adjacent-pair count `c`, and mechanical word `epsilon`,

`p = 2m-l-r-2c`,

`q = floor(Am/D) + m-r-c - sum(epsilon_j for j in S)`,

and the set contributes `2^p t^q (1+t)^(2m-p)`. The transfer tracks occupancy, last bit, switches `p`, and `qbase = #(1->0)-sum epsilon_j x_j`; a separate combinations enumeration checks the implementation.

## Exact obstruction to a per-switch ULC proof

The first maximal-switch factorial-log-concavity failure over all reduced phases with occupancy m≥3 through `D=9` is `(D,A,m)=(9,4,3)`, with `q=floor(D/A)=2` and `nu=floor(Am/D)=1`.

- The `p=2m=6` stratum is `(0,64,128,192,256,0,0)`. At `j=2`, `j*g_j^2-(j+1)*g_(j-1)*g_(j+1)=-4096` (and at `j=3` it is `-20480`).
- The full numerator is `G_3=(12,616,1704,1936,1036,72,0)`. It has no factorial-LC failure and its mass is `5376=4^3*binom(9,3)`.

Thus the obstruction is in the maximal-switch stratum, not the actual Markov numerator. The same split occurs for the checked family `D=2m+3, A=m+1`, `m=3..8`; every maximal-switch stratum fails, while each summed numerator passes.

## Sparse resonances below `nu`

There is a direct coupling to the proposed approximation. At `t=1`, every subset contributes total weight `4^m`, so `S` is uniform among the `m`-subsets. If `S` contains neither endpoint and no adjacent pair, then `p=2m` and `J=nu+m-X`, where `X=sum(epsilon_j x_j)`. Unconditionally, `X` is `Hypergeom(D,A,m)`. The bad-event probability is at most

`2m/D + m(m-1)/D`,

by a union bound over endpoints and adjacent pairs. Coupling sampling with replacement to sampling without replacement gives `TV(Hypergeom, Bin(m,A/D)) <= m(m-1)/(2D)`. Therefore

`TV(G_m/G_m(1), nu+Bin(m,1-A/D)) <= min(1,(3m^2+m)/(2D))`.

In particular, the exact mass below `nu` is bounded by this TV distance. This is a distributional approximation; it does not by itself prove the signs of the low-index normalized minors.

The exact checker examined 105 reduced sparse resonances (`D=31,47,73,101,113`, `m=3..8`, `nu=2..m-1`). It found no actual factorial-LC failure and no normalized-minor failure for `1<=n<nu`; the smallest tested normalized delta was `55743497/68` at `(31,29,8,nu=7,n=1)`. For a nontrivial large-`D` coupling instance `(1001,939,8)`, `nu=7`, `floor(D/A)=1`, the exact TV is below `100/1001`; `g_0=2020` is positive despite the approximation's support starting at `nu`, and all six `n<nu` normalized minors are positive.

## Checks

`python3 -B parallel10/09_exact_transfer.py` passed. Its transfer and direct subset oracle agreed for 326 `(D,A,m)` rows across 41 reduced phases through `D=11`. All ranges above are exact finite checks; the coupling inequality is the separate analytic argument.
