# Slanted-edge corner reduction (read-only source audit)

Audited the fixed base at `the frozen source snapshot`, especially `frontier/BOUNDARY_JA.md`, `remaining/SLANT_COMPRESSION_JA.md`, `remaining/SHORT_FACE_JA.md`, `remaining/TOP_CORNERS_JA.md`, and `slant_critical/{SLANT_CORNER_JA,SHORT_FACE_TRANSFER_JA}.md`. Source files were not modified.

## Exact height-coordinate facts

Write (N=a+b), (j=N-1-i-k), Δ=b-a, and

\[
h=bi+aj-ab=\Delta i-ak+a(a-1).
\]

The three primitive directions change height by

\[
\delta h(1,0)=b,\qquad \delta h(0,1)=a,\qquad
\delta h(1,-1)=\Delta.
\]

Consequently, at positive height (h<\min(a,\Delta)), every lower neighbor is outside the Newton polygon, so all three LC minors reduce to a positive central square. For (0<h<a), the first two directions are automatic; only the tangential direction can be nontrivial, and it compares heights (h\pm\Delta). More generally, for (a\le h<b) the ((1,0)) direction is automatic, while the other two may be active; for (h\ge b), all three may be active.

## Exact two-corner alias reduction

In ((i,j)) coordinates, points at the same height differ by ((a,-b)). Since (0\le j\le N-1=a+b-1<2b), a height layer has at most two lattice points. If there are two, they have the form

\[
(i,b+q),\qquad(i+a,q),\qquad h=bi+aq,
\]

with (i,q\ge0) and (i+q\le a-1). Their (w)-exponents are respectively (a-1-i-q) and (b-1-i-q). Thus they are two coefficient arrays

\[
f_0(i,q)=A_{i,b+q,a-1-i-q},\qquad
f_1(i,q)=A_{i+a,q,b-1-i-q}
\]

on the triangle (i,q\ge0, i+q\le a-1). Each original LC direction becomes the corresponding same direction on this ((i,q)) grid, for either array. This keeps the two alias coefficients separate; comparing only the total height coefficient loses the target coefficient.

The coordinate faces give exact boundary values

\[
f_0(0,q)=\binom{a-1}{q},\qquad f_1(i,0)=\binom{b-1}{i},
\]

from (P(0,v,w)=v^b(v+w)^{a-1}) and (P(u,0,w)=u^a(u+w)^{b-1}). Any proof in this two-corner triangle must handle the interior where both (i,q\) grow; the face formulas alone do not do so.

## How existing results intersect

* `remaining/SHORT_FACE_JA.md` treats (i=o(a)), with its face coordinate bounded away from the half-layer transition; it explicitly leaves the transition/upper half and bounded (a) open.
* `remaining/TOP_CORNERS_JA.md` treats corners on (k=0), rather than the two slanted vertices.
* `slant_critical/SLANT_CORNER_JA.md` gives two directions under its explicit (b\gg a^3), (k\le Ca) condition. Its stated hypotheses do not cover arbitrary (b/a) in the coupled triangle above.
* `slant_critical/SHORT_FACE_TRANSFER_JA.md` gives a compact-saddle transfer theorem and fixed-defect limit, but leaves (1\ll i\ll a) and general bounded-(a) comparisons open.
* `remaining/SLANT_COMPRESSION_JA.md` gives an exact positive shear product, the (Q\le2\Delta+2\lfloor h/a\rfloor) selection bound, and a truncation to at most (4H) factors through height (H). It is an exact finite-height reduction, but does not establish the LC of either (f_0) or (f_1).

## Assessment and remaining step

This is a finite-alias, two-corner reduction, not a proof of the missing regime. It identifies the remaining task as proving the three directional minors separately for (f_0(i,q)) and (f_1(i,q)) on (i+q\le a-1), uniformly through simultaneous degenerations of (i,q,\Delta), while using the shear order rather than the height-layer sum. The bounded-Δ regime has bounded selected-particle count when (h=O(a)), suggesting a discrete finite-particle limit; when Δ grows, the positive shear truncation can have a growing number of selected factors. No cyclic-gas argument was present in the assigned fixed base, so that proposed connection could not be independently checked here.

No source edits, execution, or external/canonical proof claim was made.
