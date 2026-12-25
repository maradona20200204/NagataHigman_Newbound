# Verification status

The active proof targets every $n\ge3$. The new source is uncompiled. No claim of successful kernel verification, axiom audit or external registration is made.

## What the proof uses

The cycle criterion, the block calculations and the stabilizer commutant theorem use one argument `Y : YoungSystem ℚ (n^2 - 2)`. See `NagataHigman/Defs/YoungSystem.lean` for its fields. The rational proof uses the coefficient pairing, and the final algebra identity is transported through Goel's base-change theorem.

The local source collection contains the three-page manuscript, the coordinates formula in `main.tex` around line 185, and `contents` and `Specht.swap` in `verify_n2_4.py` around lines 30–55. The Lean transcription in `TwoBlock/Seminormal.lean` defines the content key and generator matrix, proves nonvanishing of the adjacent denominator, and records both possible column formulas. It uses no precomputed matrix tables.

## Remaining work

1. Compile the rewritten sources and resolve any elaboration or kernel errors. Run `AxiomAudit.lean` and inspect the printed types and dependencies.

RationalSystem.lean supplies the sign intertwiner and constructs all six fields. Main.lean instantiates this construction internally. The upstream Cited/Classical.lean axiom is excluded.

The previous draft's generated certificates, numerical verifiers and comparison metadata are outside this project. The comparison target is NagataHigman.square_sub_three. Comparator has not been run.

Generators.lean contains uncompiled proofs of involutivity and the initial value and recurrence for the diagonal content matrices. Distant.lean contains the uncompiled distant commutation proof. Braid.lean gives an uncompiled braid proof using content matrices and the unique reversed path.

Representation.lean defines the rational symmetric group action by descent sorting. The proofs of independence of descent, multiplicativity and the joint Jucys–Murphy eigenbasis are written but uncompiled.

MatrixUnits.lean constructs simultaneous matrix units by interpolation and tableau connectivity. Wedderburn.lean uses traces indexed by cycle partitions to prove injectivity. The coefficient expansion has unspecified weights. Both files remain uncompiled.

Fourier.lean derives the dimension weights from the matrix units and proves the inversion formula in source. This file has not been compiled.
