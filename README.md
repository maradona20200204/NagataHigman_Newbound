# Nagata–Higman two-block argument

This Lean 4 project follows [A two-block argument for the Nagata–Higman bound](docs/n2_3.pdf). For every integer $n\ge 3$, the paper claims $d(n)\le n^2-3$. In a characteristic-zero associative algebra satisfying $x^n=0$, every product of $n^2-3$ elements should vanish. The algebra need not have a unit.

**Status.** The public theorems construct their rational Young system internally. The rewrite has not been compiled or kernel-audited.

## Statements

The main declaration in `NagataHigman/TwoBlock/Main.lean` has the following type.

```lean
NagataHigman.nhIndex_le_square_sub_three
  (F : Type*) [Field F] [CharZero F] (n : ℕ) (hn : 3 ≤ n) :
  NagataHigman.nhIndex F n ≤ n^2 - 3
```

The same file states the product identity as `product_zero_square_sub_three` and the specialization $d_F(6)\le 33$ as `nhIndex_six_le_33`.

## Build and inspect

The toolchain is Lean 4.35.0. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Lake resolves the remaining dependencies from `lake-manifest.json`. Run these commands from the repository root with Lake available.

```powershell
lake exe cache get
lake build Challenge NagataHigman Solution AxiomAudit
lake env lean AxiomAudit.lean
```

With dependencies already cached, the first command can be skipped. Project build products go under `.lake/build`. On Linux, `bash scripts/build.sh` also saves the audit output under `.lake/reports`. The GitHub workflow invokes that script.

The audit prints both theorem types and axiom dependencies. No external numerical certificate, Python computation or large finite permutation test is used by the proof.

## Comparator

The root comparator.json selects NagataHigman.square_sub_three in Challenge.lean and Solution.lean. Both require the bound and the membership statement for every characteristic-zero field and every n ≥ 3. The two modules declare the same name and must be built separately without importing each other. Challenge imports only Mathlib and includes the relevant definitions from Defs/FreeAlgebra.lean. Its single `sorry` marks the statement to be proved. Solution and AxiomAudit do not import Challenge. Comparator and Nanoda have not been run.

## Proof map

The new modules live in `NagataHigman/TwoBlock`.

| Module | Mathematical role |
| --- | --- |
| Shapes | Classify the two partitions obtained by deleting two cells from a square. Compute the central scalars and the possible corner contents. |
| Cut | Restrict coefficients to a point stabilizer, extending by zero. Decompose into cosets. |
| Corners | Derive the quadratic relation for the signed star operator. |
| Commutant | Use the Young basis restriction theorem to describe the stabilizer span. |
| Compression | Sum the coset identities to compute the compression factor. |
| Energy | Derive Lemma 2 over the rationals and the two-block pairing identity. |
| Support | A transposition times a full cycle fixes at most one point. Use the resulting strict inequality to force vanishing. |
| Main | Apply the cycle criterion and transfer the multilinear identity from the rationals to any field of characteristic zero. |
| Generators, Distant, Braid | Prove the three Coxeter relations (uncompiled). |
| Representation | Construct the rational symmetric group action and joint eigenbasis (uncompiled). |
| RationalSystem | Identify conjugate blocks under sign twist and assemble the rational Young system (uncompiled). |
| Fourier | Derive the inversion weights by summing matrix unit identities over columns (uncompiled). |
| MatrixUnits, Wedderburn | Construct matrix units and the rational algebra isomorphism (uncompiled). |
| Seminormal | Define the rational adjacent-transposition matrices. |

The source uses the rational coefficient pairing and a coset computation in place of the complex Hilbert–Schmidt calculation. For $N=n^2-2$ the resulting restriction ratio for a single block is $(N+4)/(2(N+1))$. For the difference of the two blocks the ratio is $(N+4)/(N+1)>1$.

## Sources and attribution

The foundational modules in `Defs` and `Proofs` adapt Dave Goel's Lean development for [Improving Razmyslov's bound](https://doi.org/10.5281/zenodo.23624549). The original author notices remain in the files. See [the notice](docs/GOEL-NOTICE.txt) for attribution. The project license does not grant additional rights to third-party material.

The local manuscript's coordinates section and the supplied `Specht.swap` implementation motivated the independent `Seminormal` module. Its matrix entries are indexed by standard tableaux. This construction alone does not establish the full Young system. See [PROGRESS.md](PROGRESS.md) for the exact boundary.

AI assistance was used to reorganize the repository, adapt the proof, write Lean source and prepare documentation. Mechanical verification remains pending.
