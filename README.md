# Mass-shell factorisation in Lean

This repository formalises selected arguments from Mark Everitt's *Quantum Mechanics as a Relativistic Statistical Theory* in Lean 4, using Mathlib. The equation and ansatz numbers in the source refer to the manuscript dated 14 October 2026. [Read the public preprint on arXiv](https://arxiv.org/abs/2608.29353).

Note: most of this material in this repo is AI generated from the paper. The first step was to re-express using ChatGPT the paper in a theorem proof (see [mass_shell_argument.pdf](mass_shell_argument.pdf)) format and check this structure with a flow diagram (see [mass_shell_flow.pdf](mass_shell_flow.pdf)). Then numerous iterations of generating Lean code, inspecting it for obvious missing martial or other issues were then used until this version, deemed good enough to share, was created.

As this stage it is an intellectual curiosity and I do not yet claim it substantiated the claims made in my original manuscript.

## Reading the argument

The joint result for a distribution-valued ensemble is
`theorem_distributional_argument_from_graded_fields` in [WeakAdjoint.lean](WeakAdjoint.lean).
It starts with a proposed product, an action on distributions and a proposed formal
state. It identifies the product and action, then derives the two-sided equations
and all-order preservation in the Dirac self-adjoint sector. Definitions beginning
with `ansatz_` mark assumptions. The numbering below follows the paper.

### From the square identity to the matrix algebra

In [MassShell.lean](MassShell.lean), polarisation of the off-shell square gives
the Clifford relations. The theorem `theorem_four_is_minimal` establishes that
four is the smallest positive dimension of a complex realisation. Choosing the
minimal representation (A3) then gives rank two for the selected massive sector.

### Reduction to canonical Poisson contractions

The theorem `theorem_canonical_poisson_contractions_from_fields` proves Eq. (62)
for smooth matrix fields before the first-order coefficient is fixed,

$$
C_n(F,G)=a_n F\overleftrightarrow{\mathcal P}^{\,n}G.
$$

Start with a finite local bidifferential polynomial. Translation invariance makes
its coefficients constant. Associativity and constant-matrix neutrality recover
ordinary matrix contraction. Linear symplectic covariance and homogeneity of degree
$n$ in the second covector (A18) determine the scalar operator. The scalar $a_n$
is its response to a unit canonical pair.

* `theorem_exists_unique_graded_field_product` takes A18 directly. The polynomial
  can initially contain arbitrary derivative monomials. The proof derives their
  reduction to canonical contractions.
* `theorem_exists_unique_product_from_field_ansatze` retains the dimensional
  formulation. The permitted tensors and dimensional balance supply A18 through
  `lemma_balanced_field_product_is_graded`.

With the ordinary zeroth-order product, associativity gives $a_n=a_1^n/n!$.
Adjoint compatibility makes $a_1$ purely imaginary. A signed response of $1/2$
on the unit pair sets $a_1=i/2$ in the convention of Eqs. (42) and (72).
The identification $\lambda=\hbar$ in A19 is a separate physical input.

### Which spectral assumptions are needed?

[WeakAdjoint.lean](WeakAdjoint.lean) proves that the action with one distributional
argument is uniquely determined by agreement on smooth densities and weak continuity
against compactly supported test functions. It extends the Dirac adjoint law to
that action at every order. For the explicit four-component pencil and real
$\kappa$, Lean derives $H_\kappa^\ddagger=H_\kappa$ using the metric $\gamma^0$.

Take a real formal parameter and require $W_n^\ddagger=W_n$ at **every** order,
as in the reality conditions after Eq. (41). The left zero-sector equation (A21)
then gives

$$
0=(H_\kappa\star W_\lambda)^\ddagger
  = W_\lambda\star H_\kappa.
$$

Consequently A20 follows. The converse fails even with nonzero classical shell
data. In [SectorMinimality.lean](SectorMinimality.lean) a rest ensemble has
leading matrix $I+\gamma^0$ and first correction $I$. Both commute with the
generator. The correction populates the second sector and violates A21.

| Setting | Role of A20 and A21 |
| --- | --- |
| General complex states | The original smooth theorem and the weak right-equation lemma take both as sufficient hypotheses. |
| Dirac self-adjoint generator and series | A21 implies A20. The proof uses reality of the full series. |
| Preservation alone, even with reality | A20 permits states outside the selected spectral sector. |

The name `theorem_minimal_argument_from_field_ansatze` refers to Section 5.
Its smooth implication remains available for general complex states. The results
above settle the indicated dependency between A20 and A21. Independence of every
other ansatz and existence of a continuation for arbitrary interacting generators
are separate questions.

## Existence for general massive free data

Let `F` be a matrix of distributions on full phase space, let `H = K(p) − mI` be the free generator, and take nonzero mass `m`. Then `F` occurs as the leading term of a formal solution of **both** Moyal equations exactly when

1. `H F = 0` and `F H = 0` under ordinary distributional multiplication, and
2. `p^μ ∂F/∂x^μ = 0` entrywise, in the sense of distributions.

The datum may vary in spacetime and may occupy either or both massive sheets. It is specified on full phase space. Given compatible data, the proof constructs the even coefficients of an auxiliary distribution by a recurrence involving the momentum Euler operator and the spacetime wave operator. Applying the two shifted Dirac factors produces a formal solution with the prescribed leading term. Conversely, subtracting the squared left and right equations gives free transport. Each coefficient requires finitely many derivatives. For nonzero leading data, multiplying a solution by `1 + cℏ` gives different continuations as `c` varies.

The Lean statement is `MassShell.CompositionAndTransport.free_continuation_iff` in [FreeShellExistence.lean](FreeShellExistence.lean). The [mathematical proof](FreeShellExistence.pdf) gives the explicit recurrence and its derivation. The theorem concerns the free generator and a formal deformation parameter.

[SmoothSupport.lean](SmoothSupport.lean) proves that a formal series of globally
smooth fields satisfying A21 vanishes coefficient by coefficient when the generator
is left-invertible on a dense set. This includes a regular massive shell. At order
zero, invertibility forces the field to vanish off shell and continuity extends
this to the shell. At each subsequent order the terms involving lower coefficients
vanish by induction. Distributional coefficients allow nonzero shell data.

## Checking the proof

With [Elan](https://lean-lang.org/install/) installed, open a terminal in the directory containing `lakefile.toml` and run:

```sh
lake exe cache get
lake build
```

The project pins Lean and Mathlib to version 4.36.0. To inspect the hypotheses and proof steps interactively, open this directory in VS Code with the Lean 4 extension and select `MassShell.lean`.

## Citation

If you use this formalisation in research, please cite the accompanying paper:

Mark Everitt (2026), *Quantum Mechanics as a Relativistic Statistical Theory: A Mass-Shell Factorisation Approach*. [arXiv:2608.29353](https://arxiv.org/abs/2608.29353).

GitHub's **Cite this repository** uses the preferred citation in [CITATION.cff](CITATION.cff).

## Licence

The Lean source and accompanying project files are available under the [Apache License 2.0](LICENSE). The linked manuscript retains its own publication terms.
