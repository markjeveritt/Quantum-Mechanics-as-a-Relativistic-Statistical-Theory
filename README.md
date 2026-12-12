# Mass-shell factorisation in Lean

This repository formalises selected arguments from Mark Everitt's *Quantum Mechanics as a Relativistic Statistical Theory* in Lean 4, using Mathlib. The equation and ansatz numbers in the source refer to the manuscript dated 14 October 2026. [Read the public preprint on arXiv](https://arxiv.org/abs/2608.29353).

**[Recovery of the two-sided Dirac–Wigner equations](Mathematical-proof-flow.pdf)**

The diagram derives the Clifford relations from the mass-shell factorisation,
identifies the matrix fields being composed and then introduces the law of
composition. It follows the argument through Eqs. (84) and (89) to the
two-sided Dirac–Wigner equations in Section 4.
Select a heading to open the corresponding Lean source.
To rebuild the [revised diagram](Dirac-Wigner-proof-flow.tex), run
`pdflatex -jobname=Mathematical-proof-flow Dirac-Wigner-proof-flow.tex` twice.
The earlier [diagram source](Mathematical-proof-flow.tex) includes the separate
free-particle existence argument.

Most of this material was generated with AI assistance. The
[initial argument](mass_shell_argument.pdf) and [original diagram](mass_shell_flow.pdf)
record the development of the formalisation. The mathematical proof flow above
follows the main argument. I regard this as work in progress and make
no claim that formalisation alone substantiates the physical argument.

## Reading the argument

Start with `theorem_two_sided_equations_from_shifted_sector` in
[WeakAdjoint.lean](WeakAdjoint.lean). This theorem takes the left constraint (82)
with an unknown real constant $\epsilon$. Given a nonzero classical ensemble in
the selected kernel and a proposed Dirac self-adjoint continuation, it identifies
the product and its weak action, proves $\epsilon=0$ and derives the two equations

$$
H_\kappa\star W_\lambda=0=W_\lambda\star H_\kappa.
$$

For $\kappa_\mu=cp_\mu-qA_\mu$ and $\lambda=\hbar$, these are the two
Dirac–Wigner equations in the formal, fixed-gauge comparison of Section 4.
The [existence theorem for massive free data](#existence-for-general-massive-free-data)
is a separate result. Definitions beginning with `ansatz_` mark assumptions.

### From the square identity to the matrix algebra

In [MassShell.lean](MassShell.lean), polarisation of the off-shell square gives
the Clifford relations. The theorem `theorem_four_is_minimal` establishes that
four is the smallest positive dimension of a complex realisation. Choosing the
minimal representation (A3) then gives rank two for the selected massive sector.

In [CliffordFields.lean](CliffordFields.lean),
`theorem_clifford_generators_generate_full_matrix_algebra` constructs all
sixteen matrix units from the four explicit Clifford generators using
ordinary multiplication and complex linear combinations. The rank-two
restriction concerns the selected state. The generators act on the full
four-component space.

Include smooth complex scalar fields on phase space $\Gamma$, acting as
multiples of the identity. The theorem
`theorem_smooth_matrix_algebra_from_clifford_generators` shows that the
resulting ordinary algebra is exactly

$$
\mathcal A=C^\infty(\Gamma,M_4(\mathbb C)),\qquad
F(z)=\sum_{i,j} f_{ij}(z) E_{ij}.
$$

The two arguments $F,G$ of Eq. (40) belong to this algebra. A11 and A12
introduce a universal formal product on it. The derivation of $\mathcal A$
uses no property of that product.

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

Both routes **derive the classical limit**. At order zero the reduction gives
$C_0(F,G)=a_0FG$. By A15, $C_0(I,I)=I$, so $a_0=1$. The proof is
`theorem_classical_limit_from_reduction`. The field assumptions no longer
include an independent equality for $C_0$ on arbitrary fields.

Associativity then gives $a_n=a_1^n/n!$.
Adjoint compatibility makes $a_1$ purely imaginary. A signed response of $1/2$
on the unit pair sets $a_1=i/2$ in the convention of Eqs. (42) and (72).
The identification $\lambda=\hbar$ in A19 is a separate physical input.

### Which spectral assumptions are needed?

[WeakAdjoint.lean](WeakAdjoint.lean) proves that the action with one distributional
argument is unique among linear weak extensions agreeing on smooth densities.
For each output entry and compactly supported smooth test, the definition
`weak_action` represents the result by pairing the input against a matrix of tests.
The Dirac adjoint law extends to this action at every order. For the explicit
four-component pencil and real
$\kappa$, Lean derives $H_\kappa^\ddagger=H_\kappa$ using the metric $\gamma^0$.

### Why the spectral value in Eq. (83) is zero

For the left constraint $(H_\kappa-\epsilon I)\star W_\lambda=0$,
A15 and weak extension give $H_\kappa\star W_\lambda=\epsilon W_\lambda$.
The coefficient of order zero is fixed by the ordinary product and the
classical kernel condition in Eq. (29),

$$
\epsilon W_0=C_0(H_\kappa,W_0)=H_\kappa W_0=0.
$$

Since $W_0\ne 0$ and $\epsilon$ is a single real constant, $\epsilon=0$.
If the spectral value were a series in $\lambda$, this argument would fix
only its constant term. The proof is
`lemma_nonzero_classical_ensemble_forces_zero_spectral_value`.

For a real formal parameter and $W_n^\ddagger=W_n$ at every order, the
adjoint law now gives

$$
0=(H_\kappa\star W_\lambda)^\ddagger=W_\lambda\star H_\kappa.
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

Let $F$ be a matrix of distributions on full phase space. With physical
mass $m>0$ take $H_{\rm free}=c(\gamma^\mu p_\mu-mcI)$. The argument of
`free_generator` is the momentum scale $mc$, and the Lean generator is
$H=H_{\rm free}/c$. This constant rescaling preserves both zero equations.

**Self-adjoint ensembles.** See [RealFreeContinuation.lean](RealFreeContinuation.lean).
The theorem `theorem_real_free_continuation_iff`
proves that a two-sided formal solution with $W_0=F$ and $W_n^\ddagger=W_n$
at every order exists exactly when

$$
F^\ddagger=F,\qquad HF=0,\qquad p^\mu\partial_\mu F=0.
$$

Adjunction gives $FH=0$. Construct a two-sided solution $U$ by the complex
criterion below. Its adjoint also solves both equations. The mean
$W=(U+U^\ddagger)/2$ has the required reality and preserves the leading datum.
For compatible free data this constructs a series satisfying A21 and A20.

**General complex ensembles.** The theorem `free_continuation_iff` in
[FreeShellExistence.lean](FreeShellExistence.lean) requires both $HF=0$ and
$FH=0$ together with free transport. These three conditions are necessary and
sufficient. The [mathematical proof](FreeShellExistence.pdf) gives the recurrence,
the Dirac factors and the self-adjoint corollary.

The datum may vary in spacetime and occupy either or both massive sheets.
For nonzero $F$, multiplying a solution by $1+\alpha\lambda$ with a real
constant $\alpha$ of inverse action gives distinct continuations as $\alpha$ varies.

[SmoothSupport.lean](SmoothSupport.lean) proves that a formal series of globally
smooth fields satisfying A21 vanishes coefficient by coefficient when the generator
is left-invertible on a dense set. This includes a regular massive shell. At order
zero, invertibility forces the field to vanish off shell and continuity extends
this to the shell. At each subsequent order the terms involving lower coefficients
vanish by induction. Distributional coefficients allow nonzero shell data.

## Formal series and finite action

Section 4 compares the formal coefficients with a fixed-gauge Wigner transform.
The exact shifted potential has a finite differential expansion for polynomial
potentials. Smoothness alone does not justify summing a local Taylor expansion
at fixed $\hbar$. See `theorem_smooth_jet_does_not_determine_endpoint` in
[MassShell.lean](MassShell.lean).

## Checking the proof

With [Elan](https://lean-lang.org/install/) installed, open a terminal in the directory containing `lakefile.toml` and run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) inspects the transitive axiom dependencies of the
16 project modules, including private and generated declarations. It fails if
a project axiom or a dependency outside `propext`, `Classical.choice` and
`Quot.sound` appears. The audit runs separately from the build.

The project pins Lean and Mathlib to version 4.36.0. To inspect the hypotheses and proof steps interactively, open this directory in VS Code with the Lean 4 extension and select `MassShell.lean`.

## Citation

If you use this formalisation in research, please cite the accompanying paper:

Mark Everitt (2026), *Quantum Mechanics as a Relativistic Statistical Theory: A Mass-Shell Factorisation Approach*. [arXiv:2608.29353](https://arxiv.org/abs/2608.29353).

GitHub's **Cite this repository** uses the preferred citation in [CITATION.cff](CITATION.cff).

## Licence

The Lean source and accompanying project files are available under the [Apache License 2.0](LICENSE). The linked manuscript retains its own publication terms.
