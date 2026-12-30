# Extending continuous selections from finite sets to compact and closed sets

For a Hausdorff space X let Σ(X), C(X) and F(X) be the families of its nonempty finite, compact and
closed subsets with the Vietoris topology. A *continuous selection* for such a family 𝒟 is a continuous
map g : 𝒟 → X with g(S) ∈ S for every S ∈ 𝒟. V. Gutev (*Extension of hyperspace selections*,
arXiv:2310.19085v2, Section 5) studies the following properties of X.

* **(5.1)** Σ(X) has a continuous selection, and each one extends to a continuous selection for C(X).
* **(5.3)** Σ(X) has a continuous selection, and each one extends to a continuous selection for F(X).

**Theorem 1.** X has property (5.1) if and only if Σ(X) has a continuous selection and every compact
subset of X meets only finitely many components of X.

**Theorem 2.** X has property (5.3) if and only if Σ(X) has a continuous selection, X is compact, and X
has only finitely many components.

These theorems answer seven questions of Gutev's paper. All answers are positive. We found no earlier
answer to any of them.

| Question | The paper asks | Lean |
|---|---|---|
| 36 | Does every locally connected space with a continuous weak selection have property (5.1)? | `question_36` |
| 37 | If X has a clopen partition into spaces with property (5.1), does X have property (5.1)? | `question_37` |
| 38 | Is every first countable totally disconnected space with property (5.1) discrete? | `question_38` |
| 39 | Is Σ(X) = C(X) for every totally disconnected space X with property (5.1)? | `question_39` |
| 40 | Is every scattered space with property (5.3) finite? | `question_40` |
| 41 | Is X finite if it has property (5.3) and every continuous selection f for F(X) is a zero-selection, that is, f(S) is an isolated point of S for every S? | `question_41` |
| 42 | In a scattered space with property (5.3), is every continuous selection for F(X) a zero-selection? | `question_42` |

* [PROOF.md](PROOF.md): the complete proof, about five pages.
* [SelectionExtension.lean](SelectionExtension.lean): the same proof in Lean 4 with Mathlib.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | Theorem 1, Theorem 2 and the seven answers. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

In Lean the two theorems are `selectionsExtend_compact_iff` and `selectionsExtend_closed_iff`. The paper
assumes that all spaces are infinite. We do not need this, but `question_37` assumes that X is not empty.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take about one minute after the download. [check/results.txt](check/results.txt) is the
output of our run. The definitions of a selection, of the sets with at most n points and of F(X) are copied
unchanged from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`Chapter17.lean`). The other definitions at the top of the Lean file are ours, and they are short.

## What is not ours

**The questions and the method for sequences.** Gutev proved that a point is isolated in a space with
property (5.1) if a sequence of disjoint nonempty clopen sets that do not contain the point converges to
it (his Theorem 5.14). His proof changes a selection on finite sets so that it alternates between the first
and the last set of the sequence. Lemmas 1 and 2 of our proof use the same idea.

**Known special cases.** Connected spaces with a continuous weak selection have property (5.1); this follows
from results of E. Michael (1951). Gutev answered Question 38 for spaces with a clopen π-base (Corollary
5.15). He also proved that a space with property (5.3) is finite if it is first countable and has a clopen
π-base (Corollary 5.17), or if it is countably compact and totally disconnected (Theorem 5.18), and that a
connected or locally connected space with property (5.3) is compact (Corollary 5.4).

**Known existence results.** A locally connected space with a continuous weak selection is weakly orderable
(Michael), so its finite and compact subsets have a continuous selection. If the members of a clopen
partition of X have continuous selections for their compact subsets, then so has X (Gutev, p. 27). In Section
6 we use the same facts for finite sets, with proofs.

**The order on a component.** That a continuous weak selection orders every connected set, and that
components and quasi-components agree, are theorems of S. Eilenberg (1941), E. Michael (1951) and of
V. Gutev and T. Nogura (2001). We include proofs. In the proof of Theorem 2 we show that closed sets in a
component have a first and a last point as in Gutev's Proposition 5.3, and that this gives compactness goes
back to A. Haar and D. König (1910).

**Other questions of the same paper.** Others answered Questions 12, 13, 17, 18 and 24
([Open Math Swarm](https://github.com/AccelerateHumanity/open-math-swarm)) and Questions 14, 15 and 16
([Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures)) in December 2026. We do not use
their results.

**What we add.** The sequence of clopen sets does not have to converge (Lemma 2). This shows that a compact
set in a space with property (5.1) meets only finitely many quasi-components. We also prove the converse:
if every compact set K meets only finitely many components, then a selection g for Σ(X) extends to C(X)
by f(K) = g(E(K)), where E(K) is the finite set of the first and last points of K in the components that
it meets. The main work is the proof that f is continuous. It rests on a lemma about moving one point of a
finite set inside a component (Lemma 4).

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | Questions 36–42, Propositions 5.1–5.3, Corollaries 5.4, 5.15 and 5.17, Theorems 5.14 and 5.18 | the arXiv version read, the journal version not |
| V. Gutev, T. Nogura, *Vietoris continuous selections and disconnectedness-like properties*, Proc. Amer. Math. Soc. 129 (2001) | components and quasi-components agree (Theorem 4.1) | quoted from the first paper |
| E. Michael, *Topologies on spaces of subsets*, Trans. Amer. Math. Soc. 71 (1951) | Lemmas 7.2 and 7.4, Propositions 7.6 and 7.8: selections on connected and locally connected spaces | quoted from the first paper |
| S. Eilenberg, *Ordered topological spaces*, Amer. J. Math. 63 (1941) | the order on a connected space is unique up to reversal | quoted from the first paper |
| V. Gutev, arXiv:2401.14384, arXiv:2504.18660 and arXiv:2606.01431 (2024–2026) | later papers on hyperspace selections; we found none of the seven questions answered there | searched |
| A. Haar, D. König, *Über einfach geordnete Mengen*, J. Reine Angew. Math. 139 (1910) | compactness by first and last points | quoted from the first paper |

## How this was made

AI agents (Claude, by Anthropic) found the theorems and the proofs, wrote the Lean file and wrote this
text, on 29 December 2026. Other AI agents that saw nothing but the statement and the proof searched it for
an error and found none. No human mathematician has taken part yet. Corrections and references to earlier
work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
