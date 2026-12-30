# Extending continuous selections from finite sets to compact and closed sets

## 1. Statements

All spaces are Hausdorff and nonempty. For a space X let **Σ(X)**, **C(X)** and **F(X)** be the
families of its nonempty finite, compact and closed subsets, with the Vietoris topology. Its basic
open sets are

⟨N; N₁, …, N_l⟩ = {S : S ⊂ N, and S meets each of N₁, …, N_l}, where N, N₁, …, N_l are open in X.

A *continuous selection* for a family 𝒟 of sets is a continuous map g : 𝒟 → X with g(S) ∈ S for every S ∈
𝒟. A *weak selection* is a selection for the family of all sets with one or two points. We study two
properties of X:

* **(5.1)** Σ(X) has a continuous selection, and each one extends to a continuous selection for C(X).
* **(5.3)** Σ(X) has a continuous selection, and each one extends to a continuous selection for F(X).

The names are those of V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2; we call this
paper [G]. The *quasi-component* of a point is the intersection of all clopen sets that contain it. A
space is *totally disconnected* if its quasi-components are points. It is *scattered* if every nonempty
subset S has an *isolated point*, that is, a point p with V ∩ S = {p} for some open V.

**Theorem 1.** X has property (5.1) if and only if Σ(X) has a continuous selection and every compact
subset of X meets only finitely many components of X.

**Theorem 2.** X has property (5.3) if and only if Σ(X) has a continuous selection, X is compact, and X
has only finitely many components.

**Corollary.** The answers to Questions 36–42 of [G] are positive:

* Q36: Every locally connected space with a continuous weak selection has property (5.1).
* Q37: If X has a clopen partition into spaces with property (5.1), then X has property (5.1).
* Q38: Every first countable totally disconnected space with property (5.1) is discrete.
* Q39: If X is totally disconnected and has property (5.1), then Σ(X) = C(X), that is, every compact
  subset of X is finite.
* Q40: Every scattered space with property (5.3) is finite.
* Q41: If X has property (5.3) and every continuous selection f for F(X) is a zero-selection (f(S) is an
  isolated point of S for every S ∈ F(X)), then X is finite.
* Q42: In a scattered space with property (5.3) every continuous selection for F(X) is a zero-selection.

## 2. Compact sets meet finitely many quasi-components

The idea of the first two proofs is Gutev's. His Theorem 5.14 in [G] treats a sequence of clopen sets
that converges to a point. The new observation is that the convergence is not needed.

**Lemma 1.** Let h be a continuous selection for Σ(X), let U₀, U₁, U₂, … be pairwise disjoint clopen
sets, and let c(n) ∈ {0, …, n} for every n. Then Σ(X) has a continuous selection g with the following
property: if a finite set S lies in U₀ ∪ … ∪ Uₙ and meets each of U₀, …, Uₙ, then g(S) ∈ U_{c(n)}.

*Proof.* Let Ωₙ be the set of all S ∈ Σ(X) that lie in U₀ ∪ … ∪ Uₙ and meet each of U₀, …, Uₙ. The sets Ωₙ
are open and pairwise disjoint. We show that their union Ω is closed in Σ(X). Let S ∈ Σ(X) \ Ω. Since S is
finite and the sets U_i are pairwise disjoint, there is a least m with S ∩ U_m = ∅. Put W = U₀ ∪ … ∪
U_{m−1}, a clopen set. Then S ⊄ W, because otherwise S = ∅ (if m = 0) or S ∈ Ω_{m−1}. So S belongs to the
open set 𝒩 = {T : T ∩ U_m = ∅ and T ⊄ W}. No T ∈ 𝒩 belongs to a set Ωₙ: since T misses U_m, we would have
n < m, and then T ⊂ U₀ ∪ … ∪ Uₙ ⊂ W, which is false.

Put g(S) = h(S ∩ U_{c(n)}) for S ∈ Ωₙ, and g(S) = h(S) for S ∉ Ω. The sets Ωₙ and Σ(X) \ Ω are open and
form a partition of Σ(X). If U is clopen, then S ↦ S ∩ U is continuous on {S : S ∩ U ≠ ∅}, because S ∩ U ⊂
N if and only if S ⊂ N ∪ (X \ U), and S ∩ U meets N if and only if S meets N ∩ U. So g is a continuous
selection. ∎

**Lemma 2.** Let 𝓗 be a family with Σ(X) ⊂ 𝓗 ⊂ F(X). Suppose that Σ(X) has a continuous selection and
that each one extends to a continuous selection for 𝓗. Let U₀, U₁, … be pairwise disjoint clopen sets
and xₙ ∈ Uₙ. Then the closure T of {x₀, x₁, x₂, …} does not belong to 𝓗.

*Proof.* Apply Lemma 1 with c(n) = 0 for even n and c(n) = n for odd n, and let f be an extension of g to
𝓗. Put Tₙ = {x₀, …, xₙ}. Then f(Tₙ) = x₀ for even n and f(Tₙ) = xₙ for odd n. The increasing sequence Tₙ
converges to T in the Vietoris topology: every Tₙ lies in T, and an open set that meets T contains some
x_k and so meets Tₙ for all n ≥ k. Suppose that T ∈ 𝓗. Then f(Tₙ) → f(T). Since X is Hausdorff, the even n
give f(T) = x₀. So the points xₙ with odd n converge to x₀. But U₀ is a neighbourhood of x₀ that contains
no xₙ with n ≥ 1, a contradiction. ∎

**Proposition 3.** If X has property (5.1), then every compact subset of X meets only finitely many
quasi-components of X. If X has property (5.3), then X has only finitely many quasi-components.

*Proof.* Let K be a compact set, or in the second case K = X, and suppose that K meets infinitely many
quasi-components. We construct clopen sets X = A₀ ⊃ A₁ ⊃ A₂ ⊃ … such that K ∩ Aₙ meets infinitely many
quasi-components and K meets Uₙ = Aₙ \ Aₙ₊₁. Given Aₙ, choose two quasi-components that meet K ∩ Aₙ and a
clopen set H that contains one of them and misses the other. Every quasi-component lies in H or in X \ H.
So one of the two sets K ∩ Aₙ ∩ H and K ∩ Aₙ \ H meets infinitely many quasi-components. Let Aₙ₊₁ be the
corresponding set Aₙ ∩ H or Aₙ \ H. The other one is Uₙ, and it meets K.

The sets Uₙ are clopen and pairwise disjoint. Choose xₙ ∈ K ∩ Uₙ, and let T be the closure of
{x₀, x₁, …}. It is a closed subset of K. So T ∈ C(X) in the first case and T ∈ F(X) in the second case. This
contradicts Lemma 2. ∎

## 3. Weak selections and components

This section collects known facts (S. Eilenberg, E. Michael, V. Gutev and T. Nogura). We give proofs to
keep the text complete.

An *open tournament* on X is a relation < such that for x ≠ y exactly one of x < y and y < x holds, x < x
never holds, and {(x, y) : x < y} is open in X × X. A continuous weak selection σ defines an open
tournament: x < y if x ≠ y and σ({x, y}) = x. Indeed, {(x, y) : x < y} is the set of all (x, y) with x ≠ y
and σ({x, y}) ≠ y. This set is open, because (x, y) ↦ σ({x, y}) is continuous and X is Hausdorff. We write
x ≤ y if x < y or x = y.

Let < be an open tournament on X. The sets {t : t < x} and {t : x < t} are open, so {t : x ≤ t} and
{t : t ≤ x} are closed. The reversed relation is also an open tournament. So every statement below remains
true if < and > are interchanged, and we refer to this as *symmetry*.

**(F1)** *If C is connected and x ∉ C, then x < t for all t ∈ C, or t < x for all t ∈ C.*
The two sets {t ∈ C : x < t} and {t ∈ C : t < x} are open in C and form a partition of C.

**(F2)** *On a connected set C the relation < is a linear order.*
We have to show that it is transitive. Let a < b and b < c in C, and suppose that a < c is false. Then
a ≠ c, because a < b and b < a exclude each other. So c < a. The set {t ∈ C : c < t < b} contains a
and does not contain b. It is open in C. It is equal to {t ∈ C : c ≤ t ≤ b}, because c ≤ b is false. So
it is also closed in C, a contradiction.

**(F3)** *Let C be connected and let a < b in C. Then there is a point t ∈ C with a < t < b. The set
{t ∈ C : a < t ≤ b} is connected, and a lies in its closure.*

First part: if there is no such t, then C is the union of the two disjoint nonempty open subsets
{t ∈ C : t < b} and {t ∈ C : a < t}, because by (F2) a point t ∈ C with b ≤ t satisfies a < t.

Next let c ∈ C, and let R = {t ∈ C : c < t} be nonempty. Then c lies in the closure of R, because
otherwise R is clopen in C. We show that R is connected. Suppose that R is the union of two disjoint
nonempty sets A and B that are open in R. They are open in C. The closure of A in C is contained in
A ∪ {c}, and the same is true for B. The set A ∪ {c} is connected: suppose that it is the union of two
disjoint relatively clopen sets P and Q with c ∈ P. Then Q is open in A, so it is open in C, and Q is
closed in C because the closure of Q in C lies in A ∪ {c}. So Q = ∅. In the same way B ∪ {c} is connected.
Let a′ ∈ A and b′ ∈ B. Then c < b′, and (F1) for the connected set A ∪ {c} and the point b′ gives a′ < b′.
In the same way c < a′ gives b′ < a′, a contradiction.

By symmetry C′ = {t ∈ C : t < b} is connected, and it contains a. We apply the preceding paragraph to C′
and a. The set {t ∈ C′ : a < t} = {t ∈ C : a < t < b} is nonempty by the first part, it is connected, and a
lies in its closure. The symmetric statement for the connected set {t ∈ C : a < t} and its point b shows
that b also lies in its closure. So the set remains connected if we add b.

**(F4)** *Let C be a component of X and a, b ∈ C. Then {x ∈ X : a < x < b} ⊂ C.* This follows from (F1).

**(F5)** (Gutev and Nogura, 2001) *Every quasi-component Q of X is connected, so it is a component.*
First we show that (F1) and (F4) hold for Q in place of C. Let x ∉ Q, and choose a clopen set H with Q ⊂ H
and x ∉ H. Then {t ∈ H : t < x} = {t ∈ H : t ≤ x} is clopen in X, so it contains Q or misses Q. This is
(F1), and (F4) follows. We do not use (F2) for Q: a first point of Q is a point a ∈ Q with a < t for all
other t ∈ Q, and last points are defined in the same way.

Suppose now that Q is the union of two disjoint nonempty relatively closed sets A and B. They are closed
in X, because Q is closed in X. A clopen subset of X cannot contain A and miss B. Suppose that for every t
∈ A there are a′, b′ ∈ Q with a′ < t < b′. Then by (F4) the open set {x : a′ < x < b′} \ B is a
neighbourhood of t that lies in A. So A is open in X, and therefore clopen, a contradiction. Hence A
contains a first point or a last point of Q. The same is true for B. Since Q has at most one first point
and at most one last point, one of the sets A and B contains the first point a of Q and the other one
contains the last point b of Q. We may assume that a ∈ A and b ∈ B.

Put D = A ∪ {x : x < a} and E = B ∪ {x : b < x}. By (F1) for Q, the space X is the disjoint union of D and
E. We have D = ({x : x < b} \ B) ∪ {x : x < a}, because a point x < b outside Q satisfies x < a by (F1). So
D is open, and by symmetry E is open. So D is clopen, contains a and does not contain b. This is a
contradiction, because Q is a quasi-component. ∎

*Proof of Theorem 1, first half.* If X has property (5.1), then by Proposition 3 every compact set meets
only finitely many quasi-components, and by (F5) these are the components of X. ∎

## 4. Proof of Theorem 1, second half

Let g be a continuous selection for Σ(X), and suppose that every compact subset of X meets only finitely
many components of X. Let < be the open tournament defined by g. We have to extend g to C(X).

**Lemma 4 (moving a point).** *Let R be a finite set and C a connected set, let a, q ∈ C with a < q and
q ∉ R, and suppose that no point t ∈ R ∩ C satisfies a < t < q. If g(R ∪ {q}) = q, then g(R ∪ {a}) = a. If
g(R ∪ {q}) = r ∈ R, then g(R ∪ {a}) = r. By symmetry the same is true if q < a and no point of R ∩ C lies
between q and a.*

*Proof.* The set J = {t ∈ C : a < t ≤ q} is connected, a lies in its closure by (F3), and J ∩ R = ∅. The map
φ(t) = g(R ∪ {t}) is continuous on X. The finitely many sets {t ∈ J : φ(t) = t} and {t ∈ J : φ(t) = s} with
s ∈ R are closed in J. They cover J, and they are pairwise disjoint because J ∩ R = ∅. So one of them is
equal to J. By the continuity of φ at a, if φ(t) = t for all t ∈ J, then φ(a) = a, and if φ(t) = r for all
t ∈ J, then φ(a) = r. ∎

**Lemma 5.** *Let S be a finite set, C a connected set and q ∈ C, and suppose that S ∩ C contains a point
before q and a point after q. Then g(S ∪ {q}) = g(S).*

*Proof.* We may assume that q ∉ S. Let a be the last point of S ∩ C before q, and let b be the first point
of S ∩ C after q. We have S ∪ {a} = S ∪ {b} = S. If g(S ∪ {q}) = q, then Lemma 4 with R = S gives
g(S) = a and g(S) = b, a contradiction. So g(S ∪ {q}) = r ∈ S, and Lemma 4 gives g(S) = r. ∎

**The extension.** Let K ⊂ X be compact and nonempty, and let C₁, …, C_k be the components that meet K.
The set K ∩ C_i is compact. So it has a first point m_i: otherwise the open sets {t : s < t} with s ∈ K ∩
C_i cover K ∩ C_i, and the first point of the finite set of all s in a finite subcover is not covered. By
symmetry K ∩ C_i has a last point M_i. Let E(K) be the finite set of all points m_i and M_i, and put

f(K) = g(E(K)).

Clearly f(K) ∈ K. If we add the points of S \ E(K) one by one, then Lemma 5 gives

(1)  g(S) = f(K) for every finite set S with E(K) ⊂ S ⊂ K.

In particular f(K) = g(K) if K is finite. It remains to prove that f is continuous.

**Continuity.** Fix K, and put E = E(K) and x = f(K) = g(E). Let O be an open neighbourhood of x. We show:

(2)  K has an open neighbourhood 𝒩 = ⟨N; N₁, …, N_l⟩ in F(X) with g(S) ∈ O for every finite S ∈ 𝒩.

This is enough. Let K′ ∈ 𝒩 be compact. Choose a finite set S with E(K′) ⊂ S ⊂ K′ that meets each N_j. Then
S ∈ 𝒩, and (1) gives f(K′) = g(S) ∈ O.

*Choice of 𝒩.* Let C₁ be the component that contains x. Then x = m₁ or x = M₁. If we reverse the open
tournament, then m_i and M_i change places, but g, E(K) and f remain the same, and Lemmas 4 and 5 hold for
every open tournament. So we may assume that x = m₁. Choose pairwise disjoint open sets U_s ∋ s for s ∈ E,
and put O′ = O ∩ U_x. There are open sets P and G with x ∈ P ⊂ O′ and K ∩ C₁ ⊂ G such that

(3)  if w ∈ C₁ ∩ G and w < q for some q ∈ C₁ ∩ P, then w ∈ O′.

If K ∩ C₁ ⊂ O′, then P = G = O′ will do. Otherwise let z be the first point of the compact set (K ∩ C₁) \
O′. Then x < z, and by (F3) there is a c ∈ C₁ with x < c < z. Put P = {t ∈ O′ : t < c} and G = O′ ∪ {t : c
< t}.

Since g is continuous at E, there is a neighbourhood ⟨N′; N′₁, …, N′_j⟩ of E such that g(S) ∈ U_x for every
finite set S in this neighbourhood. For s ∈ E let V_s be the intersection of U_s, N′, all sets N′_i with
s ∈ N′_i, and, if s = x, the set P. Then V_s is an open neighbourhood of s, and

(4)  if a finite set S lies in V = ⋃_{s ∈ E} V_s and meets each V_s, then g(S) ∈ V_x.

Indeed, such a set S belongs to ⟨N′; N′₁, …, N′_j⟩, so g(S) ∈ U_x. Also g(S) ∈ S lies in some V_s ⊂ U_s,
and the sets U_s are pairwise disjoint. So s = x.

Let 𝒩 be the set of all closed sets S such that

* S ⊂ V ∪ I, where I is the union of the open sets {t ∈ X : m_i < t < M_i}, i = 1, …, k,
* S ⊂ G ∪ (X \ C₁),
* S meets each V_s, s ∈ E.

These are open conditions, because the sets V, I, G, V_s and X \ C₁ are open. The set K satisfies them: a
point of K \ E lies strictly between some m_i and M_i, we have K ∩ C₁ ⊂ G, and s ∈ K ∩ V_s for s ∈ E.

*Proof of (2).* We use induction on the number of points of S \ V. Let S ∈ 𝒩 be finite, and suppose that
g(S′) ∈ O for all finite S′ ∈ 𝒩 such that S′ \ V has fewer points than S \ V. If S ⊂ V, then g(S) ∈ V_x ⊂
O by (4). By (F4) every point q ∈ S \ V lies in some C_i, and m_i < q < M_i.

*Case 1: there is a point q ∈ S \ V with q ≠ g(S).* Let q ∈ C_i and R = S \ {q}. If R ∩ C_i contains a point
before q and a point after q, let S′ = R. Then g(S′) = g(S) by Lemma 5. If R ∩ C_i contains no point before
q, let S′ = R ∪ {m_i}. If it contains points before q but no point after q, let S′ = R ∪ {M_i}. In these two
cases g(S′) = g(S) by Lemma 4, because g(R ∪ {q}) ≠ q. Always S′ ∈ 𝒩, because E ⊂ K ∩ V and q ∉ V, and
S′ \ V has one point less than S \ V. By induction g(S) = g(S′) ∈ O.

*Case 2: S \ V = {w} with w = g(S).* This is the only other case, because now every point of S \ V is
equal to g(S). Let w ∈ C_i and R = S \ {w}. The finite set R lies in V and meets each V_s.
We have g(R ∪ {w}) = w.

(a) Suppose that R ∩ C_i contains no point before w. Then g(R ∪ {m_i}) = m_i by Lemma 4, and (4) gives
m_i ∈ V_x. Since the sets V_s are pairwise disjoint, m_i = x.

(b) Suppose that R ∩ C_i contains no point after w. Then M_i = x in the same way. So i = 1 and
M₁ = x = m₁, which contradicts m₁ < w < M₁.

So (b) is impossible, and R ∩ C_i contains a point after w. If it also contained a point before w, then
Lemma 5 would give w = g(S) = g(R) ∈ R, which is false. So we are in case (a). Hence m_i = x and i = 1.
Let q be the first point of R ∩ C₁ after w. By Lemma 4 we can move w to q, and we get g(R) = g(R ∪ {q}) =
q. So q ∈ V_x ⊂ P by (4). Since w ∈ S ∩ C₁ ⊂ G and w < q, (3) gives g(S) = w ∈ O′ ⊂ O. ∎

## 5. Proof of Theorem 2

**Lemma 6.** *Let < be an open tournament on X and let Q ⊂ X be closed and connected. For S ∈ Σ(Q) let min S
be the first point of S. Then min is a continuous selection for Σ(Q).*

*Proof.* By (F2), < is a linear order on Q, so min S exists. Let O be an open neighbourhood of x = min S. As
in Section 4 (with S, Q and O in place of K, C₁ and O′) there are open sets P and G with x ∈ P ⊂ O and S ⊂ G
such that w ∈ O whenever w ∈ Q ∩ G and w < q for some q ∈ Q ∩ P. If a finite set S′ ⊂ Q lies in G and
meets P, then min S′ ∈ O. ∎

*Necessity.* Let X have property (5.3). By Proposition 3 and (F5), X has only finitely many components. So
each component Q is clopen. It remains to show that Q is compact. Let h be a continuous selection for Σ(X),
and let < be an open tournament on X.

Put g(S) = min(S ∩ Q) if S ∩ Q ≠ ∅, and g(S) = h(S) otherwise. This is a continuous selection for Σ(X),
because Q is clopen. Let f be an extension of g to F(X). We claim that f(T) is the first point of T for
every nonempty closed set T ⊂ Q. Suppose that q ∈ T and q < f(T). The set {t : q < t} is a neighbourhood
of f(T). Every neighbourhood of T in F(X) contains a finite set S ⊂ T with q ∈ S. So by the continuity of
f there is such a set with q < f(S). But f(S) = min S, a contradiction. So every nonempty closed subset of
Q has a first point. The same argument for the reversed tournament (the selection g is now built from the
last points, and (5.3) extends it as well) shows that every nonempty closed subset of Q has a last point.

Let 𝒰 be a cover of Q by open sets, let a be the first point of Q, and let A be the set of all t ∈ Q such
that [a, t] = {s ∈ Q : s ≤ t} is covered by finitely many members of 𝒰. Then a ∈ A, and A contains with
each point all smaller points of Q. Since Q has a last point, it is enough to show that A = Q. Suppose
that A ≠ Q, and let z be the first point of the closure of Q \ A. Choose U ∈ 𝒰 with z ∈ U.

If the closed set {t ∈ Q \ U : t ≤ z} is empty, then [a, z] ⊂ U. Otherwise it has a last point y. Then y <
z, so y is not in the closure of Q \ A. So y ∈ A, and [a, z] ⊂ [a, y] ∪ U. In both cases z ∈ A.

If the closed set {t ∈ Q \ U : z ≤ t} is empty, then Q ⊂ [a, z] ∪ U is covered by finitely many members of
𝒰, so A = Q, a contradiction. Otherwise it has a first point y′. Then z < y′, and by (F3) there is a t ∈ Q
with z < t < y′. We have [a, t] ⊂ [a, z] ∪ U, so t ∈ A. So Q \ A is contained in the closed set
{s ∈ Q : t ≤ s}, which does not contain z. This contradicts the choice of z. So Q is compact.

*Sufficiency.* If X is compact, then F(X) = C(X). If X has only finitely many components, then every compact
subset of X meets only finitely many of them. So Theorem 1 applies. ∎

## 6. Proof of the Corollary

**Q39.** In a totally disconnected space the quasi-components are points. So Proposition 3 says that every
compact set is finite.

**Q38.** Suppose that p is not isolated. Since X is first countable, some sequence of points different
from p converges to p. Together with p it forms a compact set, which is infinite because a sequence with
finitely many values that converges to p must take the value p. This contradicts Q39.

**Q40.** By Theorem 2, X has only finitely many components, so they are clopen. A component Q has an
isolated point p. The set {p} is open in Q, so it is clopen in X. Since Q is connected, Q = {p}. Hence X
is finite.

**Q41.** By (5.3) there is a continuous selection f for F(X), and by assumption it is a zero-selection.
Let S be a nonempty set. Then f(cl S) is an isolated point of cl S. So it belongs to S and is an isolated
point of S. Hence X is scattered, and Q40 applies.

**Q42.** By Q40, X is finite. So X is discrete, and every selection is a zero-selection.

**Q36 and Q37.** We use the following remark. Let 𝒫 be a partition of X into clopen sets, and for every P
∈ 𝒫 let h_P be a continuous selection for Σ(P). Fix a linear order of 𝒫. For S ∈ Σ(X) let P(S) be the
first member of 𝒫 that meets S, and put g(S) = h_{P(S)}(S ∩ P(S)). Let S ∈ Σ(X). If S′ ∈ Σ(X) lies in the
union of those members of 𝒫 that meet S, and S′ meets P(S), then P(S′) = P(S). So P(·) is constant near S,
and g is a continuous selection for Σ(X). Moreover, a compact subset of X meets only finitely many members
of 𝒫.

Q36: The components of a locally connected space form a partition into clopen sets. Let < be the open
tournament of a continuous weak selection. By Lemma 6 the map min is a continuous selection for Σ(P) for
every component P. So Σ(X) has a continuous selection, and Theorem 1 applies.

Q37: Let 𝒫 be a partition of X into clopen sets with property (5.1). By the remark Σ(X) has a continuous
selection. Let K ⊂ X be compact. It meets only finitely many P ∈ 𝒫. For each of them K ∩ P is compact, so by
Theorem 1 it meets only finitely many components of P. The components of P are the components of X that lie
in P. So K meets only finitely many components of X, and Theorem 1 applies to X. ∎
