# GKZSeries for Macaulay2 manual

Formal series solutions and structure analysis of homogeneous GKZ systems in Macaulay2, in exact arithmetic.

## 1. Installation

The package is a single file `GKZSeries.m2` for Macaulay2 1.24 or later. It uses only `Core` and the
package `Polyhedra`, which is distributed with Macaulay2.

```
installPackage("GKZSeries", FileName => "path/to/GKZSeries.m2")
needsPackage "GKZSeries"
```

The tests run with `M2 --script tests/run-tests.m2` in the package directory.

## 2. Quick start

```
needsPackage "GKZSeries"
G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
triangulation G          -- {{0, 1}, {1, 3}}
normalizedVolume G       -- 4
gkzRank G                -- 5
rankJump G               -- 1
logarithmicProfile G     -- {5, 0, 0}
eulerKoszulRanks G       -- {5, 1, 0}
B = seriesBasis G
seriesString(B#2, 12)    -- "x0^(-1)*x1^2"
```

## 3. Mathematical background

Let `A` be an integer matrix of rank `d` with `n` columns whose row space contains `(1, …, 1)`, let `β` be a
rational vector and let `w` be a weight for which the initial ideal `in_w(I_A)` of the toric ideal is a
monomial ideal. The package computes the formal series solutions of the GKZ system `H_A(β)` in the
direction of `w` and the algebraic data that controls their logarithms, for every parameter `β`,
resonant or not.

The computation follows [HG].

- The weight `w` gives the regular triangulation `Δ_w` ([HG] §2.1, [St] Theorem 8.3). The solutions
  split along exponent lattices `Λ` ([HG] Lemma 2.2). For each lattice, the set `U` of nonintegral
  coordinates and the good faces of `Δ_w` relative to `U` define a module of Stanley–Reisner type
  `N_Λ` of a relative simplicial complex, which we call the relative face module.
- The births of the good faces give a filtration `N_r` of `N_Λ` by generating degrees ([HG] Lemma 3.1).
  With the forms `Θ` of the Euler operators, `h_r(D) = dim H_0(Θ; N_Λ/N_r)_D`, and these numbers give
  the generating function `P(t)` of the logarithmic degrees of the coefficients, the holonomic rank
  `P(1)` and the cumulative numbers `C_q` ([HG] Theorem 1.1).
- Bases of series adapted to the filtrations are constructed lattice by lattice ([HG] Propositions 2.5
  and 3.4), with the leading coefficients and their logarithmic degrees ([HG] Proposition 3.6).
- The series basis is adapted to the full logarithmic degree ([HG] Proposition 3.4), but not to the least
  weight and the logarithmic degree of the terms of least weight. The distribution of the leading logarithmic
  degrees and the joint distribution with the full logarithmic degrees are counts over a basis adapted to all
  three at the same time ([HG] Proposition 3.6 (1) and (2)); in general they differ from the counts over the
  elements of the series basis. The joint series basis is such a basis, obtained from the series basis by an
  upper unitriangular change of basis in each lattice and degree, and its elements realize these counts.
- A support is realized, and the lowest points of its stratum are actual exponents, when some series has a
  term of least weight at a lowest point of the stratum ([HG] §6.2, first paragraph). For a weight that is
  generic with respect to the lattice, these agree with the exponents in the sense of [SST] by
  [Ok] Theorem 7.11 (2); for other weights, lowest points of several strata may share the least weight.
- The Koszul homology of `Θ` on `N_Λ` gives the ranks of all Euler–Koszul homology modules
  ([HG] Theorem 4.5, Corollary 5.3). The rank jump is the sum of the contributions of the lattices, and
  a lattice contributes exactly when `N_Λ` is not Cohen–Macaulay ([HG] Lemma 5.1, Corollary 5.4).
- Near `β`, the same data at `β + η` come from links of faces ([HG] Lemma 5.9, Theorem 5.10,
  Corollary 5.11), and the parameters where the Euler–Koszul ranks jump are cut out by ideals of minors
  of a minimal free resolution ([HG] Lemma 5.7, Corollary 5.8).
- For an integer `k ≥ 1`, the local quotient `Q_k = 𝒩/𝔫^k 𝒩` of the parameter module, `𝔫 = (b - β)`, is
  finite-dimensional, and its dual is the space `Sol_k` of formal series `f` with `I_A f = 0` and
  `(ℰ - β)^α f = 0` for `|α| = k` ([HG] Lemma 4.1, Theorem 4.5 (2), Proposition 4.9). The package gives
  the dimensions of `Q_k` by lattice and degree and a basis of `Sol_k` as truncated logarithmic series. The
  variables `s_U` are kept ([HG] Remark 4.11). The power `𝔫^k 𝒩` vanishes in the degrees below `k` plus the
  least size of a good face (in particular below `k`, and in every degree when `e_Λ = 0`); there every monomial
  is a basis element, the dual basis takes coefficients, and no dense matrix is built.
- Standard pairs and fake exponents follow [SST] Theorem 3.2.10.
- For each simplex `τ` of `Δ_w` and each class `μ`, the classes of the exponents of the logarithm-free
  series of [Sa] are described by the good faces of the exponent lattices, and those that do not come
  from proper faces of `τ` by the minimal good faces ([HG] Lemma 6.1, Proposition 6.2).
- The numbers `c_p(s,t;D)` can also be computed from the relative links of the faces of the birth
  interval ([VK] Theorem 3.3, Corollary 3.4) and from a bipartite graph of the relative links, whose
  cycles give the kernels by a single rank ([VK] Proposition 4.4, `k_z = μ + ℓ - rank Q`). When the projected columns vary, the jump ideals of the Koszul differential
  follow [VK] Theorem 4.5 and Corollaries 4.8 and 4.9. The spectral sequence of the filtration follows
  [VK] Theorem 5.4.

References

- [HG] R. Nakano, [*Logarithmic series solutions and rank jumps of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/logarithmic-series-rank-jumps/logarithmic-series-rank-jumps.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [VK] R. Nakano, [*Variation of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/koszul-column-variation/koszul-column-variation.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [CP] R. Nakano, [*Partitions of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/koszul-column-partitions/koszul-column-partitions.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [SST] M. Saito, B. Sturmfels and N. Takayama, *Gröbner Deformations of Hypergeometric Differential Equations*, Springer, 2000.
- [St] B. Sturmfels, *Gröbner Bases and Convex Polytopes*, American Mathematical Society, 1996.
- [Ok] G. Okuyama, *Finite directional coefficient modules over Euler fibers of A-hypergeometric systems*, preprint, arXiv:2609.02449v3.
- [Sa] M. Saito, *Logarithm-free A-hypergeometric series*, arXiv:math/0012257.

## 4. Input assumptions

- `A` is an integer matrix. Its rows may be dependent; the package keeps a maximal set of independent
  rows, and the Euler equations must be consistent for the lattices to exist (otherwise
  `isConsistent G` is false and the space of solutions is zero).
  For inconsistent Euler equations, the Euler operators of all rows generate the unit ideal:
  `fakeIndicialIdeal G` is `{1}`, the fake exponents, the unrealized fake exponents, the actual
  exponents, the series basis and `latticeContributions G` are empty, the profiles are zero,
  `gkzRank G` and `rankJump G` are 0, and `normalizedVolume G` is unchanged. The standard pairs do not
  depend on `β`. The rank jump `gkzRank G - normalizedVolume G` is used for consistent systems only,
  where a negative value is an internal check failure; the identities with the sum of the excesses and the
  alternating sum of the higher Euler–Koszul ranks are checked there. These results do not depend on the
  order of the rows.
- The row space of `A` contains `(1, …, 1)` (homogeneity). Otherwise the input is refused as
  unsupported.
- `β` and `w` are exact rational numbers, given as integers, rationals or strings such as `"-3/4"`.
  Floating-point numbers are refused. Symbolic parameters are not supported.
- `w` must be generic: `in_w(I_A)` must be a monomial ideal for the convention that the initial term is
  the term of largest weight. Otherwise the input is refused; the package never perturbs `w`.
- Indices of columns, faces, lattices and degrees are integers starting at 0.
- Weight bounds for truncation and substitution must be nonnegative exact rationals.
  A box uses exact rational corners. The enumeration intersects each stratum with the box
  before computing coefficients.
- Three kinds of stops are distinguished: invalid input, unsupported input and a resource limit. A
  resource limit never means that a space is zero.
- For the relative face module, the projected columns must have full row rank, the columns of every
  good face must be independent and the good faces must be closed under passing to larger faces in
  between (order-convex).

## 5. API reference

| Purpose | Function |
|---|---|
| Relative face module | `relativeFaceModule(columns, goodFaces, NVertices => n)` |
| `e`, good faces, births, minimal good faces | `nforms`, `goodFaces`, `faceBirths`, `minimalGoodFaces` |
| `c_p(s,t;D)` | `intervalHomology(N, s, t, p, D, Backend => "support")` (also `"direct"`, `"link"`, `"cycles"`) |
| Number of independent cycles of the `"cycles"` backend | `cycleCount(N, s, t, p, D)` |
| Number of edges of its cycle graphs, compared with the limit | `cycleEdgeCount(N, s, t, p, D)`; `intervalHomology(…, Backend => "cycles", CycleLimit => 500)` |
| Graph, cut edges, `μ`, `ℓ`, `λ`, `Q` and its rank for each degree `z` ([VK] Proposition 4.4) | `cycleData(N, s, t, p, D, CycleLimit => 500)` |
| All nonzero `c_p(s,t;D)`, `h_r(D)` | `intervalHomologyTable N`, `quotientDimensions N` |
| `P(t)`, `C_q`, logarithm-free solutions, `P(1)` | `logarithmicProfile`, `cumulativeDimensions`, `logarithmFreeDimension`, `solutionDimension` |
| Koszul homology and its sums | `koszulDimensions`, `eulerKoszulRanks` |
| Spectral sequence of the filtration | `spectralSequenceData(N, Verify => false)`, `imageRankDirect(N, p, s, t, D)` |
| GKZ system | `gkzSystem(A, beta, w)`, `isConsistent`, `systemRank` |
| Toric ideal, initial ideal, triangulation, volume | `toricIdeal`, `initialIdeal`, `triangulation`, `normalizedVolume` |
| Facets with their lattice indices | `simplexIndices` |
| Exponent lattices and their modules | `exponentLattices`, `relativeFaceModules` |
| Profile, holonomic rank, rank jump, Euler–Koszul ranks | `logarithmicProfile G`, `gkzRank`, `rankJump`, `eulerKoszulRanks G` |
| Base points and series bases | `canonicalBase`, `seriesBasis` |
| Basis adapted to the leading data and the change from `seriesBasis` | `jointSeriesBasis`, `jointBasisChange` |
| Coefficients and truncations | `seriesCoefficient(S, v)`, `truncatedSeries(S, K)`, `seriesInBox(S, lower, upper)`, `seriesString(S, K)` |
| Checks | `checkSeries(S, K)`, `checkBasisIndependence G` |
| Leading data | `leadingGroups`, `coefficientModules`, `leadingLogarithmicProfile`, `jointLogarithmicProfile` |
| Exponents | `standardPairs`, `fakeIndicialIdeal`, `fakeExponents`, `actualExponents`, `unrealizedFakeExponents` |
| Exponent classes of Saito `Ξ(τ, μ)` | `saitoExponentClasses G`, `saitoExponentClasses(G, sigma, x)` |
| Coefficients on strata | `restrictedCoefficientSpace(G, v0, family)` |
| Structure | `spectralSequenceData G`, `latticeContributions`, `parameterNeighborhood`, `nearbyParameter(G, eta)` |
| Jump ideals of the parameter | `jumpIdeals G` |
| Local quotient `Q_k` and solutions of the Euler conditions of order `k` | `localQuotient(G, k)`, `higherSolutionBasis(G, k)`, `checkHigherSolution(S, K)`, `checkHigherIndependence(G, k)` |
| Column variation | `columnJumpIdeals(columns, faces, s, t, p, D, NVariables => m)`, `rankDrop(J, point)` |
| Torsion at the origin (all `p`) and lifting (`p = 0`) | `torsionExponents J`, `liftableDimension(J, m)` |
| Changes under a specialization of the columns | `specializationChanges(lattices, point, NVariables => m)` |

`spectralSequenceData`, `faceBirths` and `gkzRank` avoid clashes with existing Macaulay2 names.

`leadingLogarithmicProfile G` and `jointLogarithmicProfile G` count the elements of `jointSeriesBasis G`,
not those of `seriesBasis G`; the two counts can differ. An element of `jointSeriesBasis G` has the type
`JointSeriesElement`, a subtype of `SeriesBasisElement`, and is accepted by the functions on series;
`checkSeries` also compares the least weight and the leading and full logarithmic degrees of its terms with its keys.

`restrictedCoefficientSpace(G, v0, family)` returns the coefficients of `x^v0` in the series solutions that vanish on the strata of the negative supports in `family` ([HG] §6.2). These coefficients form the Macaulay inverse system, with `s_j` acting as `∂/∂log x_j`, of the ideal `Q = (J + (As)I + Σ_{I in family} s^I) : s^{I(v0)}`. The result gives the reduced row echelon basis of this space of polynomials in `log x` and the reduced Gröbner basis of `Q`, both in the degree reverse lexicographic order. When `family` consists of the realized good faces of smaller lowest weight than the negative support of a lowest point `v0`, the space is nonzero exactly when `v0` is an actual exponent. A degree with more than 20000 monomials stops with a resource limit. The result is a hash table with the keys `"lattice"`, `"support"`, `"family"`, `"dimensions"`, `"basis"` and `"annihilator"`.

### Components of the results

| Result | Keys |
|---|---|
| `ExponentLattice` | `"label"`, `"lambda"`, `"U"`, `"V"`, `"eta"`, `"simplexCount"`, `"goodFaces"`, `"module"`, `"simplices"` |
| `spectralSequenceData N` | `"E1"`, `"differentialRanks"`, `"survivors"`, `"pages"`, `"imageRanks"` |
| `spectralSequenceData G` | `"lattices"`, `"E1"`, `"differentialRanks"`, `"EInfinity"`, `"pages"`, `"cancellationPages"`, `"coefficientImages"`, `"ranks"` |
| `latticeContributions G` (each) | `"lattice"`, `"simplexCount"`, `"profile"`, `"ranks"`, `"koszul"`, `"excess"`, `"cohenMacaulay"` |
| `parameterNeighborhood G` | `"epsilon"`, `"facets"`, `"inverses"`, `"links"`, `"jumpArrangement"`, `"strata"` |
| `nearbyParameter(G, eta)` | `"eta"`, `"method"`, `"pairs"`, `"labels"`, `"profile"`, `"ranks"` |
| `jumpIdeals G` | `"variables"`, `"betti"`, `"genericRanks"`, `"differentials"`, `"I"`, `"J"` |
| `columnJumpIdeals(...)` | `"nvariables"`, `"interval"`, `"p"`, `"D"`, `"genericRank"`, `"ideals"`, `"splitIdeals"`, `"orders"`, `"targetDimension"` |
| `saitoExponentClasses G` (each) | `"sigma"`, `"columns"`, `"vertices"`, `"mu"`, `"classes"` (each with `"label"`, `"U"`, `"face"`, `"minimal"`) |
| `specializationChanges(...)` | `"point"`, `"lattices"`, `"cumulativeChange"`, `"profileChange"`, `"genericProfile"`, `"pointProfile"` |
| `specializationChanges(...)`, each lattice | `"e"`, `"nu"`, `"quotientChanges"`, `"cumulativeChange"`, `"profileChange"`, `"genericProfile"`, `"pointProfile"`, `"intervalHomologyChanges"`, `"imageRankChanges"`, `"differentialRankChanges"` (hash tables with sequences as keys) |
| `JointSeriesElement` | the keys of `SeriesBasisElement` and `"weight"`, `"cardinality"`, `"leadingLogDegree"`, `"combination"` |

An ideal is a list of polynomials, each a list of `{exponents, coefficient}` in decreasing degree reverse
lexicographic order with leading coefficient one, and the list is the reduced Gröbner basis.

### Torsion and lifting at the origin

For a column variation, let `J` be the result of computing the jump ideals and let `ρ` be the
generic rank of the differential `δ : K_{p+1} → K_p` in degree `D`, with `0 ≤ p < D ≤ e`.
The target dimension is the number of rows of `δ`, including zero rows.
Both local queries require a single parameter `u` and check that the columns of every
maximal face of the interval are independent at `u = 0` ([VK] Remark 3.1). A failed check is an
invalid input. The global ideals and orders remain available even when this check fails.

Over `R = ℂ[[u]]`, write the orders of the jump ideals as `o_1,…,o_ρ` and set `o_{ρ+1} = 0`.
The positive differences `a_j = o_j − o_{j+1}` give the elementary divisors `u^{a_j}` of the torsion
of `H_p` in degree `D`. The exponent list retains multiplicities in nonincreasing order.
For `p = 0` and a positive integer `m`, the dimension of the space of functionals on the special
fiber that lift to `R/(u^m)` is `dim K_0 − ρ + #{j : a_j ≥ m}` ([VK] Corollary 4.9).

For example, take disjoint copies of [VK] Example 6.1 with `k = 1` and `k = 2`. Their differentials
in degree two form a direct sum. The target has dimension 14 and the generic rank is 12.
The orders `3,1,0,…,0` give exponents `2,1`, so the lifting dimensions are `4,3,2` for `m = 1,2,3`.

### Exponent classes of Saito

For a simplex `τ` of the regular triangulation given by `w`, including the empty simplex, [HG] §6.1
identifies `τ` with the set of the indices `j` with `a_j ∈ τ`; it contains the columns in the interior of
`τ` and of its faces and the repeated vertices. Let `σ(τ)` be the set of the indices `j` such that `a_j` is a
vertex of `τ` and `w_j < w_k` for every `k ≠ j` with `a_k = a_j`. By [HG] Lemma 6.1, `τ ↦ σ(τ)` is a
bijection onto `Δ_w`, and the functions take `τ` as the face `σ = σ(τ)` of `Δ_w`. The lattice `ℤA_τ` is
generated by all the columns on `τ`, and `E_τ(β)` is the set of the classes `[x] ∈ ℂA_τ/ℤA_τ` with
`β − x ∈ ℕA + ℤA_τ`. For `μ ∈ E_τ(β)`, `Ξ(τ, μ)` is the set of the classes `ℓ ∈ ℂ^n/ℤ^n` of exponent
lattices with `U(ℓ) ⊆ σ` such that `σ ∖ U(ℓ)` is a good face of the lattice and `[A_U c] = μ` for a lift
`c` of `ℓ_U`. By [HG] Proposition 6.2, `Ξ(τ, μ)` is in bijection with the classes modulo `L` of the set
`Exp^♭_w(τ, μ)` of [HG] §6.1, and a class comes from no pair `(τ', μ')` with a proper face `τ'` of `τ`
exactly when `σ ∖ U(ℓ)` is a minimal good face. The number of these classes over all pairs is the
dimension of the space of logarithm-free solutions.

The result lists the pairs `(τ, μ)` with nonempty `Ξ(τ, μ)`, ordered by the size of `σ`, then
lexicographically by `σ` and by `μ`, and the classes of each pair by their labels. A class `μ` is given by
the lexicographically least vector of `[0, 1)^σ` whose difference from the coordinates of a lift in the
basis of the columns of `σ` lies in `A_σ^{-1}ℤA_τ`. The query for one pair takes a lift `x` with one entry
for each row of `A`; the result depends only on the class of `x`, and its list of classes is empty when no
lattice satisfies the conditions, in particular when `[x] ∉ E_τ(β)`. A set that is not a face of `Δ_w`,
such as the index of a repeated vertex of larger weight, and a vector outside the span of the columns of
`σ` are invalid inputs.

The sets `Exp^♭_w(τ, μ)` impose `v_j ∈ ℕ` for every index `j ∉ σ(τ)`. They agree with the sets
`Exp_w(τ, μ)` of [Sa] when the columns of `A` are pairwise distinct; when two columns coincide, the sets
`Exp_w(τ, μ)` may give infinitely many classes modulo `L`, and the functions describe `Exp^♭_w(τ, μ)`.

## 6. Algorithms

The three implementations share the mathematical specification but not code; where the principle of a step can be changed, it differs between the languages.

| Step | Principle |
|---|---|
| Toric ideal | `saturate` of the ideal of the binomials of a basis of `ker A` |
| `in_w(I_A)` and genericity | `leadTerm(1, g)` of a Gröbner basis for the `Weights` order |
| Triangulation | `independentSets` of `in_w(I_A)` |
| Volume | `degree(S/I_A)`, compared with the sum over the triangulation |
| Residue classes `ℤA/ℤA_σ` | Smith normal forms of `A` and of `A_σ` in a basis of `ℤA` |
| Lattice index of a facet | The product of the invariant factors, compared with `abs(det A_σ)/g` |
| Semigroup membership | Integer programming with Gröbner bases (Conti–Traverso), without faces of the cone |
| Lattice points of strata | `latticePoints` of the package `Polyhedra` |
| Koszul homology `c_p(s,t;D)` | Hilbert functions of `HH_p` of `koszul` tensored with the subquotient `N_t/N_s` |
| Coefficient spaces `M_D` | Degree by degree: the candidates `s_j b` (`b` in the basis of the previous degree) and the generators `s^F` of the minimal good faces are reduced by the Gröbner basis of the presentation of `M` with one generator for each minimal good face (`coker` and `basis`); the greedy choice is `columnRankProfile`; the multiplication matrices give the dual coordinates of any monomial |
| Leading coefficient spaces | Hilbert functions of quotient rings for the dimensions; the basis is chosen in the coordinates of `M_D` modulo `A_{a-1}`, scanning only the candidates `s_j b` (`b` chosen in the previous degree) and `s^{I∪F}` (`I` in the group and `F` a minimal good face with `D` elements in `I∪F`) |
| Standard pairs | Built-in `standardPairs` |
| Jump ideals of a column variation | Smith form with gcd and lcm normalization in one variable, minors in several variables |
| Torsion and lifting | Form all consecutive differences of the orders and count the exponents at least `m` |
| Generic ranks for a specialization of the columns | Built-in `rank` over `QQ[u]` |
| Coefficients on strata | `quotient` of an ideal of `ℚ[s]` by `s^{I(v0)}`, and the dual basis of the normal forms of the monomials |
| Minimal free resolution for the jump ideals | `pushForward` and `res` |
| Dimensions of `Q_k` | `hilbertFunction` of the `B`-module of `pushForward` in degrees below `k` plus the least size of a good face, and of its quotient by `(y)^k` times itself in the remaining degrees |
| Basis of `Sol_k` | In the degrees below `k` plus the least size of a good face, the monomials in their order with the coefficient functionals (no Gröbner basis when this covers every degree). In the other degrees, normal forms modulo the ideal `𝔞^k J + IK` of `ℚ[s]`, chosen greedily in the order of the monomials; the dual basis by `solve`. The dense matrices of degree `D` are bounded by `6 m_D t_D + m_D^2 + t_D` entries, `t_D = binomial(n + D - 1, D)` |
| Cohen–Macaulay test | Auslander–Buchsbaum formula |
| `link` backend | Cohomology of the total complex of the double complex of relative links |
| Exponent classes of Saito | The class `μ` by reduction with a Hermite basis of `A_σ^{-1}ℤA_τ`; the classes coming from proper faces by a search for a proper face `σ'` with `U ⊆ σ'` and `σ' ∖ U` good ([HG] Proposition 6.2 (2)) |

## 7. Examples

```
H = gkzSystem({{1,1,1,1},{0,1,0,1},{0,0,1,1}}, {"0","0","0"}, {"0","0","0","1"})
logarithmicProfile H                        -- {1, 1, 0, 0}
seriesString((seriesBasis H)#1, 2)          -- "log(x0) - log(x1) - log(x2) + log(x3)"
G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
apply(latticeContributions G, c -> c#"excess")
(nearbyParameter(G, {1, 0}))#"ranks"
(jumpIdeals G)#"J"
```

## 8. Validation

Every value tested comes from hand computation, the literature or an independent reference
implementation of the author (not distributed), never from the output of this package. Agreement of the
three implementations (Risa/Asir, Macaulay2, Julia), which are written independently from the same
mathematical specification and use different principles where possible, is used as an additional check
and never as the only evidence.

- Shared test cases: 43 relative face modules (expected values from hand computation, [VK] Example 6.1 and
  the reference implementation), 24 GKZ systems with `d ≤ 3` and `n ≤ 4` (hand computation and examples of [HG]),
  12 series cases (hand computation; the binomial series and the Γ-series of the conic, of the Gauss system and
  of the Appell `F_1` system from the literature), 5 cases of the exponent classes of Saito (hand computation and
  [HG] §6.1, Example 5.5), 2 structure cases, 3 cases of the jump ideals of a column
  variation, 4 cases of the changes under a specialization of the columns ([VK] Examples 6.1 and 6.2)
  and 5 cases of the local quotient (hand computation and [HG] Example 5.5).
- Eight additional one-variable cases cover [VK] Examples 6.1 and 6.2, a direct sum, repeated exponents
  in positive homological degree, zero rank, constant columns, coprime minors and failure of splitting.
- The basis adapted to the leading data is checked on the twisted cubic and on a product of a segment and a
  tetrahedron (values from [HG] Proposition 3.6 and hand computation of the lowest points of the strata) and on
  all series cases: invertibility of the change of basis, substitution into the equations, and the least
  weights, leading and full logarithmic degrees read from the truncated series against the leading groups.
- Lattice indices of the facets, the facets giving each lattice, the fake indicial ideal (the fake exponents
  are zeros of its generators), expansions in boxes and invariance under a permutation of the columns are
  checked in all three languages.
- The basis of `Sol_k` for `A = I_8`, `β = (1/2, …, 1/2)` and `k = 12` has 75582 elements
  `x^β (log x)^μ/μ!` (hand computation); all three languages build it from the coefficients of monomials
  without dense matrices and check its order, its functionals and samples of its coefficients.
- Holonomic ranks agree with the `Dmodules` package of Macaulay2 on all hand cases and on 394 parameters.
- A sweep of 851 parameters (`d ≤ 5`, `n ≤ 8`, including Appell `F_1` and Lauricella `F_D` with three
  variables) checks: agreement of the three implementations on profiles, ranks, volumes, base points,
  fake and actual exponents, standard pairs and the coefficients of 3081 series; substitution of every
  truncated series into the Euler and toric equations; linear independence of the bases; the leading
  data against initial forms of the series; invariance under row operations, column permutations and
  changes of `w` within the same chamber; the formulas of [HG] §5.3 against direct computation at 7841
  nearby parameters; and the jump ideals pointwise.
- At relative weight 1 the coefficient rows have rank 2600 and 472 are empty. Extending 489
  series to the largest minimum weight of a stratum in their lattice gives rank 3081 over the
  rationals. Each extension agrees with the original truncation on restriction.
- Each test suite also checks internal identities between ranks, profiles, Koszul homology and the
  spectral sequence of the filtration.

## 9. Benchmarks

Times in seconds on the inputs below (the conic, the quartic with a rank jump, the Gauss system, five points in the plane, Appell `F_1`, Lauricella `F_D` in three variables and an octagon of eight points). The backends compare the direct computation of `c_p(s,t;D)` with the `link` and `cycles` computations on every cell. The numbers describe these inputs only; no uniform speed-up is claimed. Each input and language was stopped after 300 seconds (420 seconds for Julia, including loading and a warm-up run), and "stopped" would mark a step that did not finish; in this run every step finished. The Risa/Asir times are CPU times, which can exceed the wall-clock time. These tables were measured with an earlier version whose `cycles` backend refused cycle graphs with more than 14 independent cycles; the cycle limit in them refers to that version.

### Input sizes (Julia)

| input | (d, n, n-d) | volume | lattices | relative faces | max cycles | cells beyond the cycle limit | holonomic rank | max log degree |
|---|---|---|---|---|---|---|---|---|
| conic-resonant | (2, 3, 1) | 2 | 2 | 5 | 1 | 0 | 2 | 0 |
| quartic-jump | (2, 4, 2) | 4 | 3 | 7 | 0 | 0 | 5 | 0 |
| gauss-resonant | (3, 4, 1) | 2 | 1 | 12 | 10 | 0 | 2 | 1 |
| plane-five | (3, 5, 2) | 4 | 2 | 10 | 22 | 12 | 4 | 1 |
| appell-f1 | (4, 6, 2) | 3 | 1 | 32 | 43 | 40 | 3 | 1 |
| lauricella-fd3 | (5, 8, 3) | 4 | 1 | 80 | 231 | 66 | 4 | 1 |
| octagon | (3, 8, 5) | 32 | 28 | 54 | 10 | 0 | 33 | 1 |

### Stages (Macaulay2)

| input | construction | coefficient modules | log degrees | series basis | spectral sequence | total |
|---|---|---|---|---|---|---|
| conic-resonant | 0.016 | 0.164 | 0.004 | 0.000 | 0.001 | 0.184 |
| quartic-jump | 0.091 | 0.265 | 0.003 | 0.000 | 0.067 | 0.426 |
| gauss-resonant | 0.091 | 0.168 | 0.081 | 0.000 | 0.002 | 0.342 |
| plane-five | 0.123 | 0.253 | 0.009 | 0.000 | 0.002 | 0.388 |
| appell-f1 | 0.290 | 0.295 | 0.155 | 0.000 | 0.004 | 0.744 |
| lauricella-fd3 | 0.536 | 1.265 | 0.810 | 0.000 | 0.009 | 2.622 |
| octagon | 0.496 | 3.670 | 0.021 | 0.001 | 0.006 | 4.194 |

### Backends for the interval homology `c_p(s,t;D)`


All cells `(s,t,p,D)` of every relative face module of the input, on fresh modules (no shared caches). The cycles column omits the cells beyond the cycle limit; the number of cycles is computed before the timing, on another module.
| input | language | cells | direct | link | cycles (cells) |
|---|---|---|---|---|---|
| conic-resonant | Macaulay2 | 37 | 0.095 | 0.003 | 0.030 (37) |
| quartic-jump | Macaulay2 | 38 | 0.034 | 0.005 | 0.124 (38) |
| gauss-resonant | Macaulay2 | 100 | 0.136 | 0.022 | 0.493 (100) |
| plane-five | Macaulay2 | 109 | 0.171 | 0.021 | 0.704 (97) |
| appell-f1 | Macaulay2 | 225 | 0.252 | 0.376 | 1.628 (185) |
| lauricella-fd3 | Macaulay2 | 441 | 0.752 | 3.432 | 7.245 (375) |
| octagon | Macaulay2 | 247 | 0.479 | 0.150 | 1.121 (247) |

## 10. Limitations

- Only rational parameters are supported.
- All computations are exact; the cost grows quickly with `n`, with the volume and with the number of
  good faces. The `cycles` backend refuses cycle graphs with more than 500 edges unless a larger limit
  is given; the constraint matrix has twice as many columns as the graph has edges. The numbers of
  edges and of independent cycles come from a closed formula, and no graph is built for a cell
  beyond the limit.
- Enumeration for a column variation is limited to 200000 candidate minors per ideal,
  including the splitting condition for each maximal face. For the differential in one variable,
  products of monic Smith factors give the determinantal ideals without enumerating minors.
  In Risa/Asir, this Smith elimination stops with a resource limit when an intermediate entry has
  degree more than eight times the degree bound of the minors.
- The changes under a specialization of the columns are differences from the generic values; the comparison of
  two points is the difference of the two results. The columns are taken already projected modulo the span of
  the columns of `U`. In Julia, the generic ranks stop with a resource limit after 100000 evaluation points.
- In a column variation, the terms of an entry with the same exponents are added, and terms with a zero sum
  are dropped, before the polynomial is built; cancelling terms may have exponents of any size. The remaining
  terms are limited as follows. Julia keeps the exponents and degrees of `specialization_changes` as exact
  integers of any size and stops with a resource limit when the value of one term at a point would need more
  than 10^6 bits (coordinates `0` and `±1` are evaluated for any exponent); `column_jump_ideals` stops with a
  resource limit when a term, or the bound on the degrees of the minors, exceeds total degree 100000.
  Macaulay2 refuses as unsupported a remaining term of total degree above `2^31 - 1`, the range of its
  engine; a product beyond this range during the computation stops with an error of the engine, and the time
  of `rank` over `QQ[u]` grows with the degrees. Risa/Asir accepts exponents of any size in
  `specialization_changes`; before a polynomial is converted to the distributed representation (as in
  `column_jump_ideals`), it refuses as unsupported a polynomial whose degrees in the variables sum to more
  than `2^31 - 1`.
- The cycle limit is a nonnegative integer of any size, and `0` is a valid limit. Negative numbers and values
  that are not integers (including `true`, `1.5` and a rational number type with an integral value) are invalid
  input, also when nothing is computed.
- The hand-computed test cases of GKZ systems are small (`d ≤ 3`, `n ≤ 4`); larger systems are covered
  by the sweep and the separate order-12 identity matrix test.
- Truncated substitution checks a series only up to the chosen weight.
- Before constructing the basis of `Sol_k`, the program counts the monomials for each good face using
  binomial coefficients. It stops if the bound on simultaneous dense matrix entries exceeds `10^7`
  (see Algorithms). Degrees handled by coefficient extraction require no dense basis change. The limit
  of 200000 monomials per degree still applies to the ambient polynomial ring.
- The monomial order uses primitive weights and can subtract a vector in the row space of `A`. This preserves comparisons within each fiber. Series cuts use the original weight. The chosen weights and Laurent exponents must be below `2^30`. Weighted degrees must be below `2^31`, including in intermediate calculations. A large weighted calculation may therefore reach a resource limit even when its input monomials fit.

## 11. Citation information

Please cite GKZSeries and the three papers that provide its mathematical background.

- [HG] R. Nakano, [*Logarithmic series solutions and rank jumps of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/logarithmic-series-rank-jumps/logarithmic-series-rank-jumps.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [VK] R. Nakano, [*Variation of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/koszul-column-variation/koszul-column-variation.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [CP] R. Nakano, [*Partitions of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/koszul-column-partitions/koszul-column-partitions.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).

```bibtex
@misc{GKZSeries,
  author = {Nakano, Ryunosuke},
  title  = {GKZSeries: formal series solutions of homogeneous GKZ systems},
  year   = {2026},
  note   = {Risa/Asir, Macaulay2 and Julia packages}
}
```
