load(here | "fixtures-local-quotient.m2")

scan(localQuotientCases, c -> (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    scan(c#"orders", o -> (
        k := o#"k";
        Q := localQuotient(G, k);
        expect(id | " k " | toString k, Q#"k", k);
        expect(id | " dimension " | toString k, Q#"dimension", o#"dimension");
        expect(id | " lattice dimensions " | toString k, Q#"latticeDimensions", o#"lattice_dimensions");
        expect(id | " degree dimensions " | toString k, Q#"degreeDimensions", o#"degree_dimensions");
        B := higherSolutionBasis(G, k);
        expect(id | " basis size " | toString k, #B, o#"dimension");
        expect(id | " independence " | toString k, checkHigherIndependence(G, k), true);
        scan(B, S -> expect(id | " check " | toString k | " " | toString S#"monomial", first checkHigherSolution(S, 1), true))));
    scan(c#"series", s -> expect(id | " strings " | toString s#"k", apply(higherSolutionBasis(G, s#"k"), S -> seriesString(S, s#"K")), s#"strings"))))

scan(gkzCases, c -> if c#"status" == "ok" then (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    Q := localQuotient(G, 1);
    expect(id | " first local quotient", Q#"dimension", c#"holonomic_rank");
    if not isConsistent G then (
        expect(id | " no lattice", Q#"latticeDimensions", {});
        expect(id | " no higher solution", #higherSolutionBasis(G, 2), 0))
    else (
        expect(id | " first lattice parts", Q#"latticeDimensions", apply(c#"lattices", x -> sum x#"profile"));
        S1 := seriesBasis G;
        H1 := higherSolutionBasis(G, 1);
        expect(id | " first basis monomials", apply(H1, S -> {S#"lattice", S#"degree", S#"monomial"}), apply(S1, S -> {S#"data"#"lattice", S#"degree", S#"monomial"}));
        expect(id | " first basis strings", apply(H1, S -> seriesString(S, 2)), apply(S1, S -> seriesString(S, 2)));
        Q2 := localQuotient(G, 2);
        expect(id | " monotone", all(#(Q#"degreeDimensions"), l -> all(#(Q#"degreeDimensions"#l), D -> Q2#"degreeDimensions"#l#D >= Q#"degreeDimensions"#l#D)), true);
        expect(id | " second independence", checkHigherIndependence(G, 2), true);
        scan(higherSolutionBasis(G, 2), S -> expect(id | " second check " | toString S#"monomial", first checkHigherSolution(S, 1), true)))))

plane = gkzSystem({{1, 0}, {0, 1}}, {"1", "2"}, {"1", "1"})
scan(1..3, k -> expect("plane degrees " | toString k, (localQuotient(plane, k))#"degreeDimensions", {apply(k + 2, D -> if D < k then D + 1 else 0)}))
mixed = first select(higherSolutionBasis(plane, 3), S -> S#"monomial" == {1, 1})
relabeled = new HigherSolution from append(apply(pairs mixed, p -> p), "k" => 2)
expect("mixed Euler of order two", match("order 2", last checkHigherSolution(relabeled, 0)), true)
quartic = gkzSystem({{1, 1, 1, 1}, {0, 1, 3, 4}}, {"1", "2"}, {"0", "1", "2", "0"})
expect("quartic dimensions", apply(1..4, k -> (localQuotient(quartic, k))#"dimension"), apply(1..4, k -> 2 * k^2 + 3 * k))
scan(higherSolutionBasis(quartic, 2), S -> expect("quartic check " | toString S#"monomial", first checkHigherSolution(S, 2), true))
identitySystem = d -> gkzSystem(apply(d, i -> apply(d, j -> if i == j then 1 else 0)), apply(d, i -> "1/2"), apply(d, i -> "0"))
lowExponents = (d, D) -> sort select(apply(toList((d : 0) .. (d : D)), toList), x -> sum x == D)
singleTerm = S -> (f := S#"functional"; #(keys f) == 1 and f#?(S#"monomial") and f#(S#"monomial") == 1)
logMonomial = (r, mu) -> product(#mu, j -> (ring r)_j^(mu#j)) / product(mu, a -> a!)
scan({1, 2, 3, 8}, d -> scan(if d == 8 then {3} else toList(1..4), k -> (
    G := identitySystem d;
    B := higherSolutionBasis(G, k);
    name := "identity " | toString d | " order " | toString k;
    mus := flatten apply(k, D -> lowExponents(d, D));
    expect(name | " monomials", apply(B, S -> S#"monomial"), mus);
    expect(name | " degrees", apply(B, S -> S#"degree"), apply(mus, sum));
    expect(name | " indices", apply(B, S -> S#"index"), flatten apply(k, D -> toList(0 .. #lowExponents(d, D) - 1)));
    expect(name | " functionals", all(B, singleTerm), true);
    expect(name | " coefficients", all(B, S -> (r := seriesCoefficient(S, apply(d, i -> "1/2")); r == logMonomial(r, S#"monomial"))), true);
    expect(name | " independence", checkHigherIndependence(G, k), true);
    expect(name | " checks", all(B, S -> first checkHigherSolution(S, 0)), true))))
scan(1..3, k -> (
    B := higherSolutionBasis(quartic, k);
    scan({k - 1, k}, D -> (
        zero := select(B, S -> S#"lattice" == 0 and S#"degree" == D);
        expect("quartic lattice 0 monomials " | toString k | " " | toString D, apply(zero, S -> S#"monomial"), if D >= 1 then apply(D + 1, a -> {a, 0, 0, D - a}) else {});
        expect("quartic lattice 0 functionals " | toString k | " " | toString D, all(zero, singleTerm), true);
        expect("quartic lattice 0 checks " | toString k | " " | toString D, all(zero, S -> first checkHigherSolution(S, 2)), true)));
    expect("quartic lattice 0 top " | toString k, #select(B, S -> S#"lattice" == 0 and S#"degree" == k + 1), 0);
    scan(1..3, li -> scan(k, D -> expect("quartic lattice " | toString li | " order " | toString k | " " | toString D,
        apply(select(B, S -> S#"lattice" == li and S#"degree" == D), S -> S#"monomial"), apply(D + 1, a -> {a, 0, 0, D - a}))));
    expect("quartic other functionals " | toString k, all(select(B, S -> S#"lattice" >= 1), singleTerm), true);
    expect("quartic independence " | toString k, checkHigherIndependence(quartic, k), true)))
scan({"gkz-gauss-zero", "gkz-conic-zero"}, id -> (
    c := first select(gkzCases, x -> x#"id" == id);
    G := gkzSystem(c#"A", c#"beta", c#"w");
    scan(2..3, k -> (
        B := higherSolutionBasis(G, k);
        expect(id | " long functional " | toString k, any(B, S -> S#"degree" >= k and #(keys S#"functional") > 1), true);
        expect(id | " checks " | toString k, all(B, S -> first checkHigherSolution(S, 1)), true);
        expect(id | " independence " | toString k, checkHigherIndependence(G, k), true)))))
expectError("direct degree monomial limit", () -> higherSolutionBasis(identitySystem 8, 20))
expectError("dense limit", () -> higherSolutionBasis(gkzSystem({{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, {"1", "1", "1"}, {"1", "1", "1"}), 80))
large = identitySystem 8
largeQ = localQuotient(large, 12)
largeDims = {1, 8, 36, 120, 330, 792, 1716, 3432, 6435, 11440, 19448, 31824}
expect("large dimension", largeQ#"dimension", 75582)
expect("large degree dimensions", largeQ#"degreeDimensions", {largeDims})
largeStart = cpuTime()
largeB = higherSolutionBasis(large, 12)
print("large basis seconds " | toString(cpuTime() - largeStart))
expect("large size", #largeB, 75582)
expect("large degrees", apply(12, D -> #select(largeB, S -> S#"degree" == D)), largeDims)
expect("large functionals", all(largeB, singleTerm), true)
expect("large distinct monomials", #unique apply(largeB, S -> S#"monomial"), 75582)
expect("large second monomial", largeB#1#"monomial", {0, 0, 0, 0, 0, 0, 0, 1})
expect("large last monomials", {largeB#-2#"monomial", largeB#-1#"monomial"}, {{10, 1, 0, 0, 0, 0, 0, 0}, {11, 0, 0, 0, 0, 0, 0, 0}})
scan({0, 1, 9, 75581}, i -> (
    S := largeB#i;
    r := seriesCoefficient(S, apply(8, j -> "1/2"));
    expect("large coefficient " | toString i, r == logMonomial(r, S#"monomial"), true)))
scan({0, 1, 9}, i -> expect("large check " | toString i, first checkHigherSolution(largeB#i, 0), true))
point = gkzSystem({{1}}, {"1/2"}, {"0"})
expectError("order zero", () -> localQuotient(point, 0))
expectError("fractional order", () -> localQuotient(point, 3/2))
expectError("negative order", () -> higherSolutionBasis(point, -1))
expectError("huge order", () -> localQuotient(point, 10^9))
expectError("outside the lattice", () -> seriesCoefficient((higherSolutionBasis(point, 2))#1, {"5/3"}))
expect("log coefficient", toString seriesCoefficient((higherSolutionBasis(point, 2))#1, {"1/2"}), "Y_0")
