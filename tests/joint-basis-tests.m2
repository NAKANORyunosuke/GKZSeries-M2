jointExtent = (G, S) -> (
    li := S#"data"#"lattice";
    w := G#"weight";
    lam := S#"data"#"lambda";
    max apply(select(leadingGroups G, g -> g#"lattice" == li), g -> g#"weight") - sum(#w, j -> w#j * lam#j)
    )

jointMeasured = (G, S) -> (
    w := G#"weight";
    ts := truncatedSeries(S, jointExtent(G, S));
    ws := apply(ts, t -> sum(#w, j -> w#j * t#0#j));
    best := min ws;
    {promote(best, QQ), max apply(select(#ts, i -> ws#i == best), i -> first degree ts#i#1), max apply(ts, t -> first degree t#1)}
    )

jointCounts = (G, B) -> sort pairs tally apply(B, f -> {f#"data"#"lattice"} | jointMeasured(G, f))

jointChecks = (id, G) -> (
    B := jointSeriesBasis G;
    old := seriesBasis G;
    changes := jointBasisChange G;
    labels := S -> {S#"data"#"lattice", S#"degree", S#"index", S#"monomial", S#"birth", S#"logDegree"};
    expect(id | " joint labels", apply(B, labels), apply(old, labels));
    scan(changes, ch -> (
        (li, D, C) := toSequence ch;
        members := select(B, f -> f#"data"#"lattice" == li and f#"degree" == D);
        olds := select(old, S -> S#"data"#"lattice" == li and S#"degree" == D);
        h := #members;
        expect(id | " change shape", {numRows C, numColumns C, #olds}, {h, h, h});
        expect(id | " change rank", rank C, h);
        expect(id | " change rows", apply(members, f -> f#"combination"), entries C);
        pts := unique flatten apply(olds, S -> apply(truncatedSeries(S, jointExtent(G, S) + 1), first));
        scan(h, p -> expect(id | " change coefficients", all(pts, v -> seriesCoefficient(members#p, v) == sum(h, t -> C_(p, t) * seriesCoefficient(olds#t, v))), true))));
    expect(id | " change degrees", sort apply(changes, ch -> {ch#0, ch#1}), sort unique apply(old, S -> {S#"data"#"lattice", S#"degree"}));
    scan(B, f -> (
        expect(id | " joint check", first checkSeries(f, 1), true);
        expect(id | " joint measured", jointMeasured(G, f), {promote(f#"weight", QQ), f#"leadingLogDegree", f#"logDegree"});
        expect(id | " joint lead", f#"leadingLogDegree", f#"degree" - f#"cardinality")));
    expected := new MutableHashTable;
    scan(leadingGroups G, g -> scan(g#"joint", t -> (
        k := {g#"lattice", promote(g#"weight", QQ), t#0, t#1};
        expected#k = (if expected#?k then expected#k else 0) + t#2)));
    expect(id | " joint counts", jointCounts(G, B), sort pairs expected);
    J := jointLogarithmicProfile G;
    M := mutableMatrix(ZZ, numRows J, numColumns J);
    scan(B, f -> M_(f#"leadingLogDegree", f#"logDegree") = M_(f#"leadingLogDegree", f#"logDegree") + 1);
    expect(id | " joint profile", entries matrix M, entries J);
    expect(id | " leading profile", apply(numRows J, l -> sum(numColumns J, q -> M_(l, q))), leadingLogarithmicProfile G);
    B
    )

cubicG = gkzSystem({{1,1,1,1},{0,1,2,3}}, {1,2}, {3,0,0,3})
cubicB = jointChecks("twisted cubic", cubicG)
expect("twisted cubic joint values", jointCounts(cubicG, cubicB), sort {({0, -3_QQ, 0, 1}, 1), ({0, 0_QQ, 0, 0}, 1), ({0, 0_QQ, 1, 1}, 1)})
expect("twisted cubic change", apply(jointBasisChange cubicG, ch -> {ch#0, ch#1, entries ch#2}), {{0, 0, {{1_QQ}}}, {0, 1, {{1_QQ, -2_QQ}, {0_QQ, 1_QQ}}}})
expect("twisted cubic adapted member", seriesString(cubicB#1, 3), "(2*log(x1) - 4*log(x2) + 2*log(x3) + 7)*x2")
expect("twisted cubic other members", {seriesString(cubicB#0, 3), seriesString(cubicB#2, 3)}, {seriesString((seriesBasis cubicG)#0, 3), seriesString((seriesBasis cubicG)#2, 3)})
cubicBox = S -> hashTable apply(seriesInBox(S, {-2,-2,-2,-2}, {3,3,3,3}), t -> (t#0, t#1))
cubicCombined = select(merge(cubicBox (seriesBasis cubicG)#1, applyValues(cubicBox (seriesBasis cubicG)#2, c -> -2 * c), plus), c -> c != 0)
expect("twisted cubic combination", cubicB#1#"combination", {1_QQ, -2_QQ})
expect("twisted cubic box nonempty", #cubicCombined > 0, true)
expect("twisted cubic box", sort pairs cubicBox cubicB#1, sort pairs cubicCombined)
expect("twisted cubic naive leading degrees", apply(seriesBasis cubicG, S -> (jointMeasured(cubicG, S))#1), {0, 0, 0})
expect("twisted cubic profiles", {take(leadingLogarithmicProfile cubicG, 2), apply(take(entries jointLogarithmicProfile cubicG, 2), r -> take(r, 2))}, {{2, 1}, {{1, 1}, {0, 1}}})

productA = {{1,1,1,1,0,0,0,0},{0,0,0,0,1,1,1,1},{1,0,0,0,1,0,0,0},{0,1,0,0,0,1,0,0},{0,0,1,0,0,0,1,0}}
productG = gkzSystem(productA, {1,1,0,0,0}, {6,0,1,0,3,2,0,5})
productB = jointChecks("segment times tetrahedron", productG)
expect("segment times tetrahedron joint values", jointCounts(productG, productB), sort {({0, 5_QQ, 0, 0}, 1), ({0, -3_QQ, 0, 1}, 1), ({0, -1_QQ, 0, 1}, 1), ({0, 2_QQ, 0, 1}, 1)})
expect("segment times tetrahedron naive weights", apply(select(seriesBasis productG, S -> S#"logDegree" == 1), S -> first jointMeasured(productG, S)), {-3_QQ, -3_QQ, -3_QQ})

scan({({{1,1,1,1},{0,1,2,3}}, {1,2}, {3,0,0,3}), (productA, {1,1,0,0,0}, {6,0,1,0,3,2,0,5})}, t -> (
    G := gkzSystem t;
    H := gkzSystem t;
    H#"cache"#"allMonomials" = true;
    view := X -> {apply(jointBasisChange X, ch -> {ch#0, ch#1, entries ch#2}), apply(jointSeriesBasis X, f -> {f#"weight", f#"leadingLogDegree", f#"logDegree", f#"combination"})};
    expect("all monomials route joint basis", view H, view G)))

scan(seriesCases, c -> jointChecks(c#"id", gkzSystem(c#"A", c#"beta", c#"w")))
