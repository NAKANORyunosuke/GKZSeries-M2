here = toAbsolutePath currentFileDirectory
needsPackage("GKZSeries", FileName => here | "../GKZSeries.m2")
load(here | "fixtures-relative-face.m2")
load(here | "fixtures-column.m2")

failures = new MutableList
checks = 0
expect = (name, got, want) -> (
    checks = checks + 1;
    if got =!= want then failures#(#failures) = name | ": got " | toString got | ", expected " | toString want
    )

expectError = (name, f) -> (
    checks = checks + 1;
    ok := try (f(); false) else true;
    if not ok then failures#(#failures) = name | ": no error"
    )

toTable = (L, k) -> new HashTable from apply(L, x -> (toSequence take(x, k)) => x#k)

expect("parse -3/4", parseRational "-3/4", -3/4)
expect("parse 7", parseRational "7", 7_QQ)
expectError("parse 0.5", () -> parseRational "0.5")
expectError("parse 1/0", () -> parseRational "1/0")
expectError("parse RR", () -> parseRational 0.5)
expectError("dependent face", () -> relativeFaceModule({{"1", "1"}}, {{0, 1}}))
expectError("repeated vertex", () -> relativeFaceModule({{"1", "0"}, {"0", "1"}}, {{0}, {0, 1, 1}}))
expectError("not order-convex", () -> relativeFaceModule({{"1", "0", "1"}, {"0", "1", "1"}}, {{}, {0, 1}}))
expectError("rank", () -> relativeFaceModule({{"1", "0"}, {"2", "0"}}, {{0}}))
expectError("no nvertices", () -> relativeFaceModule({}, {{}}))
expect("empty set", solutionDimension relativeFaceModule({}, {}, NVertices => 0), 0)
expect("empty face", solutionDimension relativeFaceModule({}, {{}}, NVertices => 0), 1)

scan(relativeFaceCases, c -> (
    id := c#"id";
    N := relativeFaceModule(c#"columns", c#"goodFaces", NVertices => c#"nvertices");
    e := c#"e";
    expect(id | " e", nforms N, e);
    expect(id | " births", faceBirths N, c#"births");
    expect(id | " minimal", minimalGoodFaces N, c#"minimal_good_faces");
    h := quotientDimensions N;
    expect(id | " h", h, new HashTable from apply(c#"h", x -> x#0 => x#1));
    P := logarithmicProfile N;
    expect(id | " profile", P, c#"profile");
    expect(id | " koszul", koszulDimensions N, toTable(c#"koszul", 2));
    expect(id | " intervals", intervalHomologyTable N, toTable(c#"intervals", 4));
    want := toTable(c#"intervals", 4);
    for s from -1 to e do for t from s + 1 to e do for D from 0 to e do for p from 0 to D do (
        w := if want#?(s, t, p, D) then want#(s, t, p, D) else 0;
        expect(id | " link " | toString(s, t, p, D), intervalHomology(N, s, t, p, D, Backend => "link"), w);
        expect(id | " direct " | toString(s, t, p, D), intervalHomology(N, s, t, p, D, Backend => "direct"), w);
        if cycleCount(N, s, t, p, D) <= 14 then expect(id | " cycles " | toString(s, t, p, D), intervalHomology(N, s, t, p, D, Backend => "cycles"), w)
        else expectError(id | " cycles limit " | toString(s, t, p, D), () -> intervalHomology(N, s, t, p, D, Backend => "cycles")));
    ss := spectralSequenceData(N, Verify => true);
    expect(id | " E1", ss#"E1", toTable(c#"E1", 3));
    expect(id | " d", ss#"differentialRanks", toTable(c#"differential_ranks", 4));
    expect(id | " survivors", ss#"survivors", toTable(c#"survivors", 3));
    expect(id | " P(1)", sum P, sum(h#(-1)));
    expect(id | " P(0)", P#0, logarithmFreeDimension N);
    expect(id | " C_q", cumulativeDimensions N, accumulate(plus, 0, P));
    for p from 0 to e + 1 do expect(id | " D=e+1", intervalHomology(N, -1, e, p, e + 1), 0);
    supportComplex := value(GKZSeries#"private dictionary"#"supportComplex");
    for D from 0 to e + 1 do (
        C := supportComplex(N, D);
        for p from 0 to C#"top" do expect(id | " support size " | toString(p, D), #(C#"births"#p), sum(select(goodFaces N, F -> #F == D - p), F -> binomial(e - #F, p)));
        for p from 2 to C#"top" do expect(id | " support d^2 " | toString(p, D), (C#"differentials"#(p - 2)) * (C#"differentials"#(p - 1)) == 0, true));
    ))

load(here | "fixtures-gkz.m2")

scan(gkzCases, c -> (
    id := c#"id";
    if c#"status" != "ok" then (
        expectError(id | " " | c#"status", () -> gkzSystem(c#"A", c#"beta", c#"w"));
        return);
    G := gkzSystem(c#"A", c#"beta", c#"w");
    expect(id | " consistent", isConsistent G, c#"consistent");
    expect(id | " rank", systemRank G, c#"rank");
    expect(id | " volume", normalizedVolume G, c#"normalized_volume");
    expect(id | " facets", triangulation G, c#"facets");
    expect(id | " profile", logarithmicProfile G, c#"logarithmic_profile");
    expect(id | " holonomic rank", gkzRank G, c#"holonomic_rank");
    expect(id | " rank jump", rankJump G, c#"rank_jump");
    expect(id | " euler koszul", eulerKoszulRanks G, c#"euler_koszul_ranks");
    expect(id | " logarithm-free", logarithmFreeDimension G, c#"logarithm_free_dimension");
    Ls := exponentLattices G;
    expect(id | " lattice count", #Ls, #(c#"lattices"));
    scan(min(#Ls, #(c#"lattices")), k -> (
        L := Ls#k;
        x := (c#"lattices")#k;
        N := L#"module";
        expect(id | " label " | toString k, L#"label", apply(x#"label", parseRational));
        expect(id | " U " | toString k, L#"U", x#"U");
        expect(id | " simplex count " | toString k, L#"simplexCount", x#"simplex_count");
        expect(id | " e " | toString k, nforms N, x#"e");
        expect(id | " good faces " | toString k, L#"goodFaces", x#"good_faces");
        expect(id | " lattice profile " | toString k, logarithmicProfile N, x#"profile");
        expect(id | " lattice euler koszul " | toString k, eulerKoszulRanks N, x#"euler_koszul_ranks")));
    S := simplexIndices G;
    expect(id | " simplex facets", apply(S, first), c#"facets");
    expect(id | " simplex volume", sum(S, last), c#"normalized_volume");
    scan(Ls, L -> (
        expect(id | " lattice simplices", apply(L#"simplices", first), select(c#"facets", F -> isSubset(L#"U", F)));
        expect(id | " lattice simplex count", #(L#"simplices"), L#"simplexCount");
        expect(id | " lattice simplex indices", all(L#"simplices", x -> member(x, S)), true)));
    if c#"consistent" then expect(id | " lattices per simplex", apply(S, x -> #select(Ls, L -> any(L#"simplices", y -> y#0 == x#0))), apply(S, last));
    ))

repeated = gkzSystem({{1,1,1},{0,0,1}}, {"1/2","1/3"}, {"1","0","0"})
expect("repeated column rank", gkzRank repeated, 1)
expect("repeated column volume", normalizedVolume repeated, 1)
expect("repeated column facets", triangulation repeated, {{1,2}})
expect("repeated column indices", simplexIndices repeated, {{{1,2},1}})
expect("repeated column fake exponents", fakeExponents repeated, {{0_QQ, 1/6, 1/3}})
expect("repeated column euler koszul", eulerKoszulRanks repeated, {1,0,0})
expect("repeated column rank at zero", gkzRank gkzSystem({{1,1,1},{0,0,1}}, {"0","0"}, {"1","0","0"}), 1)
scan({{"0","0"},{"1/2","1/3"},{"-1","-2"},{"2","7"}}, b -> (
    C := gkzSystem({{1,1,1,1,1,1},{0,1,2,3,4,5}}, b, {"0","1","3","7","15","31"});
    expect("quintic volume " | toString b, normalizedVolume C, 5);
    expect("quintic facets " | toString b, triangulation C, {{0,1},{1,2},{2,3},{3,4},{4,5}});
    expect("quintic rank " | toString b, gkzRank C, 5);
    expect("quintic euler koszul " | toString b, eulerKoszulRanks C, {5,0,0})))
base = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"5","1","1","4"})
expect("simplex indices", simplexIndices base, {{{0,1},1},{{1,2},2},{{2,3},1}})
fii = fakeIndicialIdeal base
expect("fake indicial linear 0", apply(listForm fii#0, t -> {t#0, lift(t#1, ZZ)}), {{{1,0,0,0},1},{{0,1,0,0},1},{{0,0,1,0},1},{{0,0,0,1},1},{{0,0,0,0},-1}})
expect("fake indicial linear 1", apply(listForm fii#1, t -> {t#0, lift(t#1, ZZ)}), {{{0,1,0,0},1},{{0,0,1,0},3},{{0,0,0,1},4},{{0,0,0,0},-2}})
expect("fake indicial distraction", apply(listForm fii#(2 + position(flatten entries gens initialIdeal base, m -> first exponents m == {1,0,2,0})), t -> {t#0, lift(t#1, ZZ)}), {{{1,0,2,0},1},{{1,0,1,0},-1}})
perm = {3, 0, 2, 1}
permuted = gkzSystem({{1,1,1,1},{4,0,3,1}}, {"1","2"}, {"4","5","1","1"})
expect("permuted profile", logarithmicProfile permuted, logarithmicProfile base)
expect("permuted ranks", eulerKoszulRanks permuted, eulerKoszulRanks base)
expect("permuted triangulation", sort apply(triangulation permuted, F -> sort apply(F, v -> perm#v)), triangulation base)
expect("permuted indices", sort apply(simplexIndices permuted, x -> {sort apply(x#0, v -> perm#v), x#1}), simplexIndices base)
expect("permuted fake exponents", sort apply(fakeExponents permuted, v -> apply(4, j -> v#(position(perm, k -> k == j)))), sort fakeExponents base)
binom = first seriesBasis gkzSystem({{1,1}}, {"1/2"}, {"0","1"})
boxed = seriesInBox(binom, {"-7/2", "2"}, {"1/2", "4"})
expect("box exponents", apply(boxed, t -> t#0), {{-3/2, 2/1}, {-5/2, 3/1}, {-7/2, 4/1}})
expect("box coefficients", apply(boxed, t -> lift(t#1, QQ)), {-1/8, 1/16, -5/128})
expect("empty box", seriesInBox(binom, {0, 0}, {0, 0}), {})
expect("simplex indices of another weight", simplexIndices gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"}), {{{0,1},1},{{1,3},3}})
inBase = initialIdeal base
expect("initial ideal", sort apply(flatten entries gens inBase, m -> first exponents m), sort {{1,0,0,1},{1,0,2,0},{0,1,0,2},{2,0,1,0}})
expect("toric ideal", sort apply(flatten entries gens gb toricIdeal base, g -> first exponents leadMonomial g), sort {{1,0,0,1},{1,0,2,0},{0,1,0,2},{2,0,1,0}})
expect("relative face modules", apply(relativeFaceModules base, logarithmicProfile), {{4,0,0},{1}})
ties = gkzSystem({{1,1,1,1,1},{0,1,5,10,11}}, {"-1","-2"}, {"10","6","5","8","8"})
expect("ties facets", sort triangulation ties, {{0,1},{1,2},{2,4}})
tiesLattice = position(canonicalBase ties, l -> all(l, x -> denominator x == 1))
tiesGroups = select(leadingGroups ties, g -> g#"lattice" == tiesLattice)
expect("ties weights", sort apply(tiesGroups, g -> {g#"supports", lift(g#"weight" + 2, ZZ)}), sort {{{{1}}, 0}, {{{2,4}}, 0}, {{{2}}, 5}, {{{1,2}}, 8}})
expect("ties realized", (first select(tiesGroups, g -> g#"supports" == {{2,4}}))#"realizedSupports", {{2,4}})
tiesActual = apply(select(actualExponents ties, x -> x#0 == tiesLattice), last)
expect("ties actual", isSubset(apply({{1,-2,0,0,0}, {0,0,-2,3,-2}}, v -> apply(v, x -> x_QQ)), tiesActual), true)
tiesJoint = new MutableHashTable
scan(tiesGroups, g -> scan(g#"joint", t -> tiesJoint#{t#0, t#1} = (if tiesJoint#?{t#0, t#1} then tiesJoint#{t#0, t#1} else 0) + t#2))
expect("ties joint", sort pairs new HashTable from tiesJoint, sort {({0,0}, 2), ({1,1}, 1)})
expect("zero toric ideal", toricIdeal gkzSystem({{1,1},{0,1}}, {"0","0"}, {"0","0"}) == 0, true)
rowop = gkzSystem({{1,1,1,1},{1,2,4,5}}, {"1","3"}, {"5","1","1","4"})
shifted = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"7/2","-1/2","-1/2","5/2"})
coarse = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
scan({("row operation", rowop), ("weight shift", shifted)}, (name, G) -> (
    expect(name | " profile", logarithmicProfile G, logarithmicProfile base);
    expect(name | " euler koszul", eulerKoszulRanks G, eulerKoszulRanks base);
    expect(name | " facets", triangulation G, triangulation base);
    expect(name | " good faces", apply(exponentLattices G, L -> L#"goodFaces"), apply(exponentLattices base, L -> L#"goodFaces"))))
expect("coarse holonomic rank", gkzRank coarse, gkzRank base)
expect("coarse euler koszul", eulerKoszulRanks coarse, eulerKoszulRanks base)

load(here | "fixtures-series.m2")
qv = v -> apply(v, x -> promote(value x, QQ))
termSet = f -> set apply(listForm f, t -> {t#0, promote(t#1, QQ)})
latticeElements = (G, lam) -> select(seriesBasis G, S -> S#"data"#"lambda" == lam)
scan(seriesCases, c -> (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    B := seriesBasis G;
    lats := c#"lattices";
    expect(id | " base points", set canonicalBase G, set apply(lats, L -> qv L#"lambda"));
    expect(id | " basis size", #B, sum apply(lats, L -> #(L#"log_degrees")));
    scan(lats, L -> expect(id | " log degrees", apply(latticeElements(G, qv L#"lambda"), S -> S#"logDegree"), L#"log_degrees"));
    scan(c#"coefficients", t -> (
        S := (latticeElements(G, qv t#"lambda"))#(t#"index");
        expect(id | " coefficient " | toString(t#"exponent"), termSet seriesCoefficient(S, qv t#"exponent"), set apply(t#"terms", a -> {a#0, promote(value a#1, QQ)}))));
    if c#?"standard_pairs" then expect(id | " standard pairs", standardPairs G, c#"standard_pairs");
    if c#?"fake_exponents" then expect(id | " fake exponents", set fakeExponents G, set apply(c#"fake_exponents", qv));
    if c#?"actual_exponents" then (
        lams := canonicalBase G;
        got := set apply(actualExponents G, x -> {lams#(x#0), x#1});
        expect(id | " actual exponents", got, set apply(c#"actual_exponents", x -> {qv x#0, qv x#1}));
        expect(id | " unrealized", set unrealizedFakeExponents G, set fakeExponents G - set apply(toList got, last)));
    if c#?"leading_profile" then expect(id | " leading profile", leadingLogarithmicProfile G, c#"leading_profile");
    if c#?"joint_profile" then expect(id | " joint profile", entries jointLogarithmicProfile G, c#"joint_profile");
    if c#?"span" then scan(c#"span", sp -> (
        elems := latticeElements(G, qv sp#"lambda");
        target := qv sp#"exponent";
        pts := unique(flatten apply(elems, S -> apply(truncatedSeries(S, value sp#"bound"), first)) | {target});
        row := S -> apply(pts, p -> (f := seriesCoefficient(S, p); coefficient(1_(ring f), f)));
        M := matrix(QQ, apply(elems, row));
        expect(id | " span " | toString target, rank(M || matrix(QQ, {apply(pts, p -> if p == target then 1 else 0)})), rank M)));
    if c#?"display" then scan(c#"display", d -> (
        S := (latticeElements(G, qv d#"lambda"))#(d#"index");
        expect(id | " display", seriesString(S, value d#"bound"), d#"text")));
    scan(leadingGroups G, g -> expect(id | " coefficient space size", apply(g#"coefficientSpace", x -> #x), g#"dimensions"));
    expect(id | " checks", all(B, S -> first checkSeries(S, 2)), true);
    expect(id | " independence", checkBasisIndependence G, true)))

scan(gkzCases, c -> if c#"status" == "ok" and c#"consistent" then (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    P := logarithmicProfile G;
    Pl := leadingLogarithmicProfile G;
    J := jointLogarithmicProfile G;
    expect(id | " joint columns", apply(numColumns J, q -> sum(numRows J, l -> J_(l, q))), P);
    expect(id | " joint rows", apply(numRows J, l -> sum(numColumns J, q -> J_(l, q))), Pl);
    expect(id | " cumulative inequality", all(#P, j -> sum(take(Pl, j + 1)) >= sum(take(P, j + 1))), true);
    expect(id | " top standard pairs", #select(standardPairs G, p -> #(p#1) == systemRank G), normalizedVolume G);
    fk := set fakeExponents G;
    expect(id | " actual in fake", all(actualExponents G, x -> fk#?(x#1)), true);
    F := fakeIndicialIdeal G;
    expect(id | " fake indicial size", #F, systemRank G + numgens initialIdeal G);
    expect(id | " fake exponents are zeros", all(toList fk, v -> all(F, f -> sub(f, matrix{v}) == 0)), true);
    expect(id | " fake exponents on all rows", all(toList fk, v -> flatten entries(G#"inputMatrix" * transpose matrix{v}) == G#"inputBeta"), true);
    expect(id | " basis size", #seriesBasis G, gkzRank G);
    expect(id | " independence", checkBasisIndependence G, true);
    expect(id | " series checks", all(seriesBasis G, S -> first checkSeries(S, 1)), true)))

scan(gkzCases, c -> if c#"status" == "ok" and not c#"consistent" then (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    F := fakeIndicialIdeal G;
    expect(id | " unit fake indicial ideal", {#F, F#0 == 1}, {1, true});
    expect(id | " empty exponents", {fakeExponents G, unrealizedFakeExponents G, actualExponents G, canonicalBase G, seriesBasis G}, {{}, {}, {}, {}, {}});
    expect(id | " empty contributions", latticeContributions G, {});
    expect(id | " rank jump is zero", rankJump G, 0)))

load(here | "fixtures-structure.m2")

scan(structureCases, c -> (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    C := latticeContributions G;
    expect(id | " contributions", apply(C, x -> {x#"lattice", x#"simplexCount", x#"profile", x#"ranks", x#"excess", x#"cohenMacaulay"}),
        apply(c#"contributions", y -> {y#"lattice", y#"simplex_count", y#"profile", y#"ranks", y#"excess", y#"cohen_macaulay"}));
    S := spectralSequenceData(G, Verify => true);
    sp := c#"spectral";
    expect(id | " ranks", S#"ranks", sp#"ranks");
    expect(id | " E_infinity", S#"EInfinity", new HashTable from apply(sp#"E_infinity", x -> (x#0, x#1, x#2) => x#3));
    expect(id | " images", S#"coefficientImages", new HashTable from apply(sp#"coefficient_images", x -> (x#0, x#1) => x#2));
    expect(id | " cancellation", S#"cancellationPages", sp#"cancellation_pages");
    H := parameterNeighborhood G;
    nb := c#"neighborhood";
    expect(id | " epsilon", H#"epsilon", parseRational nb#"epsilon");
    expect(id | " arrangement", H#"jumpArrangement", nb#"jump_arrangement");
    expect(id | " links", apply(H#"links", l -> {l#"lattice", l#"face", l#"span", l#"profile", l#"ranks", l#"cohenMacaulay"}),
        apply(nb#"links", l -> {l#"lattice", l#"face", l#"span", l#"profile", l#"ranks", l#"cohen_macaulay"}));
    expect(id | " strata", apply(H#"strata", s -> {s#"span", s#"dimension", s#"profile", s#"ranks"}),
        apply(nb#"strata", s -> {s#"span", s#"dimension", s#"profile", s#"ranks"}));
    JI := jumpIdeals G;
    ji := c#"jump_ideals";
    poly := f -> apply(f, tm -> {tm#0, parseRational tm#1});
    expect(id | " betti", JI#"betti", ji#"betti");
    expect(id | " generic ranks", JI#"genericRanks", ji#"generic_ranks");
    expect(id | " I", JI#"I", new HashTable from apply(ji#"I", x -> (x#0, x#1) => apply(x#2, poly)));
    expect(id | " J", JI#"J", new HashTable from apply(ji#"J", x -> (x#0, x#1) => apply(x#2, poly)));
    scan(c#"nearby", x -> (
        R := nearbyParameter(G, x#"eta", Verify => true);
        tag := id | " eta " | toString x#"eta";
        expect(tag | " method", R#"method", x#"method");
        expect(tag | " profile", R#"profile", x#"profile");
        expect(tag | " ranks", R#"ranks", x#"ranks");
        expect(tag | " pairs", R#"pairs", x#"pairs");
        expect(tag | " labels", R#"labels", apply(x#"labels", v -> apply(v, parseRational))))))) 

structureQuartic = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"0","1","2","0"})
expectError("eta length", () -> nearbyParameter(structureQuartic, {"1"}))
structureLine = gkzSystem({{1,1},{2,2}}, {"1","2"}, {"0","1"})
expectError("eta outside the column space", () -> nearbyParameter(structureLine, {"1","0"}))
expect("half epsilon", (parameterNeighborhood gkzSystem({{1,1}}, {"1/2"}, {"0","1"}))#"epsilon", 1/4)


scan(columnCases, c -> (
    id := c#"id";
    poly := f -> apply(f, tm -> {tm#0, parseRational tm#1});
    iv := c#"interval";
    J := columnJumpIdeals(c#"columns", c#"good_faces", iv#0, iv#1, c#"p", c#"D", NVariables => c#"nvariables");
    expect(id | " generic rank", J#"genericRank", c#"generic_rank");
    expect(id | " ideals", J#"ideals", apply(c#"ideals", x -> {x#0, apply(x#1, poly)}));
    expect(id | " split", J#"splitIdeals", apply(c#"split_ideals", x -> {x#0, apply(x#1, poly)}));
    expect(id | " orders", J#"orders", c#"orders");
    scan(c#"rank_drops", x -> expect(id | " drop " | toString x#0, rankDrop(J, x#0), x#1));
    expectError(id | " degrees", () -> columnJumpIdeals(c#"columns", c#"good_faces", iv#0, iv#1, c#"D", c#"D", NVariables => c#"nvariables"))))




scan({
    ({{1,1,1},{0,1,2}}, {0,0}, {0,1,0}, 5, 3),
    ({{1,1,1,1},{0,1,3,4}}, {1,2}, {1,0,10,2}, 7, 6),
    ({{1,1,1,1},{0,1,0,1},{0,0,1,1}}, {0,0,0}, {0,0,0,1}, 12, 2),
    ({{1,1,1,1,1},{1,2,3,1,0},{2,0,0,1,3}}, {1,-1,-1}, {0,3,7,1,5}, 10, 6),
    ({{1,1,1,0,0,0},{0,0,0,1,1,1},{1,0,0,1,0,0},{0,1,0,0,1,0}}, {0,0,0,0}, {0,1,3,7,2,5}, 32, 6)}, c -> (
    G := gkzSystem(c#0, c#1, c#2);
    expect("good faces " | toString c#0, sum(G#"lattices", L -> #(L#"goodFaces")), c#3);
    expect("feasible supports " | toString c#0, sum(leadingGroups G, g -> #(g#"supports")), c#4)))
integralityG = gkzSystem({{1,1,1},{0,2,5}}, {1,5}, {0,1,0})
integralityL = position(integralityG#"lattices", L -> all(L#"label", x -> denominator x == 1))
expect("integrality example good", member({0}, (integralityG#"lattices")#integralityL#"goodFaces"), true)
expect("integrality example infeasible", any(leadingGroups integralityG, g -> g#"lattice" == integralityL and member({0}, g#"supports")), false)

signedG1 = gkzSystem({{1,1}}, {0}, {0,1})
signedG2 = gkzSystem({{1,1},{0,1}}, {0,0}, {0,1})
signedMember = value(GKZSeries#"private dictionary"#"signedSemigroupMember")
scan({(signedG1, {{1}, {-1}}, {5}, true), (signedG1, {{2}, {-2}}, {3}, false), (signedG1, {{2}, {-2}}, {-4}, true),
    (signedG2, {{2, 0}, {0, 1}}, {1, 0}, false), (signedG2, {{1, 1}}, {2, 2}, true), (signedG2, {{1, 1}}, {2, 1}, false), (signedG2, {{1, 1}}, {-1, -1}, false),
    (signedG2, {{1, 0}, {-1, 0}, {0, 1}}, {-3, 2}, true), (signedG2, {{1, 0}, {-1, 0}, {0, 1}}, {0, -1}, false),
    (signedG2, {{2, 1}, {0, 1}, {-2, -1}}, {0, 3}, true), (signedG2, {{2, 1}, {0, 1}, {-2, -1}}, {1, 3}, false),
    (signedG2, {}, {0, 0}, true), (signedG2, {}, {0, 1}, false)}, c -> expect("signed semigroup " | toString c#1 | " " | toString c#2, signedMember(c#0, c#1, c#2), c#3))
semigroupMemberPrivate = value(GKZSeries#"private dictionary"#"semigroupMember")
zeroG = gkzSystem({{1,1,1,1},{0,1,3,4}}, {1,2}, {1,0,10,2})
zeroKeys = select(keys zeroG#"cache", k -> instance(k, Sequence) and #k > 0 and member(k#0, {"semigroup", "signed semigroup"}))
expect("zero right-hand side without elimination", (signedMember(zeroG, {{1,0},{0,1},{-1,-1}}, {0,0}), semigroupMemberPrivate(zeroG, {1}, {0,0}),
    select(keys zeroG#"cache", k -> instance(k, Sequence) and #k > 0 and member(k#0, {"semigroup", "signed semigroup"})) == zeroKeys), (true, true, true))
expect("zero only before the shift", signedMember(signedG2, {{-1,0},{1,1}}, {1,0}), false)
expect("nonzero of height zero", signedMember(signedG2, {{1,0},{-1,0},{0,1}}, {2,0}), true)
scan({3, 7}, m -> (
    A := apply(m + 2, i -> apply(m + 2, j -> if i == j then 1 else 0) | apply(m, j -> if i < 2 then 1 else if j == i - 2 then -1 else 0));
    beta := {"-1/3", "-1/5"} | toList(m : "-1/2");
    w := toList(m + 2 : 0) | toList(m : 1);
    G := gkzSystem(A, beta, w);
    expect("Lauricella F_C rank and basis " | toString m, (gkzRank G, #seriesBasis G), (2^m, 2^m))))

big = 10^15
scan({({{1,1,1},{0,1,2}}, {"0","0"}, {"0","1","0"}, {{{0,2},2}}, 2),
    ({{1,1,1},{0,3,6}}, {"0","0"}, {"0","1","0"}, {{{0,2},2}}, 2),
    ({{1,1,1},{0,1,2},{1,2,3}}, {"0","0","0"}, {"0","1","0"}, {{{0,2},2}}, 2),
    ({{1,1,1},{0,1,2},{1,2,3}}, {"0","0","1"}, {"0","1","0"}, {{{0,2},2}}, 2),
    ({{1,1,1},{2,0,1}}, {"0","0"}, {"0","0","1"}, {{{0,1},2}}, 2),
    ({{1,1},{0,2}}, {"0","0"}, {"0","0"}, {{{0,1},1}}, 1),
    ({{1,1,1},{0,big,2*big},{1,1+big,1+2*big}}, {"0","0","1"}, {"0","1","0"}, {{{0,2},2}}, 2)}, c -> (
        G := gkzSystem(c#0, c#1, c#2);
        expect("lattice index " | toString c#0, {simplexIndices G, normalizedVolume G}, {c#3, c#4})))

productF1 = gkzSystem({{1,1,1,0,0,0},{0,0,0,1,1,1},{1,0,0,1,0,0},{0,1,0,0,1,0}}, {"0","0","0","0"}, {"0","1","3","7","2","5"})
expect("product F1 initial ideal", sort apply(flatten entries gens initialIdeal productF1, m -> first exponents m), sort {{0,1,0,1,0,0},{0,0,1,1,0,0},{0,1,0,0,0,1}})
productGauss = gkzSystem({{1,1,1,1},{0,1,0,1},{0,0,1,1}}, {"0","0","0"}, {"0","0","0","1"})
expect("product Gauss toric ideal", flatten entries gens toricIdeal productGauss, {(ring toricIdeal productGauss)_0 * (ring toricIdeal productGauss)_3 - (ring toricIdeal productGauss)_1 * (ring toricIdeal productGauss)_2})
expect("product tie in degree three", try (gkzSystem({{1,1,1,0,0,0,0,0,0},{0,0,0,1,1,1,0,0,0},{0,0,0,0,0,0,1,1,1},{1,0,0,1,0,0,1,0,0},{0,1,0,0,1,0,0,1,0}}, {"0","0","0","0","0"}, {"3","1","4","4","0","2","0","3","0"}); false) else true, true)

expect("rational normal curve tie in degree two", try (gkzSystem({{1,1,1,1},{0,1,2,3}}, {"0","0"}, {"0","1","2","0"}); false) else true, true)
curveSystem = gkzSystem({{1,1,1,1},{0,1,2,3}}, {"0","0"}, {"0","1","3","0"})
expect("rational normal curve initial ideal", sort apply(flatten entries gens initialIdeal curveSystem, m -> first exponents m), sort {{1,0,1,0},{0,1,1,0},{0,0,2,0},{0,3,0,0}})
expect("rational normal curve triangulation", triangulation curveSystem, {{0,3}})

reuseP = gkzPreprocess({{1,1,1,1},{0,1,3,4}}, {"1","0","10","2"})
scan({{"1","2"},{"1/2","1/3"},{"0","0"},{"1","3"}}, b -> (
    G := gkzSystem(reuseP, b);
    H := gkzSystem({{1,1,1,1},{0,1,3,4}}, b, {"1","0","10","2"});
    expect("preprocessing reused for " | toString b, {triangulation G, apply(exponentLattices G, L -> {L#"label", L#"U", L#"eta", L#"goodFaces"}), gkzRank G}, {triangulation H, apply(exponentLattices H, L -> {L#"label", L#"U", L#"eta", L#"goodFaces"}), gkzRank H})))
expect("preprocessing with a wrong beta", try (gkzSystem(reuseP, {"1","2","3"}); false) else true, true)
reuseD = gkzPreprocess({{1,1,1},{0,1,2},{1,2,3}}, {"0","-1","0"})
expect("preprocessing with dependent rows", {isConsistent gkzSystem(reuseD, {"1","2","3"}), isConsistent gkzSystem(reuseD, {"1","2","4"})}, {true, false})

pairsOfFake = value(GKZSeries#"private dictionary"#"fakeExponentsFromPairs")
satisfiesAllRows = G -> all(fakeExponents G, v -> flatten entries(G#"inputMatrix" * transpose matrix{v}) == G#"inputBeta")
scan({
    ("line", {{1,1},{2,2}}, {"1","3"}, {"1","2"}, {"1","0"}, 1),
    ("line swapped", {{2,2},{1,1}}, {"3","1"}, {"2","1"}, {"1","0"}, 1),
    ("segment", {{1,1,1},{0,1,2},{2,2,2}}, {"0","0","1"}, {"0","0","0"}, {"1","0","1"}, 2),
    ("quartic", {{1,1,1,1},{0,1,3,4},{2,2,2,2}}, {"1","2","3"}, {"1","2","2"}, {"5","1","1","4"}, 4)}, c -> (
    (name, A, b, bc, w, vol) := c;
    id := "inconsistent " | name;
    G := gkzSystem(A, b, w);
    C := gkzSystem(A, bc, w);
    d := systemRank G;
    zero := toList(d + 1 : 0);
    F := fakeIndicialIdeal G;
    expect(id | " consistent", {isConsistent G, isConsistent C}, {false, true});
    expect(id | " unit fake indicial ideal", {#F, F#0 == 1, ideal F == ideal(1_(ring F#0))}, {1, true, true});
    expect(id | " fake exponents", fakeExponents G, {});
    expect(id | " fake exponents from the pairs", pairsOfFake G, {});
    expect(id | " unrealized", unrealizedFakeExponents G, {});
    expect(id | " actual", actualExponents G, {});
    expect(id | " base points", canonicalBase G, {});
    expect(id | " basis", seriesBasis G, {});
    expect(id | " groups", leadingGroups G, {});
    expect(id | " coefficient modules", coefficientModules G, {});
    expect(id | " lattices", exponentLattices G, {});
    expect(id | " contributions", latticeContributions G, {});
    expect(id | " profile", logarithmicProfile G, zero);
    expect(id | " leading profile", leadingLogarithmicProfile G, zero);
    expect(id | " joint profile", entries jointLogarithmicProfile G, toList(d + 1 : zero));
    expect(id | " euler koszul", eulerKoszulRanks G, zero);
    expect(id | " holonomic rank", gkzRank G, 0);
    expect(id | " volume", normalizedVolume G, vol);
    expect(id | " rank jump", rankJump G, 0);
    expect(id | " standard pairs", standardPairs G, standardPairs C);
    expect(id | " squarefree", (value(GKZSeries#"private dictionary"#"squarefreeInitial")) G, name != "quartic");
    expect(id | " control fake exponents nonempty", #fakeExponents C > 0, true);
    expect(id | " control fake exponents on all rows", satisfiesAllRows C, true);
    expect(id | " control fake exponents from the pairs", pairsOfFake C, fakeExponents C);
    expect(id | " control contributions", sum(latticeContributions C, x -> x#"excess"), rankJump C)))
dependent = gkzSystem({{1,1},{2,2}}, {"1","2"}, {"1","0"})
dependentSwapped = gkzSystem({{2,2},{1,1}}, {"2","1"}, {"1","0"})
expect("dependent rows fake exponents", {fakeExponents dependent, fakeExponents dependentSwapped}, {{{0_QQ, 1_QQ}}, {{0_QQ, 1_QQ}}})
expect("dependent rows actual exponents", {actualExponents dependent, actualExponents dependentSwapped}, {{{0, {0_QQ, 1_QQ}}}, {{0, {0_QQ, 1_QQ}}}})
expect("dependent rows unrealized", {unrealizedFakeExponents dependent, unrealizedFakeExponents dependentSwapped}, {{}, {}})
expect("dependent rows on all rows", {satisfiesAllRows dependent, satisfiesAllRows dependentSwapped}, {true, true})
dependentIdeal = fakeIndicialIdeal dependent
dependentSwappedIdeal = fakeIndicialIdeal dependentSwapped
expect("dependent rows fake indicial ideal", ideal dependentIdeal == ideal apply(dependentSwappedIdeal, f -> sub(f, vars ring dependentIdeal#0)), true)
expect("dependent rows fake indicial ideal is proper", ideal dependentIdeal == ideal(1_(ring dependentIdeal#0)), false)
expect("dependent rows rank jump", {gkzRank dependent, rankJump dependent, rankJump dependentSwapped}, {1, 0, 0})
expect("dependent rows contributions", apply(latticeContributions dependent, x -> {x#"lattice", x#"simplexCount", x#"excess", x#"cohenMacaulay"}), {{0, 1, 0, true}})
expect("dependent rows contributions swapped", apply(latticeContributions dependentSwapped, x -> {x#"lattice", x#"simplexCount", x#"excess", x#"cohenMacaulay"}), {{0, 1, 0, true}})

flowA = {{1,1,1,0,0,0,0,0,0},{0,0,0,1,1,1,0,0,0},{0,0,0,0,0,0,1,1,1},{1,0,0,1,0,0,1,0,0},{0,1,0,0,1,0,0,1,0},{0,0,1,0,0,1,0,0,1}}
flowG = gkzSystem(flowA, toList(6 : 0), {0,1,1,1,0,1,1,1,0})
seriesBasis flowG;
expect("product recognized for the flows", flowG#"cache"#?"product", true)
expect("flow minimal points of the stratum {0,4,8}", flowG#"cache"#"simplexLowest"#(0, {0,4,8}), {3_QQ, apply({{-1,0,1,1,-1,0,0,1,-1},{-1,1,0,0,-1,1,1,0,-1}}, v -> apply(v, x -> x_QQ))})
flowH = gkzSystem(flowA, {1,0,0,1,0,0}, {0,1,1,1,0,1,1,1,0})
flowK = gkzSystem(flowA, {1,0,0,1,0,0}, {0,1,1,1,0,1,1,1,0})
remove(flowK#"cache", "product")
seriesBasis flowH;
seriesBasis flowK;
expect("flow minimal points against the enumeration", sort pairs flowH#"cache"#"simplexLowest", sort pairs flowK#"cache"#"simplexLowest")
fromFake = value(GKZSeries#"private dictionary"#"leadingSummaryFromFake")
fromStrata = value(GKZSeries#"private dictionary"#"leadingSummaryFromStrata")
strataBuilt = value(GKZSeries#"private dictionary"#"strataBuilt")
fromPairs = value(GKZSeries#"private dictionary"#"fakeExponentsFromPairs")
lauricellaA = s -> {apply(s + 1, k -> 1) | apply(s + 1, k -> 0), apply(s + 1, k -> 0) | apply(s + 1, k -> 1)} | apply(s, i -> apply(2 * s + 2, j -> if j == i or j == s + 1 + i then 1 else 0))
fd2 = gkzSystem(lauricellaA 2, toList(4 : "0"), {"0","0","0","0","1","4"})
zero6 = toList(6 : 0_QQ)
expect("F_D(2) fake exponents", fakeExponents fd2, {zero6})
expect("F_D(2) base point", canonicalBase fd2, {zero6})
expect("F_D(2) actual exponents", actualExponents fd2, {{0, zero6}})
expect("F_D(2) unrealized", unrealizedFakeExponents fd2, {})
expect("F_D(2) leading profile", leadingLogarithmicProfile fd2, {1,2,0,0,0})
expect("F_D(2) joint profile", entries jointLogarithmicProfile fd2, {{1,0,0,0,0},{0,2,0,0,0},{0,0,0,0,0},{0,0,0,0,0},{0,0,0,0,0}})
expect("F_D(2) without strata", strataBuilt fd2, false)
expect("F_D(2) standard pairs", #standardPairs fd2, 3)
expect("F_D(2) fake exponents from the pairs", fromPairs fd2, {zero6})
quinticZero = gkzSystem({{1,1,1,1,1,1},{0,1,2,3,4,5}}, {"0","0"}, {"0","1","3","7","15","31"})
expect("quintic fake exponents", fakeExponents quinticZero, {toList(6 : 0_QQ)})
expect("quartic fake exponents", fakeExponents base, sort apply({{-1,2,0,0},{0,0,2,-1},{0,1/2,1/2,0},{0,1,-1,1},{1,-1,1,0}}, v -> apply(v, x -> x_QQ)))
expect("quartic jump actual exponents contain the literature", isSubset(apply({{-1,2,0,0},{0,0,2,-1}}, v -> {0, apply(v, x -> x_QQ)}), actualExponents base), true)
scan({
    ("ties", {{1,1,1,1,1},{0,1,5,10,11}}, {"-1","-2"}, {"10","6","5","8","8"}),
    ("quartic jump", {{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"5","1","1","4"}),
    ("quartic coarse", {{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"}),
    ("quartic labels", {{1,1,1,1},{0,1,3,4}}, {"1/2","1/3"}, {"5","1","1","4"}),
    ("repeated column", {{1,1,1},{0,0,1}}, {"1/2","1/3"}, {"1","0","0"}),
    ("several minimal points", flowA, toList(6 : "0"), {"0","1","1","1","0","1","1","1","0"}),
    ("F_D(2)", lauricellaA 2, toList(4 : "0"), {"0","0","0","0","1","4"})}, c -> (
    (name, A, b, w) := c;
    G1 := gkzSystem(A, b, w);
    a1 := fromFake G1;
    expect(name | " fake path without strata", strataBuilt G1, false);
    s1 := fromStrata G1;
    G2 := gkzSystem(A, b, w);
    s2 := fromStrata G2;
    a2 := fromFake G2;
    scan(keys a1, k -> (
        expect(name | " fake against strata " | k, a1#k, s1#k);
        expect(name | " fake after strata " | k, a2#k, a1#k);
        expect(name | " strata after fake " | k, s2#k, s1#k)))))
degreeBasis = value(GKZSeries#"private dictionary"#"degreeBasis")
termCoordinates = value(GKZSeries#"private dictionary"#"termCoordinates")
oldDegreeData = value(GKZSeries#"private dictionary"#"degreeModuleData")
moduleIdealsOf = value(GKZSeries#"private dictionary"#"moduleIdealsOf")
chosenOf = N -> apply(degreeBasis N, d -> apply(d#"chosen", c -> {c#0, c#1}))
coordinateOf = (N, ex) -> flatten entries termCoordinates(N, sum ex, {{ex, 1}})
multMatrix = (N, D, j) -> entries((degreeBasis N)#D#"T"#j)
qq = L -> apply(L, r -> if instance(r, List) then qq r else r_QQ)
tableBuilt = N -> any(keys N#"cache", k -> instance(k, Sequence) and #k > 0 and k#0 === "ordered monomials")
twoPoints = relativeFaceModule({{"1", "1"}}, {{}, {0}, {1}})
expect("degree basis two points", chosenOf twoPoints, {{{0, {0, 0}}}, {{0, {0, 1}}}})
expect("degree basis two points T_0", multMatrix(twoPoints, 1, 0), qq {{-1}})
expect("degree basis two points T_1", multMatrix(twoPoints, 1, 1), qq {{1}})
expect("degree basis two points s_0", coordinateOf(twoPoints, {1, 0}), qq {-1})
twoBirths = relativeFaceModule({{"1", "1"}}, {{0}, {1}})
expect("degree basis two generators", chosenOf twoBirths, {{}, {{1, {0, 1}}, {1, {1, 0}}}})
lateGenerator = relativeFaceModule({{"1", "0"}, {"0", "1"}}, {{0, 1}})
expect("degree basis generator after zero degrees", chosenOf lateGenerator, {{}, {}, {{2, {1, 1}}}})
expect("degree basis generator after zero degrees, s_0^2", coordinateOf(lateGenerator, {2, 0}), qq {0})
triangleModule = relativeFaceModule({{"1", "0", "1"}, {"0", "1", "1"}}, {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}})
expect("degree basis triangle", chosenOf triangleModule, {{{0, {0, 0, 0}}}, {{0, {0, 0, 1}}}, {{0, {0, 0, 2}}}})
expect("degree basis triangle degree one", apply({{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, ex -> coordinateOf(triangleModule, ex)), qq {{-1}, {-1}, {1}})
expect("degree basis triangle degree two", apply({{2, 0, 0}, {1, 1, 0}, {1, 0, 1}, {0, 2, 0}, {0, 1, 1}, {0, 0, 2}}, ex -> coordinateOf(triangleModule, ex)), qq {{1}, {1}, {-1}, {1}, {-1}, {1}})
squareModule = relativeFaceModule({{"1", "0", "1", "1"}, {"0", "1", "1", "2"}}, {{}, {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3}})
expect("degree basis square", chosenOf squareModule, {{{0, {0, 0, 0, 0}}}, {{0, {0, 0, 0, 1}}, {0, {0, 0, 1, 0}}}, {{0, {0, 0, 0, 2}}}})
expect("degree basis square degree one", apply({{1, 0, 0, 0}, {0, 1, 0, 0}}, ex -> coordinateOf(squareModule, ex)), qq {{-1, -1}, {-2, -1}})
expect("degree basis square degree two", apply({{0, 0, 1, 1}, {0, 0, 2, 0}, {2, 0, 0, 0}, {0, 2, 0, 0}, {1, 1, 0, 0}, {1, 0, 0, 1}, {0, 1, 1, 0}, {1, 0, 1, 0}, {0, 1, 0, 1}}, ex -> coordinateOf(squareModule, ex)), qq {{-2}, {2}, {-1}, {-2}, {-2}, {1}, {2}, {0}, {0}})
expect("degree basis square merges s_2 s_3", ((degreeBasis squareModule)#2#"stats")#"goodRaw" - ((degreeBasis squareModule)#2#"stats")#"candidates", 1)
expect("degree basis square distribution", apply(degreeBasis squareModule, d -> #(d#"chosen")), logarithmicProfile squareModule)
expect("degree basis empty module", chosenOf relativeFaceModule({{"1", "1"}}, {}), {{}, {}})
expect("degree basis empty module without vertices", chosenOf relativeFaceModule({}, {}, NVertices => 0), {{}})
expect("degree basis empty face", chosenOf relativeFaceModule({{"1", "0"}, {"0", "1"}}, {{}}), {{{0, {0, 0}}}, {}, {}})
scan(relativeFaceCases, c -> if c#"nvertices" > 0 then (
    id := c#"id";
    Nnew := relativeFaceModule(c#"columns", c#"goodFaces", NVertices => c#"nvertices");
    Nold := relativeFaceModule(c#"columns", c#"goodFaces", NVertices => c#"nvertices");
    (Q, JE, IK) := moduleIdealsOf Nold;
    old := apply(nforms Nold + 1, D -> oldDegreeData(Nold, Q, JE, IK, D));
    expect(id | " degree basis against all monomials", chosenOf Nnew, apply(old, d -> apply(d#"chosen", x -> {x#0, x#1})));
    expect(id | " dual coordinates against all monomials", all(#old, D -> all(old#D#"monomials", m -> coordinateOf(Nnew, m#1) == (if old#D#"dual"#?(m#1) then old#D#"dual"#(m#1) else toList(#(old#D#"chosen") : 0_QQ)))), true);
    expect(id | " degree basis distribution", apply(nforms Nnew + 1, q -> #select(flatten apply(#(degreeBasis Nnew), D -> apply((degreeBasis Nnew)#D#"chosen", x -> D - x#0)), y -> y == q)), logarithmicProfile Nnew);
    expect(id | " degree basis without the table", tableBuilt Nnew, false)))
scan({
    ("quartic jump", {{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"5","1","1","4"}),
    ("quartic labels", {{1,1,1,1},{0,1,3,4}}, {"1/2","1/3"}, {"5","1","1","4"}),
    ("ties", {{1,1,1,1,1},{0,1,5,10,11}}, {"-1","-2"}, {"10","6","5","8","8"}),
    ("several minimal points", flowA, toList(6 : "0"), {"0","1","1","1","0","1","1","1","0"}),
    ("F_D(2)", lauricellaA 2, toList(4 : "0"), {"0","0","0","0","1","4"})}, c -> (
    (name, A, b, w) := c;
    G1 := gkzSystem(A, b, w);
    G2 := gkzSystem(A, b, w);
    G2#"cache"#"allMonomials" = true;
    viewOf := G -> {apply(seriesBasis G, S -> {S#"degree", S#"monomial", S#"logDegree", seriesString(S, 4)}), coefficientModules G, (fromFake G)#"coefficientSpaces"};
    expect(name | " degree basis against all monomials", viewOf G1, viewOf G2);
    expect(name | " no table of all monomials", any(G1#"lattices", L -> tableBuilt L#"module"), false)))
bigShear = 2^80 + 7
expect("large row shear", gkzRank gkzSystem({{1,1+bigShear,1+2*bigShear},{0,1,2}}, {1+bigShear,1}, {0,-1,0}), 2)
expect("large weight scale", gkzRank gkzSystem({{1,1,1},{0,1,2}}, {0,0}, {0,-bigShear,0}), 2)
smallBox = first seriesBasis gkzSystem({{1,1}}, {1/2}, {10^8,10^8+1})
smallTerms = seriesInBox(smallBox, {-1/2,0}, {1/2,1})
expect("small box with large absolute weights", apply(smallTerms, t -> t#0), {{1/2,0/1},{-1/2,1/1}})
expect("small box coefficients", apply(smallTerms, t -> lift(t#1, QQ)), {1/1,1/2})
scan({0,5,bigShear}, m -> (
    A := {{1,1+m,1+2*m},{0,1,2}};
    w := {0,-1,0};
    H := gkzSystem(gkzPreprocess(A, w), {1+m,1});
    G := gkzSystem({{1,1,1},{0,1,2}}, {1,1}, w);
    view := X -> {triangulation X, fakeExponents X, apply(seriesBasis X, S -> seriesString(S, 2))};
    expect("row shear preprocessing " | toString m, view H, view G)))
closeRows = apply({bigShear,bigShear+1}, m -> {m,m+1,m+2})
closeG = gkzSystem(closeRows, {(2*bigShear+1)/3,(2*bigShear+3)/3}, {0,2,0})
plainG = gkzSystem({{1,1,1},{0,1,2}}, {2/3,1/3}, {0,2,0})
expect("large residue representatives", apply(seriesBasis closeG, S -> seriesString(S, 2)), apply(seriesBasis plainG, S -> seriesString(S, 2)))
scaledG = gkzSystem({{1,1,1},{0,1,2}}, {0,0}, {3,3-bigShear,3})
originalG = gkzSystem({{1,1,1},{0,1,2}}, {0,0}, {0,-1,0})
expect("primitive weights for order only", apply(seriesBasis scaledG, S -> seriesString(S, 2*bigShear)), apply(seriesBasis originalG, S -> seriesString(S, 2)))
scan({2^29-1,2^29+1,2^30-1,bigShear}, m -> (
    G := gkzSystem({{1,1,1},{0,1,4}}, {0,0}, {1,m,0});
    expect("weight times the degree " | toString m, apply(flatten entries gens initialIdeal G, x -> first exponents x), {{0,4,0}});
    expect("weight boundary facets " | toString m, triangulation G, {{0,2}});
    expect("weight boundary volume " | toString m, normalizedVolume G, 4)))
largeA = {{1,1,1,1},{0,1,3,4}}
smallW = {1,0,10,2}
smallG = gkzSystem(largeA, {1,2}, smallW)
scan({bigShear*smallW, bigShear*smallW+largeA#1}, u -> (
    G := gkzSystem(largeA, {1,2}, u);
    expect("translated initial ideal", sort apply(flatten entries gens initialIdeal G, x -> first exponents x), sort {{3,0,0,1},{0,1,1,0},{2,0,1,0},{1,0,2,0},{0,0,3,0}});
    expect("translated fake exponents", sort fakeExponents G, sort fakeExponents smallG);
    expect("translated actual exponents", sort actualExponents G, sort actualExponents smallG)))
expectError("large intermediate monomial", () -> gkzPreprocess(largeA, {0,0,2^30-1,1}))
expectError("large residual weights", () -> gkzPreprocess(largeA, {0,0,1,bigShear}))
expectError("negative check bound", () -> checkSeries(smallBox, -1))
expectError("fractional homological degree", () -> intervalHomology(relativeFaceModule({{1}}, {{},{0}}), -1, 1, 1/2, 1))
expectError("fractional column degree", () -> columnJumpIdeals({{1}}, {{0}}, -1, 1, 1/2, 1, NVariables => 1))
expectError("split minors limit", () -> columnJumpIdeals(apply(108, i -> {1,1,1}), {{0,1,2}}, -1, 3, 0, 1, NVariables => 1))
longColumn = apply(10, i -> apply(21, j -> if i == j%10 then {{{1},1}} else 0))
longJump = columnJumpIdeals(longColumn, {{}} | apply(21, j -> {j}), -1, 0, 0, 1, NVariables => 1)
expect("univariate orders beyond the minors limit", longJump#"orders", reverse toList(1..10))
coprimeJump = columnJumpIdeals({{{{{1},1}},0},{0,{{{0},1},{{1},1}}}}, {{},{0},{1}}, -1, 0, 0, 1, NVariables => 1)
expect("coprime diagonal factors", coprimeJump#"orders", {1,0})
print("GKZSeries Macaulay2 tests: " | toString checks | " checks, " | toString(#failures) | " failures")
scan(toList failures, f -> print f)
if #failures > 0 then exit 1
