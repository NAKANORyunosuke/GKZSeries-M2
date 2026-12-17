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
        cyc := try intervalHomology(N, s, t, p, D, Backend => "cycles") else w;
        expect(id | " cycles " | toString(s, t, p, D), cyc, w));
    ss := spectralSequenceData(N, Verify => true);
    expect(id | " E1", ss#"E1", toTable(c#"E1", 3));
    expect(id | " d", ss#"differentialRanks", toTable(c#"differential_ranks", 4));
    expect(id | " survivors", ss#"survivors", toTable(c#"survivors", 3));
    expect(id | " P(1)", sum P, sum(h#(-1)));
    expect(id | " P(0)", P#0, logarithmFreeDimension N);
    expect(id | " C_q", cumulativeDimensions N, accumulate(plus, 0, P));
    for p from 0 to e + 1 do expect(id | " D=e+1", intervalHomology(N, -1, e, p, e + 1), 0);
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
    expect(id | " basis size", #seriesBasis G, gkzRank G);
    expect(id | " independence", checkBasisIndependence G, true);
    expect(id | " series checks", all(seriesBasis G, S -> first checkSeries(S, 1)), true)))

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




print("GKZSeries Macaulay2 tests: " | toString checks | " checks, " | toString(#failures) | " failures")
scan(toList failures, f -> print f)
if #failures > 0 then exit 1
