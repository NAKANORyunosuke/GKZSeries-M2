load(here | "fixtures-saito.m2")
saitoRationals = v -> apply(v, parseRational)
scan(saitoCases, c -> (
    id := c#"id";
    G := gkzSystem(c#"A", c#"beta", c#"w");
    P := saitoExponentClasses G;
    expect(id | " pairs", #P, #(c#"pairs"));
    scan(#P, k -> (
        p := P#k;
        q := c#"pairs"#k;
        expect(id | " sigma " | toString k, p#"sigma", q#"sigma");
        expect(id | " columns " | toString k, p#"columns", q#"columns");
        expect(id | " vertices " | toString k, p#"vertices", q#"vertices");
        expect(id | " mu " | toString k, p#"mu", saitoRationals q#"mu");
        expect(id | " classes " | toString k, apply(p#"classes", x -> {x#"label", x#"U", x#"face", x#"minimal"}),
            apply(q#"classes", y -> {saitoRationals y#"label", y#"U", y#"face", y#"minimal"}))));
    expect(id | " minimal count", sum(P, p -> #select(p#"classes", x -> x#"minimal")), c#"logarithm_free_dimension");
    expect(id | " logarithm-free dimension", logarithmFreeDimension G, c#"logarithm_free_dimension");
    scan(c#"queries", q -> (
        r := saitoExponentClasses(G, q#"sigma", q#"x");
        name := id | " query " | toString q#"sigma" | " " | toString q#"x";
        expect(name | " sigma", r#"sigma", q#"sigma");
        expect(name | " mu", r#"mu", saitoRationals q#"mu");
        expect(name | " labels", apply(r#"classes", x -> x#"label"), apply(q#"labels", saitoRationals))));
    zero := apply(#(c#"A"), i -> 0);
    scan(c#"invalid_faces", F -> expectError(id | " invalid face " | toString F, () -> saitoExponentClasses(G, F, zero)));
    scan(c#"invalid_queries", q -> expectError(id | " invalid query " | toString q, () -> saitoExponentClasses(G, q#0, q#1)));
    Aq := G#"inputMatrix";
    scan(P, p -> scan(p#"classes", x -> (
        below := select(P, q -> #(q#"sigma") < #(p#"sigma") and isSubset(q#"sigma", p#"sigma") and any(q#"classes", y -> y#"label" == x#"label"));
        expect(id | " proper faces " | toString p#"sigma" | " " | toString x#"label", #below == 0, x#"minimal");
        scan(below, q -> (
            lift := if #(q#"sigma") == 0 then zero else flatten entries(Aq_(q#"sigma") * transpose matrix{q#"mu"});
            image := saitoExponentClasses(G, p#"sigma", lift);
            expect(id | " image mu " | toString p#"sigma", image#"mu", p#"mu");
            expect(id | " image label " | toString p#"sigma", any(image#"classes", y -> y#"label" == x#"label"), true))))));
    scan(P, p -> if #(p#"sigma") > 0 then scan(p#"columns", j -> (
        base := flatten entries(Aq_(p#"sigma") * transpose matrix{p#"mu"});
        aj := flatten entries Aq_{j};
        expect(id | " lift plus column " | toString j, (saitoExponentClasses(G, p#"sigma", apply(base, aj, (a, b) -> a + b)))#"mu", p#"mu");
        expect(id | " lift minus column " | toString j, (saitoExponentClasses(G, p#"sigma", apply(base, aj, (a, b) -> a - 2 * b)))#"mu", p#"mu"))))))
conicHalf = gkzSystem({{1,1,1},{0,1,2}}, {"1/2","1/2"}, {0,1,0})
expect("conic half pairs", apply(saitoExponentClasses conicHalf, p -> {p#"sigma", p#"mu", apply(p#"classes", x -> {x#"label", x#"minimal"})}),
    {{{0,2}, {1/4,1/4}, {{{1/4,0_QQ,1/4}, true}, {{3/4,0_QQ,3/4}, true}}}})
expect("conic half lift", apply((saitoExponentClasses(conicHalf, {0,2}, {3/2,3/2}))#"classes", x -> x#"label"), {{1/4,0_QQ,1/4}, {3/4,0_QQ,3/4}})
conicZero = gkzSystem({{1,1,1},{0,1,2}}, {0,0}, {0,1,0})
expect("conic zero other class", (saitoExponentClasses(conicZero, {0,2}, {1/2,1/2}))#"mu", {1/4,1/4})
expect("conic zero other class empty", (saitoExponentClasses(conicZero, {0,2}, {1/2,1/2}))#"classes", {})
inconsistentSaito = gkzSystem({{1,1},{1,1}}, {0,1}, {0,1})
expect("saito inconsistent", saitoExponentClasses inconsistentSaito, {})
expect("saito inconsistent query", (saitoExponentClasses(inconsistentSaito, {0}, {1,1}))#"classes", {})
expectError("saito inconsistent outside", () -> saitoExponentClasses(inconsistentSaito, {0}, {1,0}))
