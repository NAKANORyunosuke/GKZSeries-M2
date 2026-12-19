newPackage("GKZSeries",
    Version => "0.1.0",
    Date => "December 15, 2026",
    Headline => "formal series solutions of A-hypergeometric systems",
    Authors => {{Name => "NAKANO Ryunosuke"}},
    Keywords => {"D-modules"},
    PackageImports => {"Polyhedra"},
    DebuggingMode => false
    )

export {
    "RelativeFaceModule",
    "relativeFaceModule",
    "NVertices",
    "Backend",
    "parseRational",
    "nforms",
    "goodFaces",
    "faceBirths",
    "minimalGoodFaces",
    "intervalHomology",
    "cycleCount",
    "intervalHomologyTable",
    "quotientDimensions",
    "logarithmicProfile",
    "cumulativeDimensions",
    "logarithmFreeDimension",
    "solutionDimension",
    "koszulDimensions",
    "eulerKoszulRanks",
    "imageRankDirect",
    "spectralSequenceData",
    "GKZSystem",
    "ExponentLattice",
    "gkzSystem",
    "GKZPreprocessing",
    "gkzPreprocess",
    "systemRank",
    "isConsistent",
    "triangulation",
    "initialIdeal",
    "toricIdeal",
    "normalizedVolume",
    "simplexIndices",
    "exponentLattices",
    "relativeFaceModules",
    "gkzRank",
    "rankJump",
    "SeriesBasisElement",
    "seriesBasis",
    "seriesCoefficient",
    "truncatedSeries",
    "seriesInBox",
    "checkSeries",
    "checkBasisIndependence",
    "leadingGroups",
    "actualExponents",
    "leadingLogarithmicProfile",
    "jointLogarithmicProfile",
    "fakeExponents",
    "fakeIndicialIdeal",
    "unrealizedFakeExponents",
    "canonicalBase",
    "coefficientModules",
    "seriesString",
    "latticeContributions",
    "parameterNeighborhood",
    "nearbyParameter",
    "jumpIdeals",
    "columnJumpIdeals",
    "rankDrop",
    "NVariables"
    }

RelativeFaceModule = new Type of MutableHashTable
GKZSystem = new Type of MutableHashTable
GKZPreprocessing = new Type of HashTable
gkzBuildCounts = new MutableHashTable from {"triangulation" => 0, "groebner" => 0}
ExponentLattice = new Type of HashTable

gkzInvalid = msg -> error("GKZSeries: invalid input: " | msg)
gkzUnsupported = msg -> error("GKZSeries: unsupported input: " | msg)

parseRational = method()
parseRational ZZ := x -> x_QQ
parseRational QQ := x -> x
parseRational String := str -> (
    t := replace("^ +| +$", "", str);
    if not match("^-?[0-9]+(/[0-9]+)?$", t) then gkzInvalid("not an exact rational number: \"" | str | "\"");
    parts := separate("/", t);
    num := value parts#0;
    den := if #parts == 2 then value parts#1 else 1;
    if den == 0 then gkzInvalid("zero denominator: \"" | str | "\"");
    num_QQ / den
    )
parseRational Thing := x -> gkzUnsupported("coefficient of class " | toString class x | " is not an exact rational number")

faceKey = (F, n) -> sum(#F, i -> (F#i + 1) * (n + 2)^(n - i))

sortFaces = (faces, n) -> apply(sort apply(faces, F -> {faceKey(F, n), F}), last)

columnRank = (A, F) -> if #F == 0 then 0 else rank A_F

relativeFaceModule = method(Options => {NVertices => null})
relativeFaceModule(List, List) := opts -> (rows, faces) -> (
    A := if #rows == 0 then (
        if opts.NVertices === null then gkzInvalid "NVertices is required when there are no forms";
        map(QQ^0, QQ^(opts.NVertices), 0)
        ) else (
        widths := unique apply(rows, r -> #r);
        if #widths != 1 then gkzInvalid "rows of the projected columns have different lengths";
        matrix(QQ, apply(rows, r -> apply(r, parseRational)))
        );
    e := numRows A;
    n := numColumns A;
    if opts.NVertices =!= null and opts.NVertices != n then gkzInvalid("the matrix has " | toString n | " columns but NVertices = " | toString opts.NVertices);
    if rank A != e then gkzInvalid "the projected columns must have full row rank";
    fs := unique apply(faces, F -> (
        G := sort toList F;
        if #(unique G) != #G then gkzInvalid("face " | toString G | " repeats a vertex");
        if any(G, v -> not instance(v, ZZ) or v < 0 or v >= n) then gkzInvalid("face " | toString G | " has a vertex outside 0.." | toString(n - 1));
        if columnRank(A, G) != #G then gkzInvalid("the columns of face " | toString G | " are dependent");
        G));
    fs = sortFaces(fs, n);
    faceSet := set fs;
    scan(fs, G -> scan(subsets G, F -> if faceSet#?F then scan(G, v -> (
        if not member(v, F) and not faceSet#?(sort append(F, v)) then
            gkzInvalid("the good faces are not order-convex at " | toString F | " in " | toString G)))));
    birth := new HashTable from apply(fs, G -> G => min apply(select(subsets G, F -> faceSet#?F), F -> #F));
    new RelativeFaceModule from {
        "columns" => A,
        "e" => e,
        "n" => n,
        "faces" => fs,
        "faceSet" => faceSet,
        "birth" => birth,
        "cache" => new MutableHashTable
        }
    )

nforms = method()
nforms RelativeFaceModule := N -> N#"e"

goodFaces = method()
goodFaces RelativeFaceModule := N -> N#"faces"

faceBirths = method()
faceBirths RelativeFaceModule := N -> apply(N#"faces", G -> {G, N#"birth"#G})

minimalGoodFaces = method()
minimalGoodFaces RelativeFaceModule := N -> select(N#"faces", G -> N#"birth"#G == #G)

ambientData = N -> (
    if N#"cache"#?"ambient" then return N#"cache"#"ambient";
    n := N#"n";
    e := N#"e";
    s := getSymbol "s";
    R := QQ(monoid[s_0..s_(n - 1)]);
    x := gens R;
    A := N#"columns";
    theta := matrix{apply(e, i -> sum(n, v -> A_(i, v) * x#v))};
    lower := set flatten apply(N#"faces", G -> subsets G);
    nonfaces := unique flatten apply(toList lower, F -> apply(select(n, v -> not member(v, F)), v -> sort append(F, v)));
    minimalNonfaces := select(nonfaces, G -> not lower#?G and all(G, v -> lower#?(delete(v, G))));
    mono := F -> product(F, v -> x#v);
    IK := if #(N#"faces") == 0 then ideal(1_R) else ideal(apply(minimalNonfaces, mono) | {0_R});
    gensUpTo := r -> ideal(apply(select(N#"faces", G -> N#"birth"#G <= r and N#"birth"#G == #G), mono) | {0_R});
    result := new HashTable from {"ring" => R, "theta" => theta, "IK" => IK, "J" => gensUpTo, "minimalNonfaces" => sort minimalNonfaces};
    N#"cache"#"ambient" = result;
    result
    )

intervalModule = (N, s, t) -> (
    a := ambientData N;
    J := a#"J";
    IK := a#"IK";
    subquotient(gens(J(t) + IK), gens(J(s) + IK))
    )

koszulOn = (N, Q) -> (koszul (ambientData N)#"theta") ** Q

checkDegrees = (p, D) -> (
    if not instance(p, ZZ) or not instance(D, ZZ) then gkzInvalid "the degrees must be integers"
    )

checkInterval = (N, s, t) -> (
    if not instance(s, ZZ) or not instance(t, ZZ) then gkzInvalid "the interval endpoints must be integers";
    if not (-1 <= s and s <= t and t <= N#"e") then
        gkzInvalid("interval (" | toString s | ", " | toString t | "] is outside -1 <= s <= t <= e = " | toString N#"e")
    )

intervalDimensions = (N, s, t) -> (
    key := ("interval", s, t);
    if N#"cache"#?key then return N#"cache"#key;
    e := N#"e";
    out := new MutableHashTable;
    if e == 0 then (
        if s < 0 and t >= 0 and #(N#"faces") > 0 then out#(0, 0) = 1
        ) else if s < t then (
        Q := intervalModule(N, s, t);
        C := koszulOn(N, Q);
        for p from 0 to e do (
            H := HH_p C;
            for D from p to e + 1 do (
                v := hilbertFunction(D, H);
                if v != 0 then out#(p, D) = v));
        );
    result := new HashTable from out;
    N#"cache"#key = result;
    result
    )

intervalHomology = {Backend => "support"} >> opts -> args -> (
    (N, s, t, p, D) := args;
    checkInterval(N, s, t);
    checkDegrees(p, D);
    if p < 0 or D < 0 or p > D then return 0;
    if not member(opts.Backend, {"support", "direct"}) then (
        if not member(opts.Backend, {"link", "cycles"}) then gkzInvalid("unknown backend " | toString opts.Backend | "; use \"support\", \"direct\", \"link\" or \"cycles\"");
        return backendHomology(N, s, t, p, D, opts.Backend));
    h := if opts.Backend == "direct" then intervalDimensions(N, s, t) else supportDimensions(N, s, t);
    if h#?(p, D) then h#(p, D) else 0
    )

cycleCount = (N, s, t, p, D) -> (
    checkInterval(N, s, t);
    checkDegrees(p, D);
    if p < 0 or D < 0 or p > D or D > N#"e" or s >= t then return 0;
    if not any(N#"faces", G -> s < N#"birth"#G and N#"birth"#G <= t) then return 0;
    data := transferData(N, s, t);
    max(cycleKernel(N, data, D - p, D, true), cycleKernel(N, data, D - p - 1, D, true))
    )

relativeFacesOf = (N, s, t) -> select(N#"faces", G -> s < N#"birth"#G and N#"birth"#G <= t)

wedgeCoordinates = (N, F, D) -> (
    e := N#"e";
    U := if #F == 0 then id_(QQ^e) else gens ker transpose (N#"columns")_F;
    Js := subsets(e, D);
    Is := subsets(numColumns U, D);
    if #Is == 0 then return map(QQ^(#Js), QQ^0, 0);
    matrix(QQ, apply(Js, J -> apply(Is, I -> if D == 0 then 1_QQ else det submatrix(U, J, I))))
    )

signBefore = (L, v) -> if odd(#select(L, x -> x < v)) then -1 else 1

wedgeCached = (N, F, p) -> (
    k := ("wedge", F, p);
    if not N#"cache"#?k then N#"cache"#k = wedgeCoordinates(N, F, p);
    N#"cache"#k
    )

contractionMatrix = (N, v, p) -> (
    k := ("contraction", v, p);
    if N#"cache"#?k then return N#"cache"#k;
    e := N#"e";
    A := N#"columns";
    rowsK := subsets(e, p - 1);
    colsI := subsets(e, p);
    pos := new HashTable from apply(#rowsK, i -> rowsK#i => i);
    M := mutableMatrix(QQ, #rowsK, #colsI);
    scan(#colsI, c -> scan(colsI#c, i -> (
        K := delete(i, colsI#c);
        x := A_(i, v);
        if x != 0 then M_(pos#K, c) = M_(pos#K, c) + signBefore(K, i) * x)));
    N#"cache"#k = matrix M;
    N#"cache"#k
    )

supportComplex = (N, D) -> (
    key := ("support complex", D);
    if N#"cache"#?key then return N#"cache"#key;
    e := N#"e";
    top := min(D, e);
    terms := apply(top + 1, p -> select(N#"faces", F -> #F == D - p and e - #F >= p));
    sizes := apply(top + 1, p -> apply(terms#p, F -> binomial(e - #F, p)));
    offsets := apply(top + 1, p -> new HashTable from apply(#(terms#p), k -> (terms#p)#k => sum(take(sizes#p, k))));
    births := apply(top + 1, p -> flatten apply(#(terms#p), k -> toList(((sizes#p)#k) : N#"birth"#((terms#p)#k))));
    faceSet := set N#"faces";
    diffs := apply(toList(1 .. top), p -> (
        M := mutableMatrix(QQ, sum(sizes#(p - 1)), sum(sizes#p));
        scan(terms#p, F -> (
            WF := wedgeCached(N, F, p);
            c0 := (offsets#p)#F;
            scan(select(N#"n", v -> not member(v, F)), v -> (
                G := sort append(F, v);
                if faceSet#?G then (
                    WG := wedgeCached(N, G, p - 1);
                    target := contractionMatrix(N, v, p) * WF;
                    X := target // WG;
                    if WG * X != target then error "GKZSeries internal error: the contraction leaves the exterior power of the annihilator";
                    r0 := (offsets#(p - 1))#G;
                    scan(numRows X, i -> scan(numColumns X, j -> if X_(i, j) != 0 then M_(r0 + i, c0 + j) = M_(r0 + i, c0 + j) + X_(i, j))))))));
        matrix M));
    result := new HashTable from {"births" => births, "differentials" => diffs, "top" => top};
    N#"cache"#key = result;
    result
    )

supportDimensions = (N, s, t) -> (
    key := ("support interval", s, t);
    if N#"cache"#?key then return N#"cache"#key;
    e := N#"e";
    B := sort unique apply(select(N#"faces", G -> s < N#"birth"#G and N#"birth"#G <= t), G -> N#"birth"#G);
    out := new MutableHashTable;
    if #B > 0 then for D from 0 to e do (
        C := supportComplex(N, D);
        sel := p -> if p < 0 or p > C#"top" then {} else positions(C#"births"#p, b -> member(b, B));
        rk := p -> if p < 1 or p > C#"top" then 0 else (
            k := ("support rank", D, p, B);
            if not N#"cache"#?k then (
                r := sel(p - 1);
                c := sel p;
                N#"cache"#k = if #r == 0 or #c == 0 then 0 else rank submatrix(C#"differentials"#(p - 1), r, c));
            N#"cache"#k);
        for p from 0 to C#"top" do (
            v := #(sel p) - rk p - rk(p + 1);
            if v != 0 then out#(p, D) = v));
    result := new HashTable from out;
    N#"cache"#key = result;
    result
    )

doubleComplexHomology = (N, s, t, p, D) -> (
    e := N#"e";
    rel := relativeFacesOf(N, s, t);
    relSet := set rel;
    pairs := select(unique flatten apply(rel, H -> apply(subsets H, F -> (F, H))), x -> #(x#0) <= e - D);
    level := z -> select(pairs, x -> #(x#1) - #(x#0) == z);
    wedgeKey := ("link wedge", D);
    if not N#"cache"#?wedgeKey then N#"cache"#wedgeKey = new MutableHashTable;
    wedge := N#"cache"#wedgeKey;
    wedgeOf := F -> (if not wedge#?F then wedge#F = wedgeCoordinates(N, F, D); wedge#F);
    memoKey := ("link ranks", D, sort unique apply(rel, G -> N#"birth"#G));
    if not N#"cache"#?memoKey then N#"cache"#memoKey = new MutableHashTable;
    memo := N#"cache"#memoKey;
    amb := binomial(e, D);
    dimOf := z -> sum(level z, x -> numColumns wedgeOf(x#0));
    rankUncached := z -> (
        src := level z;
        tgt := level(z + 1);
        if #src == 0 or #tgt == 0 then return 0;
        rowAt := new HashTable from apply(#tgt, i -> tgt#i => i * amb);
        ncols := sum(src, x -> numColumns wedgeOf(x#0));
        if ncols == 0 then return 0;
        M := mutableMatrix(QQ, #tgt * amb, ncols);
        col := 0;
        scan(src, x -> (
            F := x#0;
            H := x#1;
            W := wedgeOf F;
            k := numColumns W;
            put := (r, c) -> for a from 0 to amb - 1 do for b from 0 to k - 1 do M_(rowAt#r + a, col + b) = M_(rowAt#r + a, col + b) + c * W_(a, b);
            scan(N#"n", w -> if not member(w, H) and relSet#?(sort append(H, w)) then put((F, sort append(H, w)), signBefore(H, w)));
            scan(F, v -> put((delete(v, F), H), (if odd(#H) then -1 else 1) * signBefore(F, v)));
            col = col + k));
        rank matrix M
        );
    rankOf := z -> (
        if memo#?z then return memo#z;
        memo#z = rankUncached z
        );
    z := D - p;
    if z < 0 then return 0;
    dimOf z - rankOf z - (if z > 0 then rankOf(z - 1) else 0)
    )

complexSplitting = (dims, ds) -> (
    top := #dims;
    sig := new MutableList from top:null;
    pro := new MutableList from top:null;
    chi := new MutableList from top:null;
    B := map(QQ^(dims#0), QQ^0, 0);
    Cprev := null;
    for z from 0 to top - 1 do (
        n := dims#z;
        dz := if z + 1 < top then ds#z else map(QQ^0, QQ^n, 0);
        Zb := gens ker dz;
        pick := (S, C) -> (
            cur := S;
            out := {};
            scan(numColumns C, j -> (
                tr := cur | C_{j};
                if rank tr > rank cur then (cur = tr; out = append(out, j))));
            C_out);
        Hb := pick(B, Zb);
        Cb := pick(B | Hb, id_(QQ^n));
        P := B | Hb | Cb;
        if numColumns P != n then error "GKZSeries: internal check failed: the splitting of a link complex is incomplete";
        Pinv := if n == 0 then map(QQ^0, QQ^0, 0) else inverse P;
        nb := numColumns B;
        nh := numColumns Hb;
        sig#z = Hb;
        pro#z = submatrix(Pinv, toList(nb .. nb + nh - 1), toList(0 .. n - 1));
        chi#z = if z == 0 then map(QQ^0, QQ^n, 0) else Cprev * submatrix(Pinv, toList(0 .. nb - 1), toList(0 .. n - 1));
        B = if z + 1 < top then dz * Cb else null;
        Cprev = Cb);
    (toList sig, toList pro, toList chi)
    )

transferData = (N, s, t) -> (
    key := ("transfer", s, t);
    if N#"cache"#?key then return N#"cache"#key;
    rel := relativeFacesOf(N, s, t);
    relSet := set rel;
    faces := sortFaces(unique flatten apply(rel, subsets), N#"n");
    faces = apply(sort apply(faces, F -> {#F, F}), last);
    idx := new HashTable from apply(#faces, i -> faces#i => i);
    levels := apply(faces, F -> (
        above := select(rel, H -> isSubset(F, H));
        top := max apply(above, H -> #H - #F);
        apply(top + 1, z -> sort select(above, H -> #H - #F == z))));
    split := apply(#faces, f -> (
        L := levels#f;
        ds := apply(#L - 1, z -> (
            pos := new HashTable from apply(#(L#(z + 1)), k -> (L#(z + 1))#k => k);
            m := mutableMatrix(QQ, #(L#(z + 1)), #(L#z));
            scan(#(L#z), k -> (
                H := (L#z)#k;
                scan(N#"n", v -> if not member(v, H) and relSet#?(sort append(H, v)) then (
                    r := pos#(sort append(H, v));
                    m_(r, k) = m_(r, k) + signBefore(H, v)))));
            matrix m));
        complexSplitting(apply(L, x -> #x), ds)));
    hdim := (f, z) -> if z >= 0 and z < #(levels#f) then numColumns((split#f)#0#z) else 0;
    zmax := max apply(levels, L -> #L);
    offsets := apply(zmax + 1, z -> apply(#faces, f -> sum(f, g -> hdim(g, z))));
    totals := apply(zmax + 1, z -> sum(#faces, f -> hdim(f, z)));
    partialMap := (f, v, z) -> (
        F := faces#f;
        g := idx#(delete(v, F));
        src := (levels#f)#z;
        dst := new HashTable from apply(#((levels#g)#(z + 1)), k -> ((levels#g)#(z + 1))#k => k);
        m := mutableMatrix(QQ, #((levels#g)#(z + 1)), #src);
        sgn := signBefore(F, v);
        scan(#src, k -> m_(dst#(src#k), k) = (if odd(#(src#k)) then -sgn else sgn));
        (g, matrix m));
    Ms := apply(zmax, z -> (
        M := mutableMatrix(QQ, totals#(z + 1), totals#z);
        scan(#faces, f -> (
            h := hdim(f, z);
            if h > 0 then (
                c0 := (offsets#z)#f;
                cur := new MutableHashTable from {f => ((split#f)#0)#z};
                while #(keys cur) > 0 do (
                    y := new MutableHashTable;
                    scan(keys cur, g -> scan(faces#g, v -> (
                        (g2, m) := partialMap(g, v, z);
                        y#g2 = if y#?g2 then y#g2 + m * cur#g else m * cur#g)));
                    nxt := new MutableHashTable;
                    scan(keys y, g2 -> (
                        hg := hdim(g2, z + 1);
                        if hg > 0 then (
                            contrib := ((split#g2)#1)#(z + 1) * y#g2;
                            r0 := (offsets#(z + 1))#g2;
                            for a from 0 to hg - 1 do for b from 0 to h - 1 do M_(r0 + a, c0 + b) = M_(r0 + a, c0 + b) + contrib_(a, b));
                        X2 := -(((split#g2)#2)#(z + 1) * y#g2);
                        if X2 != 0 then nxt#g2 = X2));
                    cur = nxt))));
        matrix M));
    result := new HashTable from {"faces" => faces, "hdim" => hdim, "offsets" => offsets, "totals" => totals, "M" => Ms};
    N#"cache"#key = result;
    result
    )

cycleLimit = 14

frameRows = (N, vertices) -> (
    e := N#"e";
    A := N#"columns";
    nodes := {};
    x := 0;
    while #nodes < e do (
        x = x + 1;
        if all(vertices, v -> sum(e, k -> x^k * A_(k, v)) != 0) then nodes = append(nodes, x));
    matrix(QQ, apply(nodes, a -> apply(e, k -> a^k)))
    )

rowBasis = R -> (
    picked := {};
    scan(numRows R, i -> if rank R^(append(picked, i)) > #picked then picked = append(picked, i));
    R^picked
    )

cycleKernel = (N, data, z, D, countOnly) -> (
    totals := data#"totals";
    if z < 0 or z >= #totals then return 0;
    total := totals#z;
    if total == 0 then return 0;
    Mz := if z < #(data#"M") then (data#"M")#z else map(QQ^0, QQ^total, 0);
    T := gens ker Mz;
    dimT := numColumns T;
    if D == 0 then return (if countOnly then 0 else dimT);
    e := N#"e";
    if D > e or dimT == 0 then return 0;
    faces := data#"faces";
    hdim := data#"hdim";
    gam := new MutableHashTable;
    scan(N#"n", v -> (
        rows := flatten apply(#faces, f -> if member(v, faces#f) then toList((data#"offsets")#z#f .. (data#"offsets")#z#f + hdim(f, z) - 1) else {});
        if #rows > 0 then (
            g := rowBasis T^rows;
            if numRows g > 0 then gam#v = g)));
    vertices := sort keys gam;
    alpha := frameRows(N, vertices) * N#"columns";
    lefts := subsets(e, D);
    lidx := new HashTable from apply(#lefts, i -> lefts#i => i);
    rights := flatten flatten apply(vertices, v -> apply(subsets(e, D - 1), I -> apply(numRows gam#v, k -> (v, I, k))));
    edges := flatten apply(#rights, r -> (
        (v, I, k) := rights#r;
        apply(select(e, i -> not member(i, I) and alpha_(i, v) != 0), i -> (lidx#(sort append(I, i)), r, signBefore(I, i), alpha_(i, v)))));
    nE := #edges;
    nL := #lefts;
    adj := new MutableHashTable;
    scan(nL + #rights, x -> adj#x = {});
    scan(nE, k -> (
        adj#(edges#k#0) = append(adj#(edges#k#0), (nL + edges#k#1, k));
        adj#(nL + edges#k#1) = append(adj#(nL + edges#k#1), (edges#k#0, k))));
    g := new MutableHashTable;
    tree := new MutableHashTable;
    scan(nL + #rights, root -> if not g#?root then (
        g#root = 1_QQ;
        queue := {root};
        while #queue > 0 do (
            x := first queue;
            queue = drop(queue, 1);
            scan(adj#x, yk -> (
                (y, k) := yk;
                if not g#?y then (
                    a := edges#k#3;
                    g#y = if x < nL then a * g#x else g#x / a;
                    tree#k = true;
                    queue = append(queue, y)))))));
    cuts := select(nE, k -> not tree#?k);
    b := #cuts;
    if countOnly then return b;
    if b > cycleLimit then error("GKZSeries: resource limit: the cycle graph has " | toString b | " independent cycles (limit " | toString cycleLimit | "); use the link or direct backend");
    lambda := apply(cuts, k -> edges#k#3 * g#(edges#k#0) / g#(nL + edges#k#1));
    mu := 0;
    cons := {};
    scan(nL, J -> (
        ks := select(nE, k -> edges#k#0 == J);
        if #ks == 0 then mu = mu + dimT else (
            GJ := matrix apply(ks, k -> (r := rights#(edges#k#1); first entries (gam#(r#0))^{r#2}));
            mu = mu + dimT - rank GJ;
            Lk := gens ker transpose GJ;
            scan(numColumns Lk, c -> cons = append(cons, apply(2 * nE, i -> (
                pos := position(ks, k -> k == i);
                if pos === null then 0_QQ else Lk_(pos, c))))))));
    scan(#rights, r -> cons = append(cons, apply(2 * nE, i -> if i >= nE and edges#(i - nE)#1 == r then (edges#(i - nE)#2)_QQ else 0_QQ)));
    scan(nE, k -> if tree#?k then cons = append(cons, apply(2 * nE, i -> if i == k then -1_QQ else if i == nE + k then 1_QQ else 0_QQ)));
    conditions := apply(b, j -> apply(2 * nE, i -> if i == nE + cuts#j then 1_QQ else if i == cuts#j then -(lambda#j) else 0_QQ));
    stacked := if #cons + b == 0 then map(QQ^0, QQ^(2 * nE), 0) else matrix(QQ, cons | conditions);
    mu + numColumns gens ker stacked
    )

transferRankCount = (N, data, z, D) -> if z < 0 or z >= #(data#"totals") then 0 else sum(#(data#"faces"), f -> (
    F := (data#"faces")#f;
    if #F <= N#"e" - D then (data#"hdim")(f, z) * binomial(N#"e" - #F, D) else 0))

backendHomology = (N, s, t, p, D, backend) -> (
    if D > N#"e" or s >= t then return 0;
    if not any(N#"faces", G -> s < N#"birth"#G and N#"birth"#G <= t) then return 0;
    if backend == "link" then return doubleComplexHomology(N, s, t, p, D);
    data := transferData(N, s, t);
    z := D - p;
    cycleKernel(N, data, z, D, false) + cycleKernel(N, data, z - 1, D, false) - transferRankCount(N, data, z - 1, D)
    )

cval = (N, p, s, t, D) -> if p < 0 or s >= t then 0 else intervalHomology(N, s, t, p, D)

intervalHomologyTable = method()
intervalHomologyTable RelativeFaceModule := N -> (
    e := N#"e";
    out := new MutableHashTable;
    for s from -1 to e do for t from s + 1 to e do (
        h := supportDimensions(N, s, t);
        scan(keys h, k -> if k#1 <= e then out#(s, t, k#0, k#1) = h#k));
    new HashTable from out
    )

quotientDimensions = method()
quotientDimensions RelativeFaceModule := N -> (
    e := N#"e";
    new HashTable from apply(toList(-1..e), r -> r => apply(e + 1, D -> cval(N, 0, r, e, D)))
    )

logarithmicProfile = method()
logarithmicProfile RelativeFaceModule := N -> (
    e := N#"e";
    h := quotientDimensions N;
    P := new MutableList from (e + 1 : 0);
    for r from 0 to e do for D from r to e do P#(D - r) = P#(D - r) + h#(r - 1)#D - h#r#D;
    toList P
    )

cumulativeDimensions = method()
cumulativeDimensions RelativeFaceModule := N -> (
    e := N#"e";
    h := quotientDimensions N;
    apply(e + 1, q -> sum(e + 1, D -> h#(max(D - q - 1, -1))#D))
    )

logarithmFreeDimension = method()
logarithmFreeDimension RelativeFaceModule := N -> #(minimalGoodFaces N)

solutionDimension = method()
solutionDimension RelativeFaceModule := N -> sum logarithmicProfile N

koszulDimensions = method()
koszulDimensions RelativeFaceModule := N -> (
    e := N#"e";
    h := supportDimensions(N, -1, e);
    new HashTable from select(apply(keys h, k -> k => h#k), kv -> kv#0#1 <= e)
    )

eulerKoszulRanks = method()
eulerKoszulRanks RelativeFaceModule := N -> (
    e := N#"e";
    k := koszulDimensions N;
    apply(e + 1, p -> sum(select(keys k, x -> x#0 == p), x -> k#x))
    )

imageRankDirect = (N, p, s, t, D) -> (
    checkInterval(N, s, t);
    checkDegrees(p, D);
    if p < 0 or D < 0 or p > D or s < 0 then return 0;
    e := N#"e";
    if e == 0 then return (if p == 0 and D == 0 and #(N#"faces") > 0 then 1 else 0);
    Qs := intervalModule(N, -1, s);
    Qt := intervalModule(N, -1, t);
    f := inducedMap(Qt, Qs);
    a := ambientData N;
    K := koszul a#"theta";
    F := map(K ** Qt, K ** Qs, i -> (K_i) ** f);
    hilbertFunction(D, image HH_p F)
    )

spectralSequenceData = method(Options => {Verify => false})
spectralSequenceData RelativeFaceModule := opts -> N -> (
    e := N#"e";
    c := (p, s, t, D) -> cval(N, p, s, t, D);
    R := new MutableHashTable;
    rv := (p, s, t, D) -> if p < 0 or not R#?(p, s, t, D) then 0 else R#(p, s, t, D);
    for D from 0 to e do for s from -1 to e do for t from s to e do for p from 0 to D do (
        v := c(p, -1, t, D) + c(p - 1, -1, s, D) - c(p, s, t, D) - rv(p - 1, s, t, D);
        if v != 0 then R#(p, s, t, D) = v);
    if opts.Verify then
        for D from 0 to e do for s from -1 to e do for t from s to e do for p from 0 to D do (
            direct := imageRankDirect(N, p, s, t, D);
            if direct != rv(p, s, t, D) then
                error("GKZSeries: internal check failed: R_" | toString p | "(" | toString s | "," | toString t | ";" | toString D | ") = " | toString rv(p, s, t, D) | " by Theorem 8.1 but " | toString direct | " directly"));
    d := new MutableHashTable;
    for D from 0 to e do for p from 0 to D do for a from 0 to e do for b from a + 1 to e do (
        v := rv(p, a, b - 1, D) - rv(p, a - 1, b - 1, D) - rv(p, a, b, D) + rv(p, a - 1, b, D);
        if v < 0 then error "GKZSeries: internal check failed: negative differential rank";
        if v != 0 then d#(p, a, b, D) = v);
    dv := (p, a, b, D) -> if p < 0 or a < 0 or b > e or not d#?(p, a, b, D) then 0 else d#(p, a, b, D);
    E1 := new MutableHashTable;
    for D from 0 to e do for p from 0 to D do for r from 0 to e do (
        v := c(p, r - 1, r, D);
        if v != 0 then E1#(r, p, D) = v);
    pages := {new HashTable from E1};
    for k from 1 to e do (
        prev := last pages;
        nxt := new MutableHashTable;
        for D from 0 to e do for p from 0 to D do for r from 0 to e do (
            v := (if prev#?(r, p, D) then prev#(r, p, D) else 0) - dv(p - 1, r - k, r, D) - dv(p, r, r + k, D);
            if v < 0 then error "GKZSeries: internal check failed: negative page dimension";
            if v != 0 then nxt#(r, p, D) = v);
        pages = append(pages, new HashTable from nxt));
    surv := new MutableHashTable;
    for D from 0 to e do for p from 0 to D do for a from 0 to e do (
        v := c(p, a - 1, a, D) - sum(toList(a + 1..e), b -> dv(p, a, b, D)) - sum(toList(0..a - 1), b -> dv(p - 1, b, a, D));
        if v < 0 then error "GKZSeries: internal check failed: negative survivor count";
        if v != 0 then surv#(p, a, D) = v);
    lastPage := last pages;
    if sort keys lastPage != sort apply(keys surv, k -> (k#1, k#0, k#2)) or any(keys surv, k -> surv#k != lastPage#(k#1, k#0, k#2)) then
        error "GKZSeries: internal check failed: last page differs from the survivors";
    new HashTable from {
        "e" => e,
        "E1" => new HashTable from E1,
        "imageRanks" => new HashTable from R,
        "differentialRanks" => new HashTable from d,
        "pages" => pages,
        "survivors" => new HashTable from surv
        }
    )

fracPart = x -> x - floor x

latticeCoordinates = A -> (
    if all(flatten entries A, x -> abs x < 1024) then return null;
    B := sub(A, QQ);
    C := inverse B_(columnRankProfile mutableMatrix B);
    scale := apply(entries(C * B), r -> lcm apply(r, denominator));
    diagonalMatrix(scale) * C
    )

semigroupCoordinates = G -> (
    cache := G#"cache";
    if cache#?"semigroup coordinates" then return cache#"semigroup coordinates";
    C := latticeCoordinates G#"matrix";
    rows := if C === null then {} else entries C;
    cache#"semigroup coordinates" = if C === null then (v -> v)
        else (v -> apply(rows, r -> lift(sum(#v, i -> r#i * v#i), ZZ)))
    )

laurentMonomial = (T, d, v) -> (
    k := max(0, - min v);
    if k >= 2^30 or any(v, x -> x + k >= 2^30) then error "GKZSeries: resource limit: a Laurent exponent is too large";
    (T_0)^k * product(d, i -> (T_(i + 1))^(v#i + k))
    )

semigroupMember = (G, S, eta) -> (
    if all(eta, x -> x == 0) then return true;
    project := semigroupCoordinates G;
    key := ("semigroup", S);
    data := if G#"cache"#?key then G#"cache"#key else (
        A := G#"matrix";
        d := numRows A;
        n := numColumns A;
        generators := apply(n, j -> flatten entries A_{j}) | apply(S, j -> - flatten entries A_{j});
        m := #generators;
        t := getSymbol "t";
        z := getSymbol "z";
        T := QQ(monoid[t_0..t_d, z_1..z_m, MonomialOrder => {Eliminate(d + 1)}]);
        J := ideal(T_0 * product(d, i -> T_(i + 1)) - 1) + ideal apply(m, j -> T_(d + 1 + j) - laurentMonomial(T, d, project(generators#j)));
        gb J;
        G#"cache"#key = (T, J, d)
        );
    (TT, JJ, dd) := data;
    r := laurentMonomial(TT, dd, project eta) % JJ;
    all(support r, v -> index v > dd)
    )

signedSemigroupMember = (G, gens, b) -> (
    d := numRows G#"matrix";
    if all(b, x -> x == 0) then return true;
    if #gens == 0 then return false;
    project := semigroupCoordinates G;
    key := ("signed semigroup", gens);
    data := if G#"cache"#?key then G#"cache"#key else (
        m := #gens;
        t := getSymbol "t";
        z := getSymbol "z";
        T := QQ(monoid[t_0..t_d, z_1..z_m, MonomialOrder => {Eliminate(d + 1)}]);
        J := ideal(T_0 * product(d, i -> T_(i + 1)) - 1) + ideal apply(m, j -> T_(d + 1 + j) - laurentMonomial(T, d, project(gens#j)));
        gb J;
        G#"cache"#key = (T, J));
    (TT, JJ) := data;
    r := laurentMonomial(TT, d, project b) % JJ;
    all(support r, v -> index v > d)
    )

feasibleSupport = (G, L, I) -> (
    A := G#"matrix";
    d := numRows A;
    col := j -> apply(d, i -> A_(i, j));
    b := apply(d, i -> (L#"eta")#i + sum(I, j -> A_(i, j)));
    gens := apply(L#"V", j -> if member(j, I) then - col j else col j) | flatten apply(L#"U", j -> {col j, - col j});
    signedSemigroupMember(G, gens, b)
    )

invertibleClosure = (U, S, n) -> (
    inv := new MutableList from apply(n, j -> member(j, S));
    changed := true;
    while changed do (
        changed = false;
        scan(U, u -> (
            plus := select(n, j -> u#j > 0);
            minus := select(n, j -> u#j < 0);
            if all(plus, j -> inv#j) and not all(minus, j -> inv#j) then (scan(minus, j -> inv#j = true); changed = true)
            else if all(minus, j -> inv#j) and not all(plus, j -> inv#j) then (scan(plus, j -> inv#j = true); changed = true))));
    all(toList inv, identity)
    )

saturationVariables = (U, n) -> (
    S := toList(0 .. n - 1);
    scan(reverse toList(0 .. n - 1), j -> (
        T := delete(j, S);
        if invertibleClosure(U, T, n) then S = T));
    if not invertibleClosure(U, S, n) then error "GKZSeries internal error: the saturation variables do not make every variable invertible";
    S
    )

productStructure = A -> (
    n := numColumns A;
    cols := apply(n, j -> flatten entries A_{j});
    if n < 4 or #unique cols != n then return null;
    counts := new MutableHashTable;
    scan(n, x -> scan(toList(x + 1 .. n - 1), y -> (
        s := cols#x + cols#y;
        counts#s = (if counts#?s then counts#s else 0) + 1)));
    adjacent := (x, y) -> x != y and counts#(cols#x + cols#y) == 1;
    around := select(toList(1 .. n - 1), y -> adjacent(0, y));
    if #around == 0 then return null;
    rowMates := select(around, y -> y == around#0 or adjacent(around#0, y));
    columnMates := select(around, y -> not member(y, rowMates));
    rowCells := prepend(0, columnMates);
    columnCells := prepend(0, rowMates);
    p := #rowCells;
    q := #columnCells;
    if p < 2 or q < 2 or p * q != n then return null;
    cell := new MutableHashTable;
    scan(p, i -> cell#(i, 0) = rowCells#i);
    scan(q, j -> cell#(0, j) = columnCells#j);
    used := set(rowCells | columnCells);
    ok := true;
    scan(n, y -> if not used#?y then (
        rowHits := select(toList(1 .. p - 1), i -> adjacent(y, rowCells#i));
        columnHits := select(toList(1 .. q - 1), j -> adjacent(y, columnCells#j));
        if #rowHits != 1 or #columnHits != 1 or cell#?(rowHits#0, columnHits#0) then ok = false else cell#(rowHits#0, columnHits#0) = y));
    if not ok or #keys cell != n then return null;
    if not all(p, i -> all(q, j -> cols#(cell#(i, j)) == cols#(cell#(i, 0)) + cols#(cell#(0, j)) - cols#(cell#(0, 0)))) then return null;
    if rank A != p + q - 1 then return null;
    (p, q, apply(p, i -> apply(q, j -> cell#(i, j))))
    )

productGroebner = (P, w, S) -> (
    (p, q, T) := P;
    weightOf := E -> sum(E, e -> w#(T#(e#0)#(e#1)));
    C := new MutableHashTable;
    M := new MutableHashTable;
    C#({}, {}) = 0;
    M#({}, {}) = {};
    monomialOf := E -> (
        if weightOf E >= 2^31 then error "GKZSeries: resource limit: a matching exceeds the monomial weight limit";
        product(E, e -> S_(T#(e#0)#(e#1))));
    out := {};
    for k from 1 to min(p, q) do scan(subsets(p, k), I -> scan(subsets(q, k), J -> (
        i := I#0;
        rest := drop(I, 1);
        choices := apply(J, j -> (w#(T#i#j) + C#(rest, delete(j, J)), j));
        best := min apply(choices, o -> o#0);
        winners := select(choices, o -> o#0 == best);
        if #winners != 1 then gkzUnsupported "the weight is not generic: in_w(I_A) is not a monomial ideal";
        jb := winners#0#1;
        C#(I, J) = best;
        M#(I, J) = prepend((i, jb), M#(rest, delete(jb, J)));
        scan(choices, o -> if o#1 != jb then (
            E := prepend((i, o#1), M#(rest, delete(o#1, J)));
            if all(E, e -> (
                F := delete(e, E);
                weightOf F == C#(delete(e#0, I), delete(e#1, J)))) then out = append(out, monomialOf E - monomialOf M#(I, J)))))));
    out
    )

primitiveWeights = w -> (
    shifted := apply(w, x -> x - min w);
    scale := lcm apply(shifted, denominator);
    wInt := apply(shifted, x -> lift(x * scale, ZZ));
    common := gcd wInt;
    if common > 1 then wInt = apply(wInt, a -> a // common);
    wInt
    )

monomialWeights = (A, w) -> (
    weights := primitiveWeights w;
    if max weights < 2^15 then return weights;
    B := sub(A, QQ);
    cols := columnRankProfile mutableMatrix B;
    cost := matrix(QQ, {apply(cols, j -> w#j)}) * inverse(B_cols) * B;
    reduced := primitiveWeights apply(#w, j -> w#j - cost_(0,j));
    if max reduced < max weights then weights = reduced;
    if max weights >= 2^30 then error "GKZSeries: resource limit: the primitive monomial weights modulo the row space must be smaller than 2^30";
    weights
    )

gkzSystem = method()
gkzPreprocessCore = (Aq, w, n) -> (
    d := rank Aq;
    if d == 0 then gkzInvalid "A has rank zero";
    rows := {};
    scan(numRows Aq, i -> if rank(Aq^(append(rows, i))) == #rows + 1 then rows = append(rows, i));
    A := lift(Aq^rows, ZZ);
    if rank(Aq^rows || matrix{toList(n : 1_QQ)}) != d then gkzUnsupported "A is not homogeneous: (1,...,1) is not in the row space";
    wInt := monomialWeights(A, w);
    x := getSymbol "x";
    S := QQ(monoid[x_0..x_(n - 1), MonomialOrder => {Weights => wInt}]);
    change := latticeCoordinates A;
    reduced := if change === null then A else lift(change * sub(A, QQ), ZZ);
    lattice := gens ker reduced;
    limitMessage := "GKZSeries: resource limit: the monomial weight must be smaller than 2^31";
    weightedComputation := f -> (
        if max wInt < 2^15 then return f();
        try f() else error "GKZSeries: resource limit: the engine failed on the large weighted monomials");
    monomialOf := u -> (
        if sum(n, j -> wInt#j * max(u#j, 0)) >= 2^31 then error limitMessage;
        product(n, j -> (S_j)^(max(u#j, 0))));
    binomial := u -> monomialOf u - monomialOf(-u);
    productData := productStructure A;
    fromProduct := if productData === null then null else productGroebner(productData, wInt, S);
    productGens := if fromProduct =!= null then matrix{fromProduct};
    if fromProduct =!= null then forceGB productGens;
    IA := if fromProduct =!= null then ideal productGens else if numColumns lattice == 0 then ideal(0_S) else (
        latticeVectors := apply(numColumns lattice, k -> flatten entries lattice_{k});
        I := ideal apply(latticeVectors, binomial);
        varsToInvert := saturationVariables(latticeVectors, n);
        if sum(varsToInvert, j -> wInt#j) >= 2^31 then error limitMessage;
        f := product(varsToInvert, j -> S_j);
        weightedComputation(() -> saturate(I, f)));
    GB := if fromProduct =!= null then fromProduct else weightedComputation(() -> flatten entries gens gb IA);
    scan(GB, g -> if #(terms leadTerm(1, g)) != 1 then gkzUnsupported "the weight is not generic: in_w(I_A) is not a monomial ideal");
    inw := if #GB == 0 then monomialIdeal(0_S) else monomialIdeal apply(GB, g -> leadMonomial g);
    facets := if numColumns lattice == 0 then {toList(0..n - 1)} else apply(independentSets inw, m -> sort apply(support m, index));
    if any(facets, F -> #F != d) then error "GKZSeries internal error: a maximal face of rad(in_w(I_A)) does not have d elements";
    facets = sortFaces(facets, n);
    (DA, PA, QA) := smithNormalForm reduced;
    snfColumns := select(n, j -> DA_{j} != 0);
    if #snfColumns != d then error "GKZSeries internal error: the Smith normal form of A does not have d nonzero columns";
    T := QA_snfColumns;
    g := if change === null then product(snfColumns, j -> abs sum flatten entries DA_{j}) else abs det(A * T);
    volume := if numColumns lattice == 0 then abs(det sub(A, QQ)) / g else degree(S / IA);
    if volume != sum(facets, F -> abs det A_F) // g then error "GKZSeries internal error: degree(S/I_A) differs from the sum over the triangulation";
    AQ := sub(A, QQ);
    Binv := inverse sub(A * T, QQ);
    residues := new HashTable from apply(facets, sigma -> (
            As := AQ_sigma;
            inv := inverse As;
            C := lift(Binv * As, ZZ);
            (DC, PC, QC) := smithNormalForm C;
            PCinv := lift(inverse sub(PC, QQ), ZZ);
            boxes := {{}};
            scan(d, i -> boxes = flatten apply(boxes, k -> apply(abs DC_(i, i), a -> append(k, a))));
            reps := apply(boxes, k -> (
                u := T * PCinv * transpose matrix{k};
                {flatten entries(A * u), flatten entries u}));
            if #reps * g != abs det A_sigma then error "GKZSeries internal error: wrong number of residue classes";
            if #unique apply(reps, ru -> apply(flatten entries(inv * transpose matrix{apply(ru#0, a -> a_QQ)}), fracPart)) != #reps then error "GKZSeries internal error: repeated residue classes";
            sigma => {reps, inv}));
    gkzBuildCounts#"triangulation" = gkzBuildCounts#"triangulation" + 1;
    gkzBuildCounts#"groebner" = gkzBuildCounts#"groebner" + 1;
    new GKZPreprocessing from {
        "inputMatrix" => Aq, "weight" => w, "matrix" => A, "rows" => rows, "rank" => d,
        "initialIdeal" => inw, "toricIdeal" => IA, "facets" => facets, "volume" => lift(volume, ZZ),
        "latticeIndex" => g, "residues" => residues, "product" => productData
        }
    )

gkzFromPreprocessing = (P, b) -> (
    Aq := P#"inputMatrix";
    A := P#"matrix";
    rows := P#"rows";
    d := P#"rank";
    n := numColumns A;
    facets := P#"facets";
    g := P#"latticeIndex";
    consistent := rank(Aq | transpose matrix{b}) == d;
    br := b_rows;
    G := new GKZSystem from {
        "matrix" => A,
        "inputMatrix" => Aq,
        "inputBeta" => b,
        "beta" => br,
        "weight" => P#"weight",
        "rows" => rows,
        "consistent" => consistent,
        "initialIdeal" => P#"initialIdeal",
        "toricIdeal" => P#"toricIdeal",
        "facets" => facets,
        "volume" => P#"volume",
        "cache" => new MutableHashTable
        };
    if P#"product" =!= null then G#"cache"#"product" = P#"product";
    lattices := {};
    G#"indices" = apply(facets, F -> {F, lift(abs det A_F // g, ZZ)});
    if consistent then (
        found := new MutableHashTable;
        classCount := new MutableHashTable;
        AQ := sub(A, QQ);
        scan(facets, sigma -> (
            (reps, inv) := toSequence P#"residues"#sigma;
            classCount#sigma = #reps;
            scan(reps, ru -> (
                c := flatten entries(inv * transpose matrix{apply(d, i -> br#i - ru#0#i)});
                lambda := apply(n, j -> (ru#1#j)_QQ + (if member(j, sigma) then c#(position(sigma, k -> k == j)) else 0));
                label := apply(lambda, fracPart);
                if found#?label then found#label = {found#label#0, found#label#1 + 1, append(found#label#2, sigma)} else found#label = {lambda, 1, {sigma}}))));
        G#"indices" = apply(facets, F -> {F, classCount#F});
        if sum(values found, v -> v#1) != G#"volume" then error "GKZSeries internal error: the lattices do not account for the volume";
        lattices = apply(sort keys found, label -> (
            (lambda, count, given) := toSequence found#label;
            U := select(n, j -> denominator lambda#j != 1);
            V := select(n, j -> denominator lambda#j == 1);
            if count != #select(facets, F -> isSubset(U, F)) then error "GKZSeries internal error: simplex count";
            eta := apply(d, i -> br#i - sum(U, j -> AQ_(i, j) * lambda#j));
            if any(eta, a -> denominator a != 1) then error "GKZSeries internal error: eta is not integral";
            eta = apply(eta, a -> lift(a, ZZ));
            link := unique apply(flatten apply(select(facets, F -> isSubset(U, F)), F -> subsets toList(set F - set U)), sort);
            good := sortFaces(select(link, F -> semigroupMember(G, sort(F | U), eta)), n);
            pos := new HashTable from apply(#V, k -> V#k => k);
            projected := if #U == 0 then AQ_V else (transpose gens ker transpose AQ_U) * AQ_V;
            rowsList := apply(numRows projected, i -> apply(numColumns projected, j -> projected_(i, j)));
            N := relativeFaceModule(rowsList, apply(good, F -> apply(F, v -> pos#v)), NVertices => #V);
            new ExponentLattice from {
                "label" => label, "lambda" => lambda, "U" => U, "V" => V, "eta" => eta,
                "simplexCount" => count, "goodFaces" => good, "module" => N,
                "simplices" => apply(sort given, F -> {F, classCount#F})
                }));
        );
    G#"lattices" = lattices;
    G
    )

gkzSystem(List, List, List) := (A0, beta0, w0) -> (
    if #A0 == 0 then gkzInvalid "A has no rows";
    widths := unique apply(A0, r -> #r);
    if #widths != 1 then gkzInvalid "rows of A have different lengths";
    n := widths#0;
    if n == 0 then gkzInvalid "A has no columns";
    Aq := matrix(QQ, apply(A0, r -> apply(r, parseRational)));
    if any(flatten entries Aq, x -> denominator x != 1) then gkzInvalid "A must be an integer matrix";
    b := apply(beta0, parseRational);
    w := apply(w0, parseRational);
    if #b != #A0 then gkzInvalid("beta has length " | toString(#b) | " but A has " | toString(#A0) | " rows");
    if #w != n then gkzInvalid("w has length " | toString(#w) | " but A has " | toString n | " columns");
    gkzFromPreprocessing(gkzPreprocessCore(Aq, w, n), b)
    )

gkzPreprocess = method()
gkzPreprocess(List, List) := (A0, w0) -> (
    if #A0 == 0 then gkzInvalid "A has no rows";
    widths := unique apply(A0, r -> #r);
    if #widths != 1 then gkzInvalid "rows of A have different lengths";
    n := widths#0;
    if n == 0 then gkzInvalid "A has no columns";
    Aq := matrix(QQ, apply(A0, r -> apply(r, parseRational)));
    if any(flatten entries Aq, x -> denominator x != 1) then gkzInvalid "A must be an integer matrix";
    w := apply(w0, parseRational);
    if #w != n then gkzInvalid("w has length " | toString(#w) | " but A has " | toString n | " columns");
    gkzPreprocessCore(Aq, w, n)
    )

gkzSystem(GKZPreprocessing, List) := (P, beta0) -> (
    b := apply(beta0, parseRational);
    if #b != numRows P#"inputMatrix" then gkzInvalid("beta has length " | toString(#b) | " but A has " | toString(numRows P#"inputMatrix") | " rows");
    gkzFromPreprocessing(P, b)
    )

systemRank = method()
systemRank GKZSystem := G -> #(G#"rows")

isConsistent = method()
isConsistent GKZSystem := G -> G#"consistent"

triangulation = method()
triangulation GKZSystem := G -> G#"facets"

normalizedVolume = method()
normalizedVolume GKZSystem := G -> G#"volume"

simplexIndices = method()
simplexIndices GKZSystem := G -> G#"indices"

exponentLattices = method()
exponentLattices GKZSystem := G -> G#"lattices"

relativeFaceModules = method()
relativeFaceModules GKZSystem := G -> apply(G#"lattices", L -> L#"module")

initialIdeal = method()
initialIdeal GKZSystem := G -> G#"initialIdeal"

toricIdeal = method()
toricIdeal GKZSystem := G -> G#"toricIdeal"

padSum = (len, lists) -> apply(len, k -> sum(lists, l -> if k < #l then l#k else 0))

logarithmicProfile GKZSystem := G -> padSum(systemRank G + 1, apply(G#"lattices", L -> logarithmicProfile L#"module"))

eulerKoszulRanks GKZSystem := G -> padSum(systemRank G + 1, apply(G#"lattices", L -> eulerKoszulRanks L#"module"))

gkzRank = method()
gkzRank GKZSystem := G -> sum logarithmicProfile G

rankJump = method()
rankJump GKZSystem := G -> (
    if not G#"consistent" then return 0;
    jump := gkzRank G - G#"volume";
    if jump < 0 then error "GKZSeries: internal check failed: the holonomic rank is below the normalized volume";
    jump
    )

logarithmFreeDimension GKZSystem := G -> sum(G#"lattices", L -> logarithmFreeDimension L#"module")

SeriesBasisElement = new Type of HashTable

primitiveVector = v -> (
    sc := lcm apply(v, x -> denominator x);
    z := apply(v, x -> lift(x * sc, ZZ));
    g := gcd apply(z, abs);
    apply(z, x -> x // g)
    )

kernelLattice = G -> (
    if not G#"cache"#?"kernel" then G#"cache"#"kernel" = gens ker G#"matrix";
    G#"cache"#"kernel"
    )

stratumRows = (lambda, K, V, I) -> apply(V, j ->
    if member(j, I) then {apply(numColumns K, i -> (K_(j, i))_QQ), -1 - lambda#j}
    else {apply(numColumns K, i -> -(K_(j, i))_QQ), lambda#j})

stratumPolyhedron = rowsH -> polyhedronFromHData(matrix(QQ, apply(rowsH, first)), matrix(QQ, apply(rowsH, r -> {r#1})))

integerPointsOnLine = rowsH -> (
    lo := null;
    hi := null;
    for r in rowsH do (
        a := r#0#0;
        b := r#1;
        if a > 0 then (if hi === null or b / a < hi then hi = b / a)
        else if a < 0 then (if lo === null or b / a > lo then lo = b / a)
        else if b < 0 then return {});
    if lo === null or hi === null then error "GKZSeries internal error: a truncated stratum is unbounded";
    apply(toList((ceiling lo) .. (floor hi)), x -> {x})
    )

integerPointsBySlices = rowsH -> (
    if #(first rowsH#0) == 1 then return integerPointsOnLine rowsH;
    P := stratumPolyhedron rowsH;
    if isEmpty P then return {};
    if numColumns rays P > 0 or numColumns linealitySpace P > 0 then error "GKZSeries internal error: a truncated stratum is unbounded";
    firstCoordinates := flatten entries (vertices P)^{0};
    xs := toList((ceiling min firstCoordinates) .. (floor max firstCoordinates));
    flatten apply(xs, x -> apply(integerPointsBySlices apply(rowsH, r -> {drop(r#0, 1), r#1 - (r#0#0) * x}), c -> prepend(x, c)))
    )

pointsInRegion = (lambda, K, rowsH) -> (
    m := numColumns K;
    n := #lambda;
    if m == 0 then return (if all(rowsH, r -> r#1 >= 0) then {lambda} else {});
    apply(integerPointsBySlices rowsH, cc -> apply(n, j -> lambda#j + sum(m, i -> K_(j, i) * cc#i)))
    )

stratumPoints = (lambda, K, V, I, wk, bound) ->
    pointsInRegion(lambda, K, append(stratumRows(lambda, K, V, I), {wk, bound}))

stratumBound = (lambda, K, V, I, wk) -> (
    m := numColumns K;
    rowsH := stratumRows(lambda, K, V, I);
    if m == 0 then return (if all(rowsH, r -> r#1 >= 0) then {0_QQ, 0_QQ} else null);
    P := stratumPolyhedron rowsH;
    if isEmpty P then return null;
    if numColumns linealitySpace P > 0 then error "GKZSeries internal error: a stratum contains a line";
    vs := vertices P;
    rs := rays P;
    vertexWeights := apply(numColumns vs, k -> sum(m, i -> wk#i * vs_(i, k)));
    top := max vertexWeights;
    {min vertexWeights, top + sum(numColumns rs, k -> (
        r := primitiveVector flatten entries rs_{k};
        val := sum(m, i -> wk#i * r#i);
        if val <= 0 then error "GKZSeries internal error: a stratum of a good face is unbounded below in the weight";
        val))}
    )

weightStep = wk -> (
    nz := select(wk, x -> x != 0);
    if #nz == 0 then 0_QQ else abs(gcd apply(nz, x -> numerator x)) / lcm apply(nz, x -> denominator x)
    )

weightOf = (w, v) -> sum(#w, j -> w#j * v#j)

lowestPoints = (G, lambda, V, I) -> (
    K := kernelLattice G;
    w := G#"weight";
    m := numColumns K;
    wk := apply(m, i -> sum(#w, j -> w#j * K_(j, i)));
    bounds := stratumBound(lambda, K, V, I, wk);
    if bounds === null then return null;
    top := bounds#1;
    increment := weightStep wk;
    b := if increment == 0 then top else min(bounds#0, top);
    pts := stratumPoints(lambda, K, V, I, wk, b);
    while #pts == 0 and b < top do (
        b = min(top, b + increment);
        increment = 2 * increment;
        pts = stratumPoints(lambda, K, V, I, wk, b));
    if #pts == 0 then return null;
    best := min apply(pts, p -> weightOf(w, p));
    {best, sort select(pts, p -> weightOf(w, p) == best)}
    )

boundedVectors = (c, bound) -> (
    if #c == 0 then return {{}};
    flatten apply(toList(0 .. floor(bound / c#0)), t -> apply(boundedVectors(drop(c, 1), bound - t * c#0), r -> prepend(t, r)))
    )

flowMate = k -> if even k then k + 1 else k - 1

flowNegativeCycle = (nodeCount, arcTail, arcHead, arcCap, arcCost) -> (
    dd := new MutableList from (nodeCount : 0_QQ);
    pred := new MutableList from (nodeCount : -1);
    lastNode := -1;
    scan(nodeCount, r -> (
        lastNode = -1;
        scan(#arcTail, k -> if arcCap#k > 0 and dd#(arcTail#k) + arcCost#k < dd#(arcHead#k) then (
            dd#(arcHead#k) = dd#(arcTail#k) + arcCost#k;
            pred#(arcHead#k) = k;
            lastNode = arcHead#k))));
    if lastNode < 0 then return (null, toList dd);
    u := lastNode;
    scan(nodeCount, r -> u = arcTail#(pred#u));
    loopArcs := {};
    v := u;
    while true do (
        k := pred#v;
        loopArcs = prepend(k, loopArcs);
        v = arcTail#k;
        if v == u then break);
    (loopArcs, toList dd)
    )

flowSpanningSolutions = (nodeCount, zeroArcs, arcTail, arcHead, supply, bound) -> (
    root := new MutableList from apply(nodeCount, u -> u);
    findRoot := u -> (r := u; while root#r != r do r = root#r; r);
    treeArcs := {};
    freeArcs := {};
    scan(zeroArcs, k -> (
        a := findRoot arcTail#k;
        b := findRoot arcHead#k;
        if a == b then freeArcs = append(freeArcs, k) else (root#a = b; treeArcs = append(treeArcs, k))));
    choices := {{}};
    scan(freeArcs, k -> choices = flatten apply(choices, c -> apply(bound + 1, x -> append(c, x))));
    solutions := {};
    scan(choices, c -> (
        flowOf := new MutableHashTable from apply(#freeArcs, t -> freeArcs#t => c#t);
        balance := new MutableList from supply;
        scan(#freeArcs, t -> (
            balance#(arcTail#(freeArcs#t)) = balance#(arcTail#(freeArcs#t)) - c#t;
            balance#(arcHead#(freeArcs#t)) = balance#(arcHead#(freeArcs#t)) + c#t));
        remaining := new MutableHashTable from apply(treeArcs, k -> k => true);
        valency := new MutableList from (nodeCount : 0);
        scan(treeArcs, k -> (valency#(arcTail#k) = valency#(arcTail#k) + 1; valency#(arcHead#k) = valency#(arcHead#k) + 1));
        ok := true;
        while #keys remaining > 0 and ok do (
            leafArc := null;
            for k in sort keys remaining do if leafArc === null and (valency#(arcTail#k) == 1 or valency#(arcHead#k) == 1) then leafArc = k;
            if leafArc === null then error "GKZSeries internal error: a spanning forest has no leaf";
            u := if valency#(arcTail#leafArc) == 1 then arcTail#leafArc else arcHead#leafArc;
            x := if u == arcTail#leafArc then balance#u else - balance#u;
            if x < 0 then ok = false else (
                flowOf#leafArc = x;
                balance#(arcTail#leafArc) = balance#(arcTail#leafArc) - x;
                balance#(arcHead#leafArc) = balance#(arcHead#leafArc) + x;
                valency#(arcTail#leafArc) = valency#(arcTail#leafArc) - 1;
                valency#(arcHead#leafArc) = valency#(arcHead#leafArc) - 1;
                remove(remaining, leafArc)));
        if ok and all(nodeCount, u -> balance#u == 0) then solutions = append(solutions, sort pairs flowOf)));
    solutions
    )

productFlowPoints = (prodData, lambda, I, w) -> (
    (p, q, tab) := prodData;
    n := p * q;
    if any(lambda, x -> denominator x != 1) then error "GKZSeries internal error: the flow of a stratum needs an integral base point";
    neg := set I;
    src := p + q;
    snk := p + q + 1;
    nodeCount := p + q + 2;
    supply := new MutableList from ((p + q) : 0);
    arcTail := new MutableList;
    arcHead := new MutableList;
    arcCap := new MutableList;
    arcCost := new MutableList;
    addArc := (u, v, c, s) -> (
        k := #arcTail;
        arcTail#k = u; arcHead#k = v; arcCap#k = c; arcCost#k = s;
        arcTail#(k + 1) = v; arcHead#(k + 1) = u; arcCap#(k + 1) = 0; arcCost#(k + 1) = - s;
        k);
    arcOf := new MutableHashTable;
    scan(p, i -> scan(q, j -> (
        x := tab#i#j;
        l := lift(lambda#x, ZZ);
        supply#i = supply#i + l;
        supply#(p + j) = supply#(p + j) - l;
        if neg#?x then (
            supply#i = supply#i + 1;
            supply#(p + j) = supply#(p + j) - 1;
            arcOf#x = addArc(p + j, i, -1, - w#x))
        else arcOf#x = addArc(i, p + j, -1, w#x))));
    total := sum(p + q, u -> max(supply#u, 0));
    scan(2 * n, k -> if even k then arcCap#k = total + 1);
    scan(p + q, u -> (
        if supply#u > 0 then addArc(src, u, supply#u, 0_QQ);
        if supply#u < 0 then addArc(u, snk, - supply#u, 0_QQ)));
    sent := 0;
    while sent < total do (
        seen := new MutableHashTable from {src => -1};
        queue := {src};
        while #queue > 0 and not seen#?snk do (
            u := first queue;
            queue = drop(queue, 1);
            scan(#arcTail, k -> if arcTail#k == u and arcCap#k > 0 and not seen#?(arcHead#k) then (
                seen#(arcHead#k) = k;
                queue = append(queue, arcHead#k))));
        if not seen#?snk then return null;
        route := {};
        v := snk;
        while v != src do (route = append(route, seen#v); v = arcTail#(seen#v));
        delta := min apply(route, k -> arcCap#k);
        scan(route, k -> (arcCap#k = arcCap#k - delta; arcCap#(flowMate k) = arcCap#(flowMate k) + delta));
        sent = sent + delta);
    potential := null;
    while true do (
        (loopArcs, dd) := flowNegativeCycle(nodeCount, arcTail, arcHead, arcCap, arcCost);
        if loopArcs === null then (potential = dd; break);
        amount := min apply(loopArcs, k -> arcCap#k);
        if amount > total then error "GKZSeries internal error: a stratum of a good face is unbounded below in the weight";
        scan(loopArcs, k -> (arcCap#k = arcCap#k - amount; arcCap#(flowMate k) = arcCap#(flowMate k) + amount)));
    reducedCost := k -> arcCost#k + potential#(arcTail#k) - potential#(arcHead#k);
    if any(#arcTail, k -> arcCap#k > 0 and reducedCost k < 0) then error "GKZSeries internal error: the flow of a stratum is not optimal";
    zeroArcs := select(apply(n, x -> arcOf#x), k -> reducedCost k == 0);
    indegree := new MutableList from ((p + q) : 0);
    scan(zeroArcs, k -> indegree#(arcHead#k) = indegree#(arcHead#k) + 1);
    ready := select(p + q, u -> indegree#u == 0);
    visited := 0;
    while #ready > 0 do (
        node := first ready;
        ready = drop(ready, 1);
        visited = visited + 1;
        scan(zeroArcs, k -> if arcTail#k == node then (
            indegree#(arcHead#k) = indegree#(arcHead#k) - 1;
            if indegree#(arcHead#k) == 0 then ready = append(ready, arcHead#k))));
    if visited != p + q then error "GKZSeries internal error: the minimal points of a stratum are not finite";
    optimal := sort apply(zeroArcs, k -> (k, arcCap#(k + 1)));
    solutions := flowSpanningSolutions(p + q, zeroArcs, arcTail, arcHead, toList supply, total);
    if not member(optimal, solutions) then error "GKZSeries internal error: the optimal flow is not among the enumerated flows";
    pts := apply(solutions, sol -> (
        fl := new HashTable from sol;
        apply(n, x -> (
        f := if fl#?(arcOf#x) then fl#(arcOf#x) else 0;
        if neg#?x then (-1 - f)_QQ else f_QQ))));
    weights := apply(pts, v -> sum(n, j -> w#j * v#j));
    if #unique weights != 1 then error "GKZSeries internal error: two optimal flows have different weights";
    {first weights, sort pts}
    )

simplexLowestPoints = G -> (
    if G#"cache"#?"simplexLowest" then return G#"cache"#"simplexLowest";
    A := G#"matrix";
    AQ := sub(A, QQ);
    br := G#"beta";
    w := G#"weight";
    n := numColumns A;
    d := numRows A;
    assigned := new MutableHashTable;
    flowed := new MutableHashTable;
    prodData := if G#"cache"#?"product" then G#"cache"#"product" else null;
    scan(#(G#"lattices"), li -> (
        L := G#"lattices"#li;
        if prodData =!= null and #(L#"U") == 0 then scan(L#"goodFaces", I -> (
            r := productFlowPoints(prodData, L#"lambda", I, w);
            if r =!= null then flowed#(li, I) = r))
        else scan(L#"goodFaces", I -> if feasibleSupport(G, L, I) then (
            sigma := first select(G#"facets", F -> isSubset(L#"U" | I, F));
            assigned#sigma = append(if assigned#?sigma then assigned#sigma else {}, (L#"label", I, li))))));
    result := new MutableHashTable;
    scan(keys flowed, k -> result#k = flowed#k);
    scan(sort keys assigned, sigma -> (
        R := select(n, j -> not member(j, sigma));
        inv := inverse AQ_sigma;
        ps := matrix{apply(sigma, j -> w#j)} * inv;
        c := apply(R, j -> w#j - (ps * AQ_{j})_(0, 0));
        if any(c, x -> x <= 0) then error "GKZSeries internal error: a maximal simplex of the triangulation is not on the lower hull";
        wanted := new HashTable from apply(assigned#sigma, t -> (t#0, t#1) => t#2);
        base := flatten entries(inv * transpose matrix{br});
        moves := apply(R, j -> flatten entries(inv * AQ_{j}));
        slot := new HashTable from join(apply(#sigma, k -> sigma#k => (0, k)), apply(#R, k -> R#k => (1, k)));
        point := y -> (
            vs := if #R == 0 then base else base - sum(#R, k -> y#k * moves#k);
            apply(n, j -> (e := slot#j; if e#0 == 0 then vs#(e#1) else (y#(e#1))_QQ)));
        bound := 0_QQ;
        growth := if #c == 0 then 0_QQ else min c;
        found := new MutableHashTable;
        while #keys found < #keys wanted do (
            found = new MutableHashTable;
            scan(boundedVectors(c, bound), y -> (
                v := point y;
                key := (apply(v, fracPart), select(n, j -> denominator v#j == 1 and v#j < 0));
                if wanted#?key then (
                    wt := weightOf(w, v);
                    if not found#?key or wt < found#key#0 then found#key = {wt, {v}}
                    else if wt == found#key#0 then found#key = {wt, append(found#key#1, v)})));
            if #keys found < #keys wanted then (
                if growth == 0 then error "GKZSeries internal error: no point was found in the stratum of a feasible support";
                bound = 2 * bound + growth));
        scan(keys found, key -> result#(wanted#key, key#1) = {found#key#0, sort found#key#1})));
    G#"cache"#"simplexLowest" = new HashTable from result
    )

monomialSupport = (V, a) -> select(#V, k -> a#k > 0)

orderedGoodMonomials = (N, D) -> (
    key := ("ordered monomials", D);
    if N#"cache"#?key then return N#"cache"#key;
    a := ambientData N;
    R := a#"ring";
    nv := N#"n";
    out := if #(N#"faces") == 0 then {}
    else if nv == 0 then (if D == 0 then {{0, {}, 1_R}} else {})
    else (
        mons := select(flatten entries lift(basis(D, R / a#"IK"), R), mm -> N#"faceSet"#?(monomialSupport(toList(0..nv - 1), first exponents mm)));
        sort apply(mons, mm -> (
            ex := first exponents mm;
            {N#"birth"#(monomialSupport(toList(0..nv - 1), ex)), ex, mm})));
    N#"cache"#key = out;
    out
    )

moduleIdealsOf = N -> (
    if N#"cache"#?"module ideals" then return N#"cache"#"module ideals";
    a := ambientData N;
    IK := a#"IK";
    JE := (a#"J")(N#"e");
    R := a#"ring";
    Q := IK + ideal(flatten apply(N#"e", i -> apply(flatten entries gens JE, g -> (a#"theta")_(0, i) * g)) | {0_R});
    N#"cache"#"module ideals" = (Q, JE, IK);
    N#"cache"#"module ideals"
    )

moduleIdeals = (G, li) -> moduleIdealsOf((G#"lattices"#li)#"module")

degreeModuleData = (N, Q, JE, IK, D) -> (
    a := ambientData N;
    R := a#"ring";
    nv := N#"n";
    if nv == 0 and #(N#"faces") == 0 then
        return new HashTable from {"monomials" => {}, "chosen" => {}, "nf" => (f -> {}), "matrix" => null, "std" => {}, "dual" => new HashTable};
    if nv == 0 then (
        one := {0, {}, 1_R};
        return new HashTable from {"monomials" => {one}, "chosen" => {one}, "nf" => (f -> {lift(f, QQ)}), "matrix" => matrix{{1_QQ}}, "std" => {1_R}, "dual" => new HashTable from {{} => {1_QQ}}});
    mons := orderedGoodMonomials(N, D);
    std := flatten entries lift(basis(D, R / Q), R);
    nf := f -> (g := f % Q; apply(std, s0 -> coefficient(s0, g)));
    chosen := {};
    vecs := {};
    scan(mons, t -> (
        v := nf t#2;
        if #std > 0 and rank matrix(QQ, append(vecs, v)) > #vecs then (
            vecs = append(vecs, v);
            chosen = append(chosen, t))));
    expected := hilbertFunction(D, R / Q) - hilbertFunction(D, R / (JE + IK));
    if #chosen != expected then error "GKZSeries internal error: the chosen monomials do not form a basis of M";
    C := if #chosen == 0 then null else transpose matrix(QQ, vecs);
    dualValues := if C === null then new HashTable else (
        X := solve(C, transpose matrix(QQ, apply(mons, t -> nf t#2)));
        if C * X != transpose matrix(QQ, apply(mons, t -> nf t#2)) then error "GKZSeries internal error: a good monomial is outside the span of the chosen basis";
        new HashTable from apply(#mons, i -> mons#i#1 => flatten entries X_{i}));
    new HashTable from {"monomials" => mons, "chosen" => chosen, "nf" => nf, "matrix" => C, "std" => std, "dual" => dualValues}
    )

minimalGoodList = N -> (
    if not N#"cache"#?"minimal good" then N#"cache"#"minimal good" = minimalGoodFaces N;
    N#"cache"#"minimal good"
    )

birthFaceOf = (N, supp) -> (
    key := ("birth face", supp);
    if not N#"cache"#?key then (
        r := N#"birth"#supp;
        N#"cache"#key = first select(minimalGoodList N, F -> #F == r and isSubset(F, supp)));
    N#"cache"#key
    )

indicatorOf = (nv, F) -> (
    out := new MutableList from toList(nv : 0);
    scan(F, v -> out#v = 1);
    toList out
    )

nonzeroCount = X -> #select(flatten entries X, y -> y != 0)

degreePresentation = N -> (
    if N#"cache"#?"presentation" then return N#"cache"#"presentation";
    a := ambientData N;
    R := a#"ring";
    x := gens R;
    e := N#"e";
    gensF := minimalGoodList N;
    k := #gensF;
    mono := F -> 1_R * product(F, v -> x#v);
    Fm := R^(apply(gensF, F -> - #F));
    columns := new MutableList;
    addColumn := (deg, entriesOf) -> columns#(#columns) = {deg, apply(k, p -> if entriesOf#?p then entriesOf#p else 0_R)};
    scan(k, p -> scan(toList(p + 1 .. k - 1), q -> (
        F := gensF#p;
        F' := gensF#q;
        addColumn(#(unique(F | F')), new HashTable from {p => mono(sort toList(set F' - set F)), q => - mono(sort toList(set F - set F'))}))));
    scan(k, p -> scan(a#"minimalNonfaces", H -> (
        F := gensF#p;
        addColumn(#(unique(F | H)), new HashTable from {p => mono(sort toList(set H - set F))}))));
    scan(k, p -> scan(e, i -> addColumn(#(gensF#p) + 1, new HashTable from {p => (a#"theta")_(0, i)})));
    cols := toList columns;
    P := if #cols == 0 then map(Fm, R^0, 0) else map(Fm, R^(apply(cols, c -> - c#0)), transpose apply(cols, c -> c#1));
    out := new HashTable from {"free" => Fm, "relations" => P, "module" => coker P, "relationDegrees" => apply(cols, first)};
    N#"cache"#"presentation" = out;
    out
    )

presentationCoordinates = (pres, D, X) -> (
    B := basis(D, pres#"module");
    Be := entries B;
    h := numColumns B;
    c := numColumns X;
    if h == 0 then return map(QQ^0, QQ^c, 0);
    Xr := X % pres#"relations";
    blocks := flatten apply(numRows X, p -> (
        idx := select(h, j -> Be#p#j != 0);
        if #idx == 0 then {} else (
            (mm, cc) := coefficients(Xr^{p}, Monomials => matrix{apply(idx, j -> Be#p#j)});
            {lift(cc, QQ)})));
    C := fold((u, v) -> u || v, blocks);
    if numRows C != h then error "GKZSeries internal error: the coordinates in the module presentation have the wrong size";
    C
    )

emptyDegree = (nv, hprev, stats) -> new HashTable from {"dim" => 0, "chosen" => {}, "generators" => new HashTable,
    "T" => new HashTable from apply(nv, j -> j => map(QQ^0, QQ^hprev, 0)), "stats" => stats}

buildDegree = (N, D, prev) -> (
    a := ambientData N;
    R := a#"ring";
    x := gens R;
    nv := N#"n";
    gensF := minimalGoodList N;
    hprev := #prev;
    raw := 0;
    pairIndex := new MutableHashTable;
    seen := new MutableHashTable;
    scan(hprev, kk -> scan(nv, j -> (
        raw = raw + 1;
        ex := replace(j, prev#kk#1#j + 1, prev#kk#1);
        supp := select(nv, v -> ex#v > 0);
        if N#"faceSet"#?supp then (
            pairIndex#(j, kk) = ex;
            seen#ex = supp))));
    here := select(gensF, F -> #F == D);
    scan(here, F -> (raw = raw + 1; seen#(indicatorOf(nv, F)) = F));
    cands := sort apply(keys seen, ex -> {N#"birth"#(seen#ex), ex, 1_R * product(nv, v -> x#v ^ (ex#v))});
    goodRaw := #(keys pairIndex) + #here;
    if #cands == 0 then return emptyDegree(nv, hprev, new HashTable from {"raw" => raw, "goodRaw" => goodRaw, "candidates" => 0, "relations" => 0, "nonzeros" => 0, "coordinateNonzeros" => 0});
    pres := degreePresentation N;
    nrel := #select(pres#"relationDegrees", d -> d == D);
    gpos := new HashTable from apply(#gensF, p -> gensF#p => p);
    vecEntries := apply(cands, c -> (
        F := birthFaceOf(N, seen#(c#1));
        m := 1_R * product(nv, v -> x#v ^ (c#1#v - (if member(v, F) then 1 else 0)));
        apply(#gensF, p -> if p == gpos#F then m else 0_R)));
    X := map(pres#"free", R^(toList(#cands : - D)), transpose vecEntries);
    C := presentationCoordinates(pres, D, X);
    h := numRows C;
    if h != hilbertFunction(D, pres#"module") then error "GKZSeries internal error: the coordinates do not match the Hilbert function of the presentation";
    prof := if h == 0 then {} else columnRankProfile mutableMatrix C;
    if #prof != h then error "GKZSeries internal error: the candidates do not span the degree part of M";
    Xc := if h == 0 then map(QQ^0, QQ^(#cands), 0) else (inverse(C_prof)) * C;
    colOf := new HashTable from apply(#cands, i -> cands#i#1 => i);
    Xz := Xc | map(QQ^h, QQ^1, 0);
    Ts := new HashTable from apply(nv, j -> j => (
        if hprev == 0 then map(QQ^h, QQ^0, 0)
        else Xz_(apply(hprev, kk -> if pairIndex#?(j, kk) then colOf#(pairIndex#(j, kk)) else #cands))));
    gensHere := new HashTable from apply(here, F -> F => Xc_{colOf#(indicatorOf(nv, F))});
    new HashTable from {"dim" => h, "chosen" => apply(prof, i -> cands#i), "generators" => gensHere, "T" => Ts,
        "stats" => new HashTable from {"raw" => raw, "goodRaw" => goodRaw, "candidates" => #cands, "relations" => nrel,
            "nonzeros" => nonzeroCount Xc, "coordinateNonzeros" => nonzeroCount C}}
    )

coordinatesWith = (db, N, D, tms, k) -> (
    if D < 0 or D >= #db then return map(QQ^k, QQ^0, 0);
    h := db#D#"dim";
    out := map(QQ^k, QQ^h, 0);
    if h == 0 then return out;
    nv := N#"n";
    groups := new MutableHashTable;
    scan(tms, t -> (
        ex := t#0;
        c := t#1;
        if c == 0 then return;
        supp := select(nv, i -> ex#i > 0);
        if not N#"faceSet"#?supp then return;
        F := birthFaceOf(N, supp);
        if #F == D and all(F, v -> ex#v == 1) then out = out + c * transpose(db#D#"generators"#F)
        else (
            j := first select(nv, i -> ex#i >= 2 or (ex#i == 1 and not member(i, F)));
            ex1 := replace(j, ex#j - 1, ex);
            if not groups#?j then groups#j = new MutableHashTable;
            g := groups#j;
            g#ex1 = if g#?ex1 then g#ex1 + c else c)));
    scan(keys groups, j -> out = out + coordinatesWith(db, N, D - 1, pairs groups#j, k) * transpose(db#D#"T"#j));
    out
    )

termCoordinates = (N, D, tms) -> transpose coordinatesWith(degreeBasis N, N, D, apply(tms, t -> {t#0, matrix{{promote(t#1, QQ)}}}), 1)

polynomialCoordinates = (N, D, polys) -> (
    k := #polys;
    db := degreeBasis N;
    R := (ambientData N)#"ring";
    if k == 0 then return map(QQ^(if D < #db then db#D#"dim" else 0), QQ^0, 0);
    P := matrix{apply(polys, f -> 1_R * f)};
    tms := if numgens R == 0 then {{{}, transpose lift(P, QQ)}} else (
        (mons, cf) := coefficients P;
        cq := transpose lift(cf, QQ);
        apply(numColumns mons, i -> {first exponents mons_(0, i), cq_{i}}));
    transpose coordinatesWith(db, N, D, tms, k)
    )

checkDegreeBasis = (N, db) -> (
    nv := N#"n";
    top := #db - 1;
    fail := msg -> error("GKZSeries internal error: " | msg);
    for D from 2 to top do if db#D#"dim" > 0 and db#(D - 2)#"dim" > 0 then (
        T1 := db#D#"T";
        T0 := db#(D - 1)#"T";
        h := db#D#"dim";
        h0 := db#(D - 2)#"dim";
        W := (fold((u, v) -> u || v, apply(nv, i -> T1#i))) * (fold((u, v) -> u | v, apply(nv, j -> T0#j)));
        scan(nv, i -> scan(toList(i + 1 .. nv - 1), j -> (
            if submatrix(W, toList(i * h .. i * h + h - 1), toList(j * h0 .. j * h0 + h0 - 1)) != submatrix(W, toList(j * h .. j * h + h - 1), toList(i * h0 .. i * h0 + h0 - 1)) then
                fail "the multiplication matrices do not commute"))));
    a := ambientData N;
    A := N#"columns";
    gensF := minimalGoodList N;
    gcoord := F -> db#(#F)#"generators"#F;
    push := (v, d, vars) -> (
        out := v;
        dd := d;
        scan(vars, u -> (dd = dd + 1; out = if dd > top then map(QQ^0, QQ^1, 0) else db#dd#"T"#u * out));
        out);
    scan(#gensF, p -> (
        F := gensF#p;
        scan(a#"minimalNonfaces", H -> if #(unique(F | H)) <= top then (
            if push(gcoord F, #F, sort toList(set H - set F)) != 0 then fail "a nonface relation does not vanish"));
        if #F + 1 <= top then scan(N#"e", i -> (
            img := sum(nv, v -> A_(i, v) * db#(#F + 1)#"T"#v * gcoord F);
            if img != 0 then fail "an Euler relation does not vanish"));
        scan(toList(p + 1 .. #gensF - 1), q -> (
            F' := gensF#q;
            if #(unique(F | F')) <= top then (
                if push(gcoord F, #F, sort toList(set F' - set F)) != push(gcoord F', #F', sort toList(set F - set F')) then
                    fail "two presentations of a monomial differ")))));
    scan(#db, D -> (
        h := db#D#"dim";
        scan(h, i -> if transpose coordinatesWith(db, N, D, {{db#D#"chosen"#i#1, matrix{{1_QQ}}}}, 1) != (id_(QQ^h))_{i} then
            fail "the dual coordinates of the chosen monomials are not the identity")));
    )

degreeBasis = N -> (
    if N#"cache"#?"degree basis" then return N#"cache"#"degree basis";
    a := ambientData N;
    R := a#"ring";
    nv := N#"n";
    gensF := minimalGoodList N;
    zeroStats := new HashTable from {"raw" => 0, "goodRaw" => 0, "candidates" => 0, "relations" => 0, "nonzeros" => 0, "coordinateNonzeros" => 0, "seconds" => 0};
    db := if nv == 0 then (
        if member({}, gensF) then {new HashTable from {"dim" => 1, "chosen" => {{0, {}, 1_R}}, "T" => new HashTable,
            "generators" => new HashTable from {{} => matrix{{1_QQ}}},
            "stats" => new HashTable from {"raw" => 1, "goodRaw" => 1, "candidates" => 1, "relations" => 0, "nonzeros" => 1, "coordinateNonzeros" => 1, "seconds" => 0}}}
        else {new HashTable from {"dim" => 0, "chosen" => {}, "T" => new HashTable, "generators" => new HashTable, "stats" => zeroStats}}
        ) else (
        built := new MutableList;
        prev := {};
        for D from 0 to N#"e" do (
            t0 := cpuTime();
            rec := buildDegree(N, D, prev);
            built#D = new HashTable from apply(pairs rec, (k, v) -> if k == "stats" then k => new HashTable from append(pairs v, "seconds" => cpuTime() - t0) else k => v);
            prev = rec#"chosen");
        toList built);
    checkDegreeBasis(N, db);
    N#"cache"#"degree basis" = db;
    db
    )

submoduleSpan = (N, supports, D) -> (
    key := ("submodule span", sort unique supports, D);
    if N#"cache"#?key then return N#"cache"#key;
    db := degreeBasis N;
    h := if D < #db then db#D#"dim" else 0;
    nv := N#"n";
    parts := {};
    if D > 0 and h > 0 then (
        prev := submoduleSpan(N, supports, D - 1);
        if numColumns prev > 0 then parts = apply(nv, j -> db#D#"T"#j * prev));
    if h > 0 then parts = parts | apply(select(unique supports, I -> #I == D), I -> termCoordinates(N, D, {{indicatorOf(nv, I), 1}}));
    out := if h == 0 or #parts == 0 then map(QQ^h, QQ^0, 0) else (
        Y := fold((u, v) -> u | v, parts);
        if numColumns Y == 0 then Y else Y_(columnRankProfile mutableMatrix Y));
    N#"cache"#key = out;
    out
    )

coefficientSpaceChain = (N, groupLocal, lowerLocal) -> (
    key := ("coefficient space", sort unique groupLocal, sort unique lowerLocal);
    if N#"cache"#?key then return N#"cache"#key;
    db := degreeBasis N;
    nv := N#"n";
    gensF := minimalGoodList N;
    chain := new MutableList;
    prev := {};
    for D from 0 to #db - 1 do (
        h := db#D#"dim";
        low := submoduleSpan(N, lowerLocal, D);
        up := submoduleSpan(N, lowerLocal | groupLocal, D);
        target := numColumns up - numColumns low;
        chosen := if h == 0 or target == 0 then {} else (
            seen := new MutableHashTable;
            scan(prev, c -> scan(nv, j -> (
                ex := replace(j, c#0#j + 1, c#0);
                if not seen#?ex and N#"faceSet"#?(select(nv, v -> ex#v > 0)) then seen#ex = db#D#"T"#j * c#1)));
            scan(groupLocal, I -> scan(gensF, F -> (
                IF := sort unique(I | F);
                ex := indicatorOf(nv, IF);
                if #IF == D and not seen#?ex and N#"faceSet"#?IF then seen#ex = termCoordinates(N, D, {{ex, 1}}))));
            cands := sort apply(keys seen, ex -> {N#"birth"#(select(nv, v -> ex#v > 0)), ex});
            if #cands == 0 then error "GKZSeries internal error: the leading coefficient space has no candidate";
            Y := fold((u, v) -> u | v, {low} | apply(cands, c -> seen#(c#1)));
            prof := columnRankProfile mutableMatrix Y;
            picked := apply(select(prof, i -> i >= numColumns low), i -> i - numColumns low);
            if #picked != target then error "GKZSeries internal error: the candidates do not span the leading coefficient space";
            apply(picked, i -> {cands#i#1, seen#(cands#i#1)}));
        chain#D = chosen;
        prev = chosen);
    out := apply(toList chain, l -> apply(l, first));
    N#"cache"#key = out;
    out
    )

coefficientSpaceNew = (N, D, groupLocal, lowerLocal) -> (
    chain := coefficientSpaceChain(N, groupLocal, lowerLocal);
    if D < #chain then chain#D else {}
    )

coefficientSpaceAll = (N, V, D, hstar, base, supports, floor0) -> (
    current := hstar(D, base);
    chosen := {};
    scan(orderedGoodMonomials(N, D), c -> (
        supp := set apply(select(#V, k -> c#1#k > 0), k -> V#k);
        if current > floor0 and any(supports, I -> isSubset(set I, supp)) then (
            h := hstar(D, base + ideal(apply(chosen, y -> y#2) | {c#2}));
            if h < current then (current = h; chosen = append(chosen, c)))));
    apply(chosen, c -> c#1)
    )

useAllMonomials = G -> G#"cache"#?"allMonomials" and G#"cache"#"allMonomials"

localSupports = (V, faces) -> (
    pos := new HashTable from apply(#V, k -> V#k => k);
    apply(faces, I -> apply(I, j -> pos#j))
    )

globalExponent = (n, V, ex) -> (
    pos := new HashTable from apply(#V, k -> V#k => k);
    apply(n, j -> if pos#?j then ex#(pos#j) else 0)
    )

latticeSeriesData = (G, li) -> (
    L := G#"lattices"#li;
    A := G#"matrix";
    AQ := sub(A, QQ);
    n := numColumns A;
    U := L#"U";
    V := L#"V";
    N := L#"module";
    w := G#"weight";
    B := if #U == 0 then map(QQ^0, QQ^(#V), 0) else - (inverse(transpose AQ_U * AQ_U)) * transpose AQ_U * AQ_V;
    lowest := new MutableHashTable;
    table := simplexLowestPoints G;
    scan(L#"goodFaces", I -> if table#?(li, I) then lowest#I = table#(li, I));
    pos := new HashTable from apply(#V, k -> V#k => k);
    scan(L#"goodFaces", I -> if N#"birth"#(apply(I, v -> pos#v)) == #I and not lowest#?I then
        error "GKZSeries internal error: a minimal good face is not realized");
    feasible := sort keys lowest;
    best := min apply(feasible, I -> lowest#I#0);
    lambda := first sort flatten apply(select(feasible, I -> lowest#I#0 == best), I -> lowest#I#1);
    order := apply(sort apply(feasible, I -> {lowest#I#0, #I, I}), last);
    groups := {};
    scan(order, I -> (
        if #groups > 0 and (lowest#((last groups)#0))#0 == lowest#I#0 and #((last groups)#0) == #I then groups = append(drop(groups, -1), append(last groups, I))
        else groups = append(groups, {I})));
    (Q, JE, IK) := moduleIdeals(G, li);
    degrees := if useAllMonomials G then apply(N#"e" + 1, D -> degreeModuleData(N, Q, JE, IK, D)) else degreeBasis N;
    new HashTable from {
        "lattice" => li, "lambda" => lambda, "U" => U, "V" => V, "B" => B, "good" => L#"goodFaces",
        "omega" => new HashTable from apply(feasible, I -> I => lowest#I#0),
        "lowest" => new HashTable from apply(feasible, I -> I => lowest#I#1),
        "groups" => groups, "degrees" => degrees, "Q" => Q, "JE" => JE, "IK" => IK, "module" => N
        }
    )

seriesData = G -> (
    if not G#"cache"#?"seriesData" then G#"cache"#"seriesData" = apply(#(G#"lattices"), li -> latticeSeriesData(G, li));
    G#"cache"#"seriesData"
    )

canonicalBase = method()

seriesBasis = method()
seriesBasis GKZSystem := G -> (
    if G#"cache"#?"seriesBasis" then return G#"cache"#"seriesBasis";
    n := numColumns G#"matrix";
    out := flatten apply(seriesData G, L -> flatten apply(#(L#"degrees"), D -> (
        deg := L#"degrees"#D;
        apply(#(deg#"chosen"), t -> (
            c := deg#"chosen"#t;
            mono := apply(n, j -> if member(j, L#"V") then c#1#(position(L#"V", v -> v == j)) else 0);
            new SeriesBasisElement from {
                "system" => G, "data" => L, "degree" => D, "index" => t, "monomial" => mono,
                "birth" => c#0, "logDegree" => D - c#0
                })))));
    G#"cache"#"seriesBasis" = out;
    out
    )

logRing = G -> (
    if not G#"cache"#?"logRing" then (
        y := getSymbol "Y";
        G#"cache"#"logRing" = QQ(monoid[y_0..y_(numColumns G#"matrix" - 1)]));
    G#"cache"#"logRing"
    )

compositionsUpTo = (n, total) -> if n == 0 then {{}} else flatten apply(total + 1, k -> apply(compositionsUpTo(n - 1, total - k), c -> prepend(k, c)))

checkLatticePoint = (S, v) -> (
    L := S#"data";
    A := S#"system"#"matrix";
    diff0 := apply(#v, j -> v#j - L#"lambda"#j);
    if #v != #(L#"lambda") or any(diff0, x -> denominator x != 1) then gkzInvalid "the exponent is not in the lattice";
    if any(numRows A, i -> sum(#v, j -> A_(i, j) * diff0#j) != 0) then gkzInvalid "the exponent is not in the lattice";
    )

seriesCoefficient = method()
seriesCoefficient(SeriesBasisElement, List) := (S, v0) -> (
    v := apply(v0, parseRational);
    checkLatticePoint(S, v);
    key := ("coefficients", S#"data"#"lattice", S#"degree", v);
    memo := S#"system"#"cache";
    if not memo#?key then memo#key = coefficientsAtPoint(S, v);
    memo#key#(S#"index")
    )

coefficientsAtPoint = (S, v) -> (
    L := S#"data";
    G := S#"system";
    Y := logRing G;
    n := #v;
    deg := L#"degrees"#(S#"degree");
    nchosen := #(deg#"chosen");
    zeroList := toList(nchosen:0_Y);
    I := select(n, j -> denominator v#j == 1 and v#j < 0);
    if not member(I, L#"good") then return zeroList;
    deg0 := S#"degree" - #I;
    if deg0 < 0 then return zeroList;
    N := L#"module";
    R := (ambientData N)#"ring";
    V := L#"V";
    U := L#"U";
    nv := #V;
    evaluate := if deg#?"dual" then (
        dualTable := deg#"dual";
        fs -> apply(fs, f -> (
            vals := toList(nchosen:0_QQ);
            scan(terms f, tt -> (
                ex := first exponents leadMonomial tt;
                if dualTable#?ex then vals = vals + (leadCoefficient tt) * dualTable#ex));
            vals))
        ) else fs -> (
        C := polynomialCoordinates(N, S#"degree", fs);
        apply(#fs, i -> flatten entries C_{i}));
    form := j -> if member(j, V) then R_(position(V, k -> k == j)) else (
        u := position(U, k -> k == j);
        sum(nv, k -> (L#"B")_(u, k) * R_k));
    T := if nv == 0 then R else (
        if not N#"cache"#?("truncation", deg0) then N#"cache"#("truncation", deg0) = R / (ideal gens R)^(deg0 + 1);
        N#"cache"#("truncation", deg0));
    formsKey := ("forms", deg0, U, V, entries L#"B");
    forms := if nv == 0 then apply(n, j -> sub(form j, T)) else (
        if not N#"cache"#?formsKey then N#"cache"#formsKey = apply(n, j -> sub(form j, T));
        N#"cache"#formsKey);
    hfac := (src, dst) -> 1_T * product flatten apply(n, j -> (
        mj := src#j - dst#j;
        if mj <= 0 then {} else apply(select(toList(0..lift(mj, ZZ) - 1), k -> src#j - k != 0), k -> forms#j + (src#j - k))));
    num := hfac(L#"lambda", v);
    den := hfac(v, L#"lambda");
    c0 := sub(lift(den, R), apply(gens R, x -> x => 0));
    c0 = lift(c0, QQ);
    if c0 == 0 then error "GKZSeries internal error: the normalizing factor is not a unit";
    rest := 1 - den * (1 / c0);
    inv := (1 / c0) * sum(deg0 + 1, k -> rest^k);
    unit := num * inv;
    sI := product(I, j -> R_(position(V, k -> k == j)));
    result := new MutableList from zeroList;
    alphas := compositionsUpTo(n, deg0);
    polys := apply(alphas, alpha -> (
        p := unit * product(n, j -> (forms#j)^(alpha#j));
        q := part(deg0, lift(p, R));
        if nv == 0 then q = lift(p, R);
        q * sI));
    valueLists := evaluate polys;
    scan(#alphas, ai -> (
        alpha := alphas#ai;
        vals := valueLists#ai;
        if any(vals, x -> x != 0) then (
            mono := (1 / product(alpha, k -> k!)) * product(n, j -> Y_j^(alpha#j));
            scan(nchosen, i -> if vals#i != 0 then result#i = result#i + vals#i * mono))));
    toList result
    )

seriesInBox = method()
seriesInBox(SeriesBasisElement, List, List) := (S, lower, upper) -> (
    lam := S#"data"#"lambda";
    w := S#"system"#"weight";
    n := #lam;
    lo := apply(lower, parseRational);
    hi := apply(upper, parseRational);
    if #lo != n or #hi != n then gkzInvalid("the box must have " | toString n | " coordinates");
    if any(n, j -> lo#j > hi#j) then gkzInvalid "the lower corner of the box exceeds the upper corner";
    L := S#"data";
    B := kernelLattice S#"system";
    box := flatten apply(n, j -> (
        row := apply(numColumns B, i -> (B_(j, i))_QQ);
        {{row, hi#j - lam#j}, {-row, lam#j - lo#j}}));
    pts := unique flatten apply(keys L#"omega", I -> pointsInRegion(lam, B, stratumRows(lam, B, L#"V", I) | box));
    termsList := select(apply(pts, p -> {weightOf(w, p), p, seriesCoefficient(S, p)}), t -> t#2 != 0);
    apply(sort termsList, t -> {t#1, t#2}))

truncatedSeries = method()
truncatedSeries(SeriesBasisElement, Thing) := (S, K0) -> (
    Kb := parseRational K0;
    if Kb < 0 then gkzInvalid "the weight bound must be nonnegative";
    L := S#"data";
    G := S#"system";
    K := kernelLattice G;
    w := G#"weight";
    wk := apply(numColumns K, i -> sum(#w, j -> w#j * K_(j, i)));
    ptsKey := ("truncation points", L#"lattice", Kb);
    if not G#"cache"#?ptsKey then G#"cache"#ptsKey = unique flatten apply(keys L#"omega", I -> stratumPoints(L#"lambda", K, L#"V", I, wk, Kb));
    pts := G#"cache"#ptsKey;
    lam := L#"lambda";
    termsList := select(apply(pts, p -> {weightOf(w, p) - weightOf(w, lam), p, seriesCoefficient(S, p)}), t -> t#2 != 0);
    apply(sort termsList, t -> {t#1, t#2})
    )

applyShift = (f, j, c, Y) -> c * f + diff(Y_j, f)

applyFalling = (f, z, u, Y) -> (
    out := f;
    scan(#u, j -> scan(u#j, k -> out = applyShift(out, j, z#j + u#j - k, Y)));
    out
    )

seriesWitness = S -> (
    L := S#"data";
    mono := S#"monomial";
    supp := select(#mono, j -> mono#j > 0);
    I := first select(sort keys L#"omega", F -> #F == S#"birth" and isSubset(F, supp));
    alpha := apply(#mono, j -> mono#j - (if member(j, I) then 1 else 0));
    {I, first L#"lowest"#I, alpha}
    )

unitConstant = (S, v) -> (
    L := S#"data";
    lam := L#"lambda";
    val := (src, dst) -> product flatten apply(#src, j -> (
        mj := src#j - dst#j;
        if mj <= 0 then {} else apply(select(toList(0..lift(mj, ZZ) - 1), k -> src#j - k != 0), k -> src#j - k)));
    val(lam, v) / val(v, lam)
    )

checkSeries = method()
checkSeries(SeriesBasisElement, Thing) := (S, K0) -> (
    L := S#"data";
    G := S#"system";
    Y := logRing G;
    A := G#"matrix";
    w := G#"weight";
    n := numColumns A;
    K := parseRational K0;
    if K < 0 then gkzInvalid "the weight bound must be nonnegative";
    extent := max values L#"omega" - weightOf(w, L#"lambda");
    ts := truncatedSeries(S, extent + K);
    if #ts == 0 then return {false, "no term in the truncation"};
    scan(ts, t -> (
        r := t#1;
        scan(numRows A, i -> if sum(n, j -> A_(i, j) * diff(Y_j, r)) != 0 then error("GKZSeries check failed: Euler equation at " | toString t#0));
        if first degree r > S#"logDegree" then error("GKZSeries check failed: logarithmic degree at " | toString t#0)));
    binomials := flatten entries gens gb G#"toricIdeal";
    pairs := apply(binomials, g -> apply(terms g, tt -> first exponents leadMonomial tt));
    known := new MutableHashTable;
    scan(ts, t -> known#(t#0) = t#1);
    coefficientAt := v -> (if not known#?v then known#v = seriesCoefficient(S, v); known#v);
    scan(ts, t -> scan(pairs, pr -> (
        up := pr#0;
        um := pr#1;
        scan({up, um}, sh -> (
            z := apply(n, j -> t#0#j - sh#j);
            lhs := applyFalling(coefficientAt apply(n, j -> z#j + up#j), z, up, Y);
            rhs := applyFalling(coefficientAt apply(n, j -> z#j + um#j), z, um, Y);
            if lhs != rhs then error("GKZSeries check failed: toric equation at " | toString z))))));
    (I, v, alpha) := toSequence seriesWitness S;
    expected := unitConstant(S, v) / product(alpha, k -> k!);
    got := coefficient(product(n, j -> Y_j^(alpha#j)), seriesCoefficient(S, v));
    if expected == 0 or got != expected then return {false, "leading logarithmic coefficient"};
    if sum alpha != S#"logDegree" then return {false, "witness degree"};
    {true, #ts}
    )

checkBasisIndependence = method()
checkBasisIndependence GKZSystem := G -> (
    basis0 := seriesBasis G;
    Y := logRing G;
    all(#(G#"lattices"), li -> (
        elems := select(basis0, S -> S#"data"#"lattice" == li);
        if #elems == 0 then true else (
            ws := unique apply(elems, S -> drop(seriesWitness S, 1));
            M := matrix(QQ, apply(elems, S -> apply(ws, wv -> coefficient(product(#(wv#1), j -> Y_j^(wv#1#j)), seriesCoefficient(S, wv#0)))));
            rank M == #elems)))
    )

leadingGroupsOf = (G, L) -> (
    N := L#"module";
    a := ambientData N;
    R := a#"ring";
    V := L#"V";
    pos := new HashTable from apply(#V, k -> V#k => k);
    mono := I -> product(I, j -> R_(pos#j));
    Q := L#"Q";
    base := L#"JE" + L#"IK";
    groups := L#"groups";
    u := #groups;
    J := a#"J";
    baseValues := new MutableHashTable;
    hstarValues := new MutableHashTable;
    hstar := (D, extra) -> if #V == 0 then (
        if D == 0 and all(flatten entries gens extra, g -> g == 0) then 1 else 0
        ) else (
        hkey := (D, sort unique select(flatten entries gens extra, g -> g != 0));
        if not hstarValues#?hkey then (
            if not baseValues#?D then baseValues#D = hilbertFunction(D, R / base);
            hstarValues#hkey = hilbertFunction(D, R / (Q + extra)) - baseValues#D);
        hstarValues#hkey);
    upto := i -> ideal(flatten apply(take(groups, i), g -> apply(g, mono)) | {0_R});
    apply(u, ai -> (
        l := #(groups#ai#0);
        dims := {};
        joint := {};
        realized := set {};
        space := {};
        n := numColumns G#"matrix";
        scan(N#"e" + 1, D -> (
            floor0 := hstar(D, upto(ai + 1));
            chosen := if useAllMonomials G then coefficientSpaceAll(N, V, D, hstar, upto ai, groups#ai, floor0)
                else coefficientSpaceNew(N, D, localSupports(V, groups#ai), localSupports(V, flatten take(groups, ai)));
            space = append(space, apply(chosen, ex -> globalExponent(n, V, ex)));
            if #chosen != hstar(D, upto ai) - floor0 then error "GKZSeries internal error: the basis of a leading coefficient space has the wrong size";
            H := (i, j) -> hstar(D, upto i + (if j == 0 then ideal(0_R) else J(j - 1)));
            dims = append(dims, H(ai, 0) - H(ai + 1, 0));
            scan(1..D + 1, b -> (
                mab := H(ai, b - 1) - H(ai + 1, b - 1) - H(ai, b) + H(ai + 1, b);
                if mab < 0 then error "GKZSeries internal error: negative joint multiplicity";
                if mab > 0 then joint = append(joint, {D - l, D - b + 1, mab})));
            wa := L#"omega"#(groups#ai#0);
            lower := ideal(flatten apply(select(take(groups, ai), g -> L#"omega"#(g#0) < wa), g -> apply(g, mono)) | {0_R});
            below := hstar(D, lower);
            scan(groups#ai, I -> if hstar(D, lower + ideal mono I) < below then realized = realized + set {I})));
        rs := sort toList realized;
        new HashTable from {
            "lattice" => L#"lattice", "weight" => L#"omega"#(groups#ai#0), "cardinality" => l,
            "supports" => groups#ai, "realizedSupports" => rs,
            "exponents" => sort unique flatten apply(rs, I -> L#"lowest"#I),
            "dimensions" => dims, "coefficientSpace" => space, "joint" => joint
            }))
    )

coefficientModules = method()
coefficientModules GKZSystem := G -> apply(leadingGroups G, g -> {g#"lattice", g#"weight", g#"cardinality", g#"coefficientSpace"})

logString = (j, k) -> "log(x" | toString j | ")" | (if k == 1 then "" else "^" | toString k)

powerString = (j, e) -> (
    if e == 0 then return "";
    if e == 1 then return "x" | toString j;
    if denominator e == 1 and e > 0 then "x" | toString j | "^" | toString numerator e
    else "x" | toString j | "^(" | toString e | ")"
    )

joinSigned = parts -> if #parts == 0 then "0" else replace(" \\+ -", " - ", demark(" + ", parts))

logPolynomialParts = f -> (
    if f == 0 then return {};
    ts := apply(sort apply(listForm f, t -> {{-sum(t#0), apply(t#0, x -> -x)}, t}), p -> p#1);
    apply(ts, t -> (
        c := promote(t#1, QQ);
        logs := demark("*", apply(select(#(t#0), j -> t#0#j > 0), j -> logString(j, t#0#j)));
        if logs == "" then toString c
        else if c == 1 then logs
        else if c == -1 then "-" | logs
        else toString c | "*" | logs))
    )

termString = (v, f) -> (
    mono := demark("*", select(apply(#v, j -> powerString(j, v#j)), s -> s != ""));
    parts := logPolynomialParts f;
    if mono == "" then return joinSigned parts;
    ts := if f == 0 then {} else listForm f;
    if #ts == 1 and all(ts#0#0, x -> x == 0) then (
        c := promote(ts#0#1, QQ);
        if c == 1 then mono else if c == -1 then "-" | mono else toString c | "*" | mono
        )
    else "(" | joinSigned parts | ")*" | mono
    )

seriesString = method()
seriesString(SeriesBasisElement, Number) := (S, K) -> joinSigned apply(truncatedSeries(S, K), t -> termString(t#0, t#1))

leadingGroups = method()
leadingGroups GKZSystem := G -> (
    if not G#"cache"#?"leadingGroups" then G#"cache"#"leadingGroups" = flatten apply(seriesData G, L -> leadingGroupsOf(G, L));
    G#"cache"#"leadingGroups"
    )

actualExponents = method()

leadingProfileOf = (G, groups) -> (
    p := new MutableList from toList(systemRank G + 1 : 0);
    scan(groups, g -> scan(g#"joint", t -> p#(t#0) = p#(t#0) + t#2));
    toList p
    )

jointProfileOf = (G, groups) -> (
    len := systemRank G + 1;
    M := mutableMatrix(ZZ, len, len);
    scan(groups, g -> scan(g#"joint", t -> M_(t#0, t#1) = M_(t#0, t#1) + t#2));
    matrix M
    )

leadingLogarithmicProfile = method()

jointLogarithmicProfile = method()

standardPairs GKZSystem := G -> (
    if G#"cache"#?"standardPairs" then return G#"cache"#"standardPairs";
    n := numColumns G#"matrix";
    I := G#"initialIdeal";
    out := if numgens I == 0 then {{toList(n : 0), toList(0..n - 1)}} else apply(standardPairs I, sp -> (
        {first exponents sp#0, sort apply(sp#1, x -> index x)}));
    out = apply(sort apply(out, p -> {#(p#1), p#1, p#0}), t -> {t#2, t#1});
    G#"cache"#"standardPairs" = out;
    out
    )

fakeIndicialIdeal = method()
fakeIndicialIdeal GKZSystem := G -> (
    A := G#"matrix";
    n := numColumns A;
    R := QQ[Variables => n, VariableBaseName => "s"];
    if not G#"consistent" then return {1_R};
    linear := apply(numRows A, i -> sum(n, j -> A_(i, j) * R_j) - (G#"beta")#i);
    distractions := apply(flatten entries gens G#"initialIdeal", m -> (
        u := first exponents m;
        product(n, j -> product(u#j, k -> R_j - k))));
    linear | distractions)

fakeExponents = method()
checkFullRows = (G, pts) -> (
    Ain := G#"inputMatrix";
    bin := G#"inputBeta";
    scan(pts, v -> if flatten entries(Ain * transpose matrix{v}) != bin then error "GKZSeries internal error: a fake exponent does not satisfy the Euler equations of all rows");
    pts
    )

fakeExponentsFromPairs = G -> (
    if not G#"consistent" then return {};
    A := sub(G#"matrix", QQ);
    beta := G#"beta";
    n := numColumns A;
    checkFullRows(G, sort unique flatten apply(standardPairs G, p -> (
        (a, sigma) := toSequence p;
        rhs := apply(numRows A, i -> beta#i - sum(n, j -> A_(i, j) * a#j));
        As := A_sigma;
        if #sigma > 0 and rank(As | transpose matrix{rhs}) != rank As then {}
        else if #sigma == 0 and any(rhs, x -> x != 0) then {}
        else (
            sol := if #sigma == 0 then {} else flatten entries solve(As, transpose matrix(QQ, {rhs}));
            {apply(n, j -> if member(j, sigma) then sol#(position(sigma, k -> k == j)) else (a#j)_QQ)}))))
    )

squarefreeInitial = G -> all(flatten entries gens G#"initialIdeal", m -> all(first exponents m, x -> x <= 1))

fakeExponentPoints = G -> (
    if G#"cache"#?"fakePoints" then return G#"cache"#"fakePoints";
    out := if not G#"consistent" then {}
    else if squarefreeInitial G then (
        A := sub(G#"matrix", QQ);
        n := numColumns A;
        b := transpose matrix{G#"beta"};
        checkFullRows(G, sort unique apply(G#"facets", sigma -> (
            sol := flatten entries(inverse(A_sigma) * b);
            apply(n, j -> if member(j, sigma) then sol#(position(sigma, k -> k == j)) else 0_QQ)))))
    else fakeExponentsFromPairs G;
    G#"cache"#"fakePoints" = out;
    out
    )

fakeExponents GKZSystem := G -> fakeExponentPoints G

negativeSupport = v -> select(#v, j -> denominator v#j == 1 and v#j < 0)

fakeCandidates = G -> (
    if G#"cache"#?"fakeCandidates" then return G#"cache"#"fakeCandidates";
    lats := G#"lattices";
    byLabel := new HashTable from apply(#lats, li -> (lats#li)#"label" => li);
    good := apply(lats, L -> set L#"goodFaces");
    found := new MutableHashTable from apply(#lats, li -> li => {});
    if #lats > 0 then scan(fakeExponentPoints G, v -> (
        label := apply(v, fracPart);
        if not byLabel#?label then error "GKZSeries internal error: a fake exponent lies in no exponent lattice";
        li := byLabel#label;
        if (good#li)#?(negativeSupport v) then found#li = append(found#li, v)));
    out := apply(#lats, li -> found#li);
    G#"cache"#"fakeCandidates" = out;
    out
    )

hstarFunction = (V, R, Q, base) -> (
    baseValues := new MutableHashTable;
    stored := new MutableHashTable;
    (D, extra) -> if #V == 0 then (
        if D == 0 and all(flatten entries gens extra, g -> g == 0) then 1 else 0
        ) else (
        hkey := (D, sort unique select(flatten entries gens extra, g -> g != 0));
        if not stored#?hkey then (
            if not baseValues#?D then baseValues#D = hilbertFunction(D, R / base);
            stored#hkey = hilbertFunction(D, R / (Q + extra)) - baseValues#D);
        stored#hkey)
    )

fakeLatticeContext = (G, li) -> (
    L := G#"lattices"#li;
    N := L#"module";
    a := ambientData N;
    R := a#"ring";
    V := L#"V";
    pos := new HashTable from apply(#V, k -> V#k => k);
    (Q, JE, IK) := moduleIdeals(G, li);
    new HashTable from {
        "module" => N, "ring" => R, "V" => V, "J" => a#"J",
        "mono" => (I -> product(I, j -> R_(pos#j))),
        "hstar" => hstarFunction(V, R, Q, JE + IK)
        }
    )

fakeLatticeLeading = (G, li, pts) -> (
    if #pts == 0 then error "GKZSeries internal error: a lattice has no fake exponent with a good negative support";
    w := G#"weight";
    ctx := fakeLatticeContext(G, li);
    R := ctx#"ring";
    J := ctx#"J";
    mono := ctx#"mono";
    hstar := ctx#"hstar";
    e := (ctx#"module")#"e";
    keyed := sort apply(pts, v -> {weightOf(w, v), #(negativeSupport v), v});
    least := keyed#0#0;
    lambda := first sort apply(select(keyed, t -> t#0 == least), last);
    groupKeys := unique apply(keyed, t -> take(t, 2));
    groups := apply(groupKeys, k -> (
        here := select(keyed, t -> take(t, 2) == k);
        {k#0, k#1, sort unique apply(here, t -> negativeSupport t#2), sort apply(here, last)}));
    u := #groups;
    upto := i -> ideal(flatten apply(take(groups, i), g -> apply(g#2, mono)) | {0_R});
    dims := new MutableHashTable from apply(u, ai -> ai => {});
    joint := new MutableHashTable from apply(u, ai -> ai => {});
    scan(e + 1, D -> (
        H := (i, j) -> hstar(D, upto i + (if j == 0 then ideal(0_R) else J(j - 1)));
        if H(u, 0) != 0 then error "GKZSeries internal error: the fake exponents do not generate the module";
        scan(u, ai -> (
            l := groups#ai#1;
            dims#ai = append(dims#ai, H(ai, 0) - H(ai + 1, 0));
            scan(1 .. D + 1, b -> (
                mab := H(ai, b - 1) - H(ai + 1, b - 1) - H(ai, b) + H(ai + 1, b);
                if mab < 0 then error "GKZSeries internal error: negative joint multiplicity";
                if mab > 0 then joint#ai = append(joint#ai, {D - l, D - b + 1, mab})))))));
    isActual := (lower, v) -> (
        I := negativeSupport v;
        hstar(#I, lower + ideal mono I) < hstar(#I, lower));
    actual := flatten apply(unique apply(keyed, first), wt -> (
        lower := ideal(apply(select(keyed, t -> t#0 < wt), t -> mono negativeSupport t#2) | {0_R});
        select(apply(select(keyed, t -> t#0 == wt), last), v -> isActual(lower, v))));
    new HashTable from {
        "lattice" => li, "lambda" => lambda, "context" => ctx, "upto" => upto,
        "groups" => apply(u, ai -> new HashTable from {
            "lattice" => li, "weight" => groups#ai#0, "cardinality" => groups#ai#1,
            "supports" => groups#ai#2, "points" => groups#ai#3,
            "dimensions" => dims#ai, "joint" => joint#ai}),
        "actual" => sort actual
        }
    )

fakeLeadingData = G -> (
    if not G#"cache"#?"fakeLeading" then (
        cands := fakeCandidates G;
        G#"cache"#"fakeLeading" = apply(#cands, li -> fakeLatticeLeading(G, li, cands#li)));
    G#"cache"#"fakeLeading"
    )

fakeCoefficientSpaces = G -> (
    if G#"cache"#?"fakeSpaces" then return G#"cache"#"fakeSpaces";
    n := numColumns G#"matrix";
    out := flatten apply(fakeLeadingData G, d -> (
        ctx := d#"context";
        N := ctx#"module";
        V := ctx#"V";
        hstar := ctx#"hstar";
        upto := d#"upto";
        groups := d#"groups";
        flatten apply(#groups, ai -> (
            g := groups#ai;
            if all(g#"dimensions", x -> x == 0) then {} else {{d#"lattice", g#"weight", g#"cardinality", apply(#(g#"dimensions"), D -> (
                if g#"dimensions"#D == 0 then {} else (
                    chosen := if useAllMonomials G then coefficientSpaceAll(N, V, D, hstar, upto ai, g#"supports", hstar(D, upto(ai + 1)))
                        else coefficientSpaceNew(N, D, localSupports(V, g#"supports"), localSupports(V, flatten apply(take(groups, ai), x -> x#"supports")));
                    if #chosen != g#"dimensions"#D then error "GKZSeries internal error: the basis of a leading coefficient space has the wrong size";
                    apply(chosen, ex -> globalExponent(n, V, ex)))))}}))));
    G#"cache"#"fakeSpaces" = out;
    out
    )

canonicalBase GKZSystem := G -> apply(fakeLeadingData G, d -> d#"lambda")

actualExponents GKZSystem := G -> sort unique flatten apply(fakeLeadingData G, d -> apply(d#"actual", v -> {d#"lattice", v}))

leadingLogarithmicProfile GKZSystem := G -> leadingProfileOf(G, flatten apply(fakeLeadingData G, d -> d#"groups"))

jointLogarithmicProfile GKZSystem := G -> jointProfileOf(G, flatten apply(fakeLeadingData G, d -> d#"groups"))

unrealizedFakeExponents = method()
unrealizedFakeExponents GKZSystem := G -> (
    act := set apply(actualExponents G, last);
    select(fakeExponents G, v -> not act#?v)
    )

leadingSummaryFromStrata = G -> (
    groups := leadingGroups G;
    act := sort unique flatten apply(groups, g -> apply(g#"exponents", v -> {g#"lattice", v}));
    actSet := set apply(act, last);
    fake := fakeExponentsFromPairs G;
    new HashTable from {
        "canonicalBase" => apply(seriesData G, L -> L#"lambda"),
        "actualExponents" => act,
        "fakeExponents" => fake,
        "unrealizedFakeExponents" => select(fake, v -> not actSet#?v),
        "leadingProfile" => leadingProfileOf(G, groups),
        "jointProfile" => jointProfileOf(G, groups),
        "coefficientSpaces" => select(coefficientModules G, x -> any(x#3, sp -> #sp > 0))
        }
    )

leadingSummaryFromFake = G -> new HashTable from {
    "canonicalBase" => canonicalBase G,
    "actualExponents" => actualExponents G,
    "fakeExponents" => fakeExponents G,
    "unrealizedFakeExponents" => unrealizedFakeExponents G,
    "leadingProfile" => leadingLogarithmicProfile G,
    "jointProfile" => jointLogarithmicProfile G,
    "coefficientSpaces" => fakeCoefficientSpaces G
    }

strataBuilt = G -> G#"cache"#?"simplexLowest" or G#"cache"#?"seriesData" or G#"cache"#?"leadingGroups" or any(keys G#"cache", k -> instance(k, Sequence) and #k > 0 and k#0 === "signed semigroup")

addCounts = (target, source) -> scan(keys source, k -> target#k = (if target#?k then target#k else 0) + source#k)

spectralSequenceData GKZSystem := opts -> G -> (
    data := apply(G#"lattices", L -> spectralSequenceData(L#"module", Verify => opts.Verify));
    d := systemRank G;
    E1 := new MutableHashTable;
    diffs := new MutableHashTable;
    surv := new MutableHashTable;
    pageCount := max(1, max(apply(data, S -> #(S#"pages")) | {1}));
    pages := apply(pageCount, k -> new MutableHashTable);
    cancel := new MutableHashTable;
    scan(data, S -> (
        addCounts(E1, S#"E1");
        addCounts(diffs, S#"differentialRanks");
        addCounts(surv, S#"survivors");
        scan(pageCount, k -> addCounts(pages#k, (S#"pages")#(min(k, #(S#"pages") - 1))));
        scan(keys S#"differentialRanks", k -> if (S#"differentialRanks")#k > 0 then cancel#(k#2 - k#1) = true)));
    images := new MutableHashTable;
    ranks := new MutableList from (d + 1 : 0);
    scan(keys surv, k -> (
        ranks#(k#0) = ranks#(k#0) + surv#k;
        if k#0 == 0 then images#(k#1, k#2) = (if images#?(k#1, k#2) then images#(k#1, k#2) else 0) + surv#k));
    ranks = toList ranks;
    if opts.Verify then (
        if ranks != eulerKoszulRanks G then error "GKZSeries: internal check failed: the spectral sequence ranks differ from the Koszul homology";
        P := new MutableList from (d + 1 : 0);
        scan(keys images, k -> P#(k#1 - k#0) = P#(k#1 - k#0) + images#k);
        if toList P != logarithmicProfile G then error "GKZSeries: internal check failed: the surviving coefficient images differ from the profile");
    new HashTable from {
        "lattices" => data,
        "E1" => new HashTable from E1,
        "pages" => apply(pages, p -> new HashTable from p),
        "differentialRanks" => new HashTable from diffs,
        "EInfinity" => new HashTable from surv,
        "cancellationPages" => sort keys cancel,
        "coefficientImages" => new HashTable from images,
        "ranks" => ranks
        }
    )

isCohenMacaulayModule = N -> (
    if N#"e" == 0 or #(N#"faces") == 0 then return true;
    Q := prune intervalModule(N, -1, N#"e");
    R := ring Q;
    numgens R - pdim Q == dim Q
    )

contributionOf = (index, N, f) -> (
    P := logarithmicProfile N;
    r := eulerKoszulRanks N;
    excess := sum P - f;
    cm := isCohenMacaulayModule N;
    if excess < 0 then error("GKZSeries: internal check failed: negative excess for lattice " | toString index);
    if (excess > 0) == cm then error("GKZSeries: internal check failed: the excess of lattice " | toString index | " disagrees with the depth");
    if (#r > 1 and r#1 > 0) == cm then error("GKZSeries: internal check failed: H_1 of lattice " | toString index | " disagrees with the depth");
    new HashTable from {
        "lattice" => index, "simplexCount" => f, "profile" => P, "ranks" => r,
        "koszul" => koszulDimensions N, "excess" => excess, "cohenMacaulay" => cm
        }
    )

latticeContributions = method()
latticeContributions GKZSystem := G -> (
    if not G#"consistent" then return {};
    out := apply(#(G#"lattices"), i -> contributionOf(i, (G#"lattices")#i#"module", (G#"lattices")#i#"simplexCount"));
    jump := rankJump G;
    if sum(out, c -> c#"excess") != jump then error "GKZSeries: internal check failed: the excesses do not add up to the rank jump";
    r := padSum(systemRank G + 1, apply(out, c -> c#"ranks"));
    if sum(1 .. #r - 1, p -> (-1)^(p - 1) * r#p) != jump then error "GKZSeries: internal check failed: the alternating sum of the higher Euler-Koszul ranks differs from the rank jump";
    out
    )

distToZZ = x -> min(x - floor x, ceiling x - x)

linkData = (G, index, F) -> (
    L := (G#"lattices")#index;
    AQ := sub(G#"matrix", QQ);
    n := numColumns AQ;
    span := sort(F | L#"U");
    VF := select(n, v -> not member(v, span));
    pos := new HashTable from apply(#VF, k -> VF#k => k);
    good := apply(select(L#"goodFaces", H -> isSubset(F, H)), H -> apply(select(H, v -> not member(v, F)), v -> pos#v));
    projected := if #span == 0 then AQ_VF else (transpose gens ker transpose AQ_span) * AQ_VF;
    rowsList := apply(numRows projected, i -> apply(numColumns projected, j -> projected_(i, j)));
    N := relativeFaceModule(rowsList, good, NVertices => #VF);
    c := contributionOf(index, N, #select(G#"facets", sigma -> isSubset(span, sigma)));
    new HashTable from {
        "lattice" => index, "face" => F, "span" => span, "module" => N,
        "profile" => c#"profile", "ranks" => c#"ranks", "cohenMacaulay" => c#"cohenMacaulay"
        }
    )

parameterNeighborhood = method()
parameterNeighborhood GKZSystem := G -> (
    if G#"cache"#?"neighborhood" then return G#"cache"#"neighborhood";
    if not G#"consistent" then gkzInvalid "the Euler equations are inconsistent: there are no exponent lattices";
    AQ := sub(G#"matrix", QQ);
    lats := G#"lattices";
    eps := 1/2;
    scan(lats, L -> scan(L#"U", j -> eps = min(eps, distToZZ((L#"lambda")#j) / 2)));
    for i from 0 to #lats - 1 do for k from i + 1 to #lats - 1 do
        eps = min(eps, max apply(lats#i#"lambda", lats#k#"lambda", (x, y) -> distToZZ(x - y)) / 2);
    inverses := apply(G#"facets", sigma -> inverse AQ_sigma);
    links := flatten apply(#lats, i -> (
        L := lats#i;
        faces := unique apply(flatten apply(select(G#"facets", sigma -> isSubset(L#"U", sigma)), sigma -> subsets toList(set sigma - set L#"U")), sort);
        apply(sortFaces(faces, numColumns AQ), F -> linkData(G, i, F))));
    arrangement := sortFaces(unique apply(select(links, l -> not l#"cohenMacaulay"), l -> l#"span"), numColumns AQ);
    result := new HashTable from {
        "epsilon" => eps, "facets" => G#"facets", "inverses" => inverses,
        "links" => links, "jumpArrangement" => arrangement, "strata" => strataOf(G, links)
        };
    G#"cache"#"neighborhood" = result;
    result
    )

nearbyParameter = method(Options => {Verify => false})
nearbyParameter(GKZSystem, List) := opts -> (G, eta0) -> (
    full := apply(eta0, parseRational);
    Ain := G#"inputMatrix";
    if #full != numRows Ain then gkzInvalid("eta has length " | toString(#full) | " but A has " | toString(numRows Ain) | " rows");
    if rank(Ain | transpose matrix{full}) != rank Ain then gkzInvalid "eta is not in the column space of A";
    x := full_(G#"rows");
    H := parameterNeighborhood G;
    AQ := sub(G#"matrix", QQ);
    d := systemRank G;
    xcol := transpose matrix{x};
    inside := all(H#"inverses", M -> all(flatten entries(M * xcol), y -> abs y < H#"epsilon"));
    shifted := apply(G#"inputBeta", full, (a, b) -> toString(a + b));
    rowsIn := apply(numRows Ain, i -> apply(numColumns Ain, j -> toString Ain_(i, j)));
    weights := apply(G#"weight", toString);
    if not inside then (
        G2 := gkzSystem(rowsIn, shifted, weights);
        return new HashTable from {"eta" => full, "method" => "direct", "pairs" => {}, "labels" => {},
            "profile" => logarithmicProfile G2, "ranks" => eulerKoszulRanks G2});
    pairs := {};
    labels := {};
    chosen := {};
    profile := toList(d + 1 : 0);
    ranks := toList(d + 1 : 0);
    scan(H#"links", l -> (
        S := l#"span";
        ok := if #S == 0 then all(x, y -> y == 0) else rank(AQ_S | xcol) == #S;
        if ok then (
            c := if #S == 0 then {} else flatten entries solve(AQ_S, xcol);
            coord := new HashTable from apply(#S, k -> S#k => c#k);
            if all(l#"face", i -> coord#i != 0) then (
                lambda := apply(#((G#"lattices")#(l#"lattice")#"lambda"), j -> ((G#"lattices")#(l#"lattice")#"lambda")#j + (if coord#?j then coord#j else 0));
                pairs = append(pairs, {l#"lattice", l#"face"});
                labels = append(labels, apply(lambda, fracPart));
                chosen = append(chosen, l);
                profile = padSum(d + 1, {profile, l#"profile"});
                ranks = padSum(d + 1, {ranks, l#"ranks"})))));
    if opts.Verify then (
        G3 := gkzSystem(rowsIn, shifted, weights);
        direct := new HashTable from apply(G3#"lattices", L -> L#"label" => L);
        if set keys direct =!= set labels then error "GKZSeries: internal check failed: the lattices near beta differ from the lattices at beta+eta";
        scan(#labels, k -> (
            L2 := direct#(labels#k);
            l := chosen#k;
            if L2#"U" != l#"span" then error "GKZSeries: internal check failed: U differs";
            pos := new HashTable from apply(#(L2#"V"), i -> (L2#"V")#i => i);
            if sortFaces(apply(L2#"goodFaces", F -> apply(F, v -> pos#v)), #(L2#"V")) != goodFaces(l#"module") then
                error "GKZSeries: internal check failed: the good faces differ"));
        if profile != logarithmicProfile G3 then error "GKZSeries: internal check failed: the neighborhood formula gives a different profile";
        if ranks != eulerKoszulRanks G3 then error "GKZSeries: internal check failed: the neighborhood formula gives different ranks");
    new HashTable from {"eta" => full, "method" => "neighborhood", "pairs" => pairs, "labels" => labels,
        "profile" => profile, "ranks" => ranks}
    )

spanContains = (AQ, X, S) -> columnRank(AQ, sort unique(X | S)) == columnRank(AQ, X)

strataOf = (G, links) -> (
    AQ := sub(G#"matrix", QQ);
    d := systemRank G;
    spans := sortFaces(unique apply(links, l -> l#"span"), numColumns AQ);
    apply(spans, S -> (
        chosen := select(links, l -> spanContains(AQ, l#"span", S) and not any(l#"face", i -> spanContains(AQ, delete(i, l#"span"), S)));
        new HashTable from {
            "span" => S, "dimension" => #S,
            "profile" => padSum(d + 1, apply(chosen, l -> l#"profile")),
            "ranks" => padSum(d + 1, apply(chosen, l -> l#"ranks"))
            }))
    )

latticeModuleOverS = (G, L, R) -> (
    n := numColumns G#"matrix";
    x := gens R;
    good := L#"goodFaces";
    V := L#"V";
    lower := set flatten apply(good, F -> subsets F);
    nonfaces := unique flatten apply(toList lower, F -> apply(select(V, v -> not member(v, F)), v -> sort append(F, v)));
    minimalNonfaces := select(nonfaces, F -> not lower#?F and all(F, v -> lower#?(delete(v, F))));
    mono := F -> product(F, v -> x#v);
    IK := ideal(apply(minimalNonfaces, mono) | {0_R});
    minimalGood := select(good, F -> not any(good, H -> H != F and isSubset(H, F)));
    J := ideal(apply(minimalGood, mono) | {0_R});
    prune subquotient(gens(J + IK), gens IK)
    )

termList = f -> apply(terms f, t -> {first exponents t, leadCoefficient t})

canonicalBasis = (I, B) -> (
    if I == ideal(0_B) then return {};
    g := flatten entries gens gb I;
    g = select(g, f -> f != 0);
    g = apply(g, f -> f / leadCoefficient f);
    g = apply(sort apply(g, f -> {leadMonomial f, f}), last);
    apply(g, termList)
    )

minorsIdeal = (k, M, B) -> if k <= 0 then ideal(1_B) else if k > min(numRows M, numColumns M) then ideal(0_B) else minors(k, M)

columnEntry = (x, R, m) -> (
    if instance(x, String) or instance(x, ZZ) or instance(x, QQ) then return (parseRational x)_R;
    f := 0_R;
    scan(x, tm -> (
        if #tm != 2 then gkzInvalid "a term must be a pair {exponents, coefficient}";
        ex := tm#0;
        if #ex != m then gkzInvalid("an exponent vector has length " | toString(#ex) | " instead of " | toString m);
        if any(ex, k -> not instance(k, ZZ) or k < 0) then gkzInvalid "exponents must be nonnegative integers";
        f = f + (parseRational(tm#1))_R * product(m, i -> (R_i)^(ex#i))));
    f
    )

positiveCompositions = (total, k) -> if k == 0 then (if total == 0 then {{}} else {}) else if k == 1 then (if total >= 1 then {{total}} else {}) else flatten apply(toList(1 .. total - k + 1), a -> apply(positiveCompositions(total - a, k - 1), c -> prepend(a, c)))

columnJumpIdeals = {NVariables => null} >> opts -> args -> (
    (rows, faces, s, t, p, D) := args;
    checkDegrees(p, D);
    if not instance(s, ZZ) or not instance(t, ZZ) then gkzInvalid "the interval endpoints must be integers";
    m := opts.NVariables;
    if m === null or not instance(m, ZZ) or m < 1 then gkzInvalid "NVariables must be a positive integer";
    if #rows == 0 then gkzInvalid "there are no forms";
    if #(unique apply(rows, r -> #r)) != 1 then gkzInvalid "rows of the columns have different lengths";
    u := getSymbol "u";
    R := QQ(monoid[u_1..u_m]);
    e := #rows;
    n := #(rows#0);
    X := matrix apply(rows, r -> apply(r, x -> columnEntry(x, R, m)));
    if not (-1 <= s and s <= t and t <= e) then gkzInvalid("interval (" | toString s | ", " | toString t | "] is outside -1 <= s <= t <= e = " | toString e);
    if not (0 <= p and p < D and D <= e) then gkzInvalid "the degrees must satisfy 0 <= p < D <= e";
    fs := unique apply(faces, F -> (
        G := sort toList F;
        if #(unique G) != #G then gkzInvalid("face " | toString G | " repeats a vertex");
        if any(G, v -> not instance(v, ZZ) or v < 0 or v >= n) then gkzInvalid("face " | toString G | " has a vertex outside 0.." | toString(n - 1));
        G));
    faceSet := set fs;
    scan(fs, G -> scan(subsets G, F -> if faceSet#?F then scan(G, v -> (
        if not member(v, F) and not faceSet#?(sort append(F, v)) then
            gkzInvalid("the good faces are not order-convex at " | toString F | " in " | toString G)))));
    birth := new HashTable from apply(fs, G -> G => min apply(select(subsets G, F -> faceSet#?F), F -> #F));
    rel := select(fs, G -> s < birth#G and birth#G <= t);
    relSet := set rel;
    maximal := select(rel, F -> #F > 0 and not any(rel, G -> G != F and isSubset(F, G)));
    split := apply(sort maximal, F -> (
        if binomial(e, #F) > 200000 then error "GKZSeries: resource limit: a split ideal needs more than 200000 minors";
        I := minors(#F, X_F);
        if I == ideal(0_R) then gkzInvalid("the columns of face " | toString F | " are dependent for every value of the parameters");
        {F, canonicalBasis(I, R)}));
    basisOf := q -> (
        deg := D - q;
        mons := flatten apply(rel, F -> apply(positiveCompositions(deg, #F), c -> (
            a := new MutableList from n:0;
            scan(#F, i -> a#(F#i) = c#i);
            toList a)));
        flatten apply(subsets(e, q), I -> apply(mons, a -> (a, I))));
    src := basisOf(p + 1);
    dst := basisOf p;
    idx := new HashTable from apply(#dst, k -> dst#k => k);
    M := mutableMatrix(R, #dst, #src);
    scan(#src, col -> (
        (a, I) := src#col;
        scan(#I, pos -> (
            sgn := if odd pos then -1 else 1;
            J := drop(I, {pos, pos});
            i := I#pos;
            scan(n, v -> (
                c := X_(i, v);
                if c != 0 then (
                    b := replace(v, a#v + 1, a);
                    if relSet#?(select(n, w -> b#w > 0)) then (
                        r := idx#(b, J);
                        M_(r, col) = M_(r, col) + sgn * c))))))));
    delta := matrix M;
    rho := if #dst == 0 or #src == 0 then 0 else rank delta;
    nr := #select(numRows delta, i -> any(numColumns delta, c -> delta_(i, c) != 0));
    nc := #select(numColumns delta, c -> any(numRows delta, i -> delta_(i, c) != 0));
    unitBasis := {{{toList(m:0), 1_QQ}}};
    ideals := {};
    if m == 1 and rho > 0 then (
        diag := smithNormalForm(delta, ChangeMatrix => {false,false}, KeepZeroes => false);
        if numRows diag != rho or numColumns diag != rho then error "GKZSeries: internal check failed: the Smith form has the wrong rank";
        factors := new MutableList from rho:0_R;
        scan(rho, i -> (
            d := diag_(i, i);
            if d == 0 or any(rho, j -> j != i and diag_(i, j) != 0) then error "GKZSeries: internal check failed: the Smith form is not diagonal";
            scan(i, j -> (
                h := gcd(factors#j, d);
                d = (d // h) * factors#j;
                factors#j = h));
            factors#i = d));
        g := 1_R;
        scan(rho, i -> (
            g = g * (factors#i / leadCoefficient(factors#i));
            ideals = prepend({rho - i, {termList g}}, ideals))))
    else scan(rho, j -> (
        k := rho - j;
        if j > 0 and (last last ideals) === unitBasis then ideals = append(ideals, {j + 1, unitBasis})
        else (
            if binomial(nr, k) * binomial(nc, k) > 200000 then
                error("GKZSeries: resource limit: the ideal of " | toString k | "-minors needs more than 200000 minors");
            ideals = append(ideals, {j + 1, canonicalBasis(minorsIdeal(k, delta, R), R)}))));
    orders := if m == 1 then apply(ideals, x -> (
        B := x#1;
        if #B != 1 then error "GKZSeries: internal check failed: an ideal of one variable is not principal";
        min apply(B#0, tm -> (tm#0)#0))) else null;
    new HashTable from {"nvariables" => m, "interval" => {s, t}, "p" => p, "D" => D, "genericRank" => rho,
        "ideals" => ideals, "splitIdeals" => split, "orders" => orders}
    )

vanishesAt = (B, x) -> all(B, f -> sum(f, tm -> tm#1 * product(#x, i -> (x#i)^((tm#0)#i))) == 0)

rankDrop = (J, point) -> (
    x := apply(point, parseRational);
    if #x != J#"nvariables" then gkzInvalid("the point has " | toString(#x) | " coordinates instead of " | toString J#"nvariables");
    scan(J#"splitIdeals", FB -> if vanishesAt(FB#1, x) then gkzInvalid("the columns of face " | toString(FB#0) | " are dependent at this point"));
    #select(J#"ideals", jb -> vanishesAt(jb#1, x))
    )

jumpIdeals = method()
jumpIdeals GKZSystem := G -> (
    if G#"cache"#?"jumpIdeals" then return G#"cache"#"jumpIdeals";
    if not G#"consistent" then gkzInvalid "the Euler equations are inconsistent: there are no exponent lattices";
    AQ := sub(G#"matrix", QQ);
    d := numRows AQ;
    n := numColumns AQ;
    s := getSymbol "s";
    y := getSymbol "y";
    R := QQ(monoid[s_0..s_(n - 1)]);
    B := QQ(monoid[y_0..y_(d - 1), MonomialOrder => GRevLex]);
    f := map(R, B, apply(d, i -> sum(n, j -> AQ_(i, j) * R_j)));
    pushed := apply(G#"lattices", L -> pushForward(f, latticeModuleOverS(G, L, R)));
    total := if #pushed == 0 then B^0 else directSum pushed;
    C := res(total, LengthLimit => d + 1);
    ranks := apply(d + 1, p -> rank C_p);
    if ranks != eulerKoszulRanks G then error "GKZSeries: internal check failed: the ranks of the resolution differ from the Euler-Koszul ranks";
    betti := flatten apply(d + 1, p -> (
        degs := apply(degrees C_p, first);
        apply(sort unique degs, D -> {p, D, #select(degs, x -> x == D)})));
    kos := new MutableHashTable;
    scan(G#"lattices", L -> scan(pairs koszulDimensions(L#"module"), (k, v) -> kos#k = (if kos#?k then kos#k else 0) + v));
    if sort betti != sort apply(pairs kos, kv -> {kv#0#0, kv#0#1, kv#1}) then
        error "GKZSeries: internal check failed: the graded Betti numbers differ from the Koszul homology";
    vol := G#"volume";
    rho := {};
    prev := 0;
    scan(d + 1, p -> (x := if p == 0 then ranks#0 - vol else ranks#p - prev; rho = append(rho, x); prev = x));
    if any(rho, x -> x < 0) or last rho != 0 then error "GKZSeries: internal check failed: generic ranks";
    phi := p -> if p < 1 then map(B^0, C_0, 0) else C.dd_p;
    Is := new MutableHashTable;
    Js := new MutableHashTable;
    for p from 0 to d do (
        nxt := if p < d then C.dd_(p + 1) else map(C_p, B^0, 0);
        for j from 1 to rho#p do Is#(p, j) = canonicalBasis(minorsIdeal(rho#p - j + 1, nxt, B), B);
        both := nxt ++ phi p;
        for k from 1 to ranks#p do Js#(p, k) = canonicalBasis(minorsIdeal(ranks#p - k + 1, both, B), B));
    result := new HashTable from {
        "variables" => G#"rows", "betti" => betti, "genericRanks" => rho,
        "differentials" => apply(toList(1..d), p -> C.dd_p),
        "I" => new HashTable from Is, "J" => new HashTable from Js
        };
    G#"cache"#"jumpIdeals" = result;
    result
    )

beginDocumentation()

doc ///
Key
  GKZSeries
Headline
  formal series solutions of A-hypergeometric systems
Description
  Text
    The package computes, in exact arithmetic and for every rational parameter, resonant or not, the exponent
    lattices of a homogeneous GKZ system H_A(beta) with respect to a generic weight w, the relative face modules
    of the lattices, the distribution of the logarithmic degrees of all coefficients, bases of formal series
    solutions, the holonomic rank, the ranks of all Euler-Koszul homology modules and the structure of the rank
    jumps. The mathematics follows [HG] R. Nakano, Logarithmic series solutions and rank jumps of homogeneous
    A-hypergeometric systems, GKZSeries-papers, tag v1 (commit 007bdc8),
    https://github.com/NAKANORyunosuke/GKZSeries-papers/tree/007bdc8e6fc882da8b592709bda2360a47fe681d;
    theorem numbers in the headlines refer to [HG]. [VK] is the second paper of the same tag, Variation of the
    columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems.
    The manual docs/manual.md of the package directory describes the algorithms, the
    validation, benchmarks and limitations.
  Example
    G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
    gkzRank G
    rankJump G
    logarithmicProfile G
    eulerKoszulRanks G
///

doc ///
Key
  RelativeFaceModule
Headline
  the type of relative face modules
Description
  Text
    A relative face module N = C[K, L] of one exponent lattice, given by projected columns and good faces.
///

doc ///
Key
  relativeFaceModule
Headline
  the relative face module of projected columns and good faces
Usage
  N = relativeFaceModule(columns, goodFaces, NVertices => n)
Description
  Text
    The columns must have full row rank, the columns of each good face must be independent and the good faces must be order-convex.
///

doc ///
Key
  NVertices
Headline
  the number of vertices of a relative face module
Description
  Text
    An option of relativeFaceModule, required when there are no forms.
///

doc ///
Key
  Backend
Headline
  the method for the interval homology
Description
  Text
    An option of intervalHomology: "support" (default, the subcomplex of [VK] Lemma 3.5), "direct" (the whole Koszul complex), "link" or "cycles" ([VK] Theorem 3.3, Corollary 3.4 and Proposition 4.4).
///

doc ///
Key
  NVariables
Headline
  the number of parameters of a column variation
Description
  Text
    An option of columnJumpIdeals.
///

doc ///
Key
  parseRational
Headline
  an exact rational number from a string
Usage
  parseRational "-3/4"
Description
  Text
    Floating-point numbers are refused.
///

doc ///
Key
  nforms
Headline
  the number e of forms of a relative face module
Usage
  nforms N
///

doc ///
Key
  goodFaces
Headline
  the good faces of a relative face module
Usage
  goodFaces N
///

doc ///
Key
  faceBirths
Headline
  the births of the good faces
Usage
  faceBirths N
Description
  Text
    [HG] Lemma 3.1.
///

doc ///
Key
  minimalGoodFaces
Headline
  the minimal good faces
Usage
  minimalGoodFaces N
Description
  Text
    [HG] Lemma 3.1 and Remark 3.5.
///

doc ///
Key
  intervalHomology
Headline
  the dimension c_p(s,t;D) of H_p(Theta; N_t/N_s)_D
Usage
  intervalHomology(N, s, t, p, D, Backend => "support")
Description
  Text
    The backends "link" and "cycles" follow [VK] Theorem 3.3, Corollary 3.4 and Proposition 4.4; the cycles backend refuses more than 14 independent cycles.
///

doc ///
Key
  cycleCount
Headline
  the number of independent cycles of the cycles backend
Usage
  cycleCount(N, s, t, p, D)
Description
  Text
    The cycles backend of intervalHomology refuses a cell when this number exceeds 14.
///

doc ///
Key
  intervalHomologyTable
Headline
  all nonzero numbers c_p(s,t;D)
Usage
  intervalHomologyTable N
///

doc ///
Key
  quotientDimensions
Headline
  the numbers h_r(D)
Usage
  quotientDimensions N
Description
  Text
    [HG] Theorem 1.1.
///

doc ///
Key
  logarithmicProfile
Headline
  the coefficients of the generating function P(t) of the logarithmic degrees
Usage
  logarithmicProfile N
  logarithmicProfile G
Description
  Text
    [HG] Theorem 1.1.
///

doc ///
Key
  cumulativeDimensions
Headline
  the cumulative numbers C_q
Usage
  cumulativeDimensions N
Description
  Text
    [HG] Theorem 1.1.
///

doc ///
Key
  logarithmFreeDimension
Headline
  the dimension of the solutions without logarithms
Usage
  logarithmFreeDimension N
Description
  Text
    [HG] Remark 3.5.
///

doc ///
Key
  solutionDimension
Headline
  the number P(1)
Usage
  solutionDimension N
Description
  Text
    [HG] Theorem 1.1.
///

doc ///
Key
  koszulDimensions
Headline
  the dimensions of H_p(Theta; N)_D
Usage
  koszulDimensions N
Description
  Text
    [HG] Theorem 4.5.
///

doc ///
Key
  eulerKoszulRanks
Headline
  the ranks of the Euler-Koszul homology
Usage
  eulerKoszulRanks N
  eulerKoszulRanks G
Description
  Text
    [HG] Theorem 4.5 and Corollary 5.3.
///

doc ///
Key
  imageRankDirect
Headline
  the rank R_p(s,t;D) by direct linear algebra
Usage
  imageRankDirect(N, p, s, t, D)
///

doc ///
Key
  spectralSequenceData
Headline
  the spectral sequence of the filtration by births
Usage
  spectralSequenceData(N, Verify => false)
  spectralSequenceData G
Description
  Text
    For a GKZ system, the data of all lattices with the cancellation pages and the surviving coefficient images ([HG] Corollary 5.4).
///

doc ///
Key
  GKZSystem
Headline
  the type of GKZ systems
Description
  Text
    The data of (A, beta, w) computed by gkzSystem.
///

doc ///
Key
  ExponentLattice
Headline
  the type of exponent lattices
Description
  Text
    Keys: label, lambda, U, V, eta, simplexCount, goodFaces, module, simplices (the facets that give the lattice with their indices).
///

doc ///
Key
  gkzSystem
Headline
  the GKZ system of (A, beta, w) with all preprocessing
Usage
  G = gkzSystem(A, beta, w)
Description
  Text
    A is an integer matrix whose row space contains (1,...,1); beta and w are exact rationals; w must be generic ([HG] Lemma 2.1).
///

doc ///
Key
  GKZPreprocessing
Headline
  the type of the data of (A, w) shared by GKZ systems
Description
  Text
    The part of the construction of gkzSystem that depends only on A and w: the independent rows, the toric ideal, the initial ideal, the regular triangulation, the normalized volume and the residue classes of each maximal simplex.
///

doc ///
Key
  gkzPreprocess
  (gkzPreprocess, List, List)
  (gkzSystem, GKZPreprocessing, List)
Headline
  the data of (A, w) for the GKZ systems of several parameters
Usage
  P = gkzPreprocess(A, w)
  G = gkzSystem(P, beta)
Description
  Text
    gkzSystem(P, beta) equals gkzSystem(A, beta, w) and does not compute the toric ideal or the triangulation again. Nothing is cached elsewhere: dropping P releases the data.
///

doc ///
Key
  systemRank
Headline
  the rank d of A
Usage
  systemRank G
///

doc ///
Key
  isConsistent
Headline
  whether the Euler equations are consistent
Usage
  isConsistent G
Description
  Text
    True when every rational row vector c with cA = 0 satisfies c beta = 0. Otherwise the Euler operators of all rows generate the unit ideal, the solution space is zero, there are no exponent lattices, and beta restricted to the independent rows is not used.
///

doc ///
Key
  triangulation
Headline
  the maximal faces of the regular triangulation
Usage
  triangulation G
Description
  Text
    [HG] Section 2.1.
///

doc ///
Key
  initialIdeal
Headline
  the initial ideal of the toric ideal
Usage
  initialIdeal G
Description
  Text
    [HG] Lemma 2.1.
///

doc ///
Key
  toricIdeal
Headline
  the toric ideal
Usage
  toricIdeal G
///

doc ///
Key
  normalizedVolume
Headline
  the normalized volume
Usage
  normalizedVolume G
///

doc ///
Key
  simplexIndices
Headline
  the facets of the triangulation with their lattice indices
Usage
  simplexIndices G
Description
  Text
    The index of a facet sigma is [ZZA : ZZA_sigma], computed as the number of residue classes; the sum is normalizedVolume G.
///

doc ///
Key
  exponentLattices
Headline
  the exponent lattices
Usage
  exponentLattices G
Description
  Text
    [HG] Lemma 2.2.
///

doc ///
Key
  relativeFaceModules
Headline
  the relative face modules of the lattices
Usage
  relativeFaceModules G
///

doc ///
Key
  gkzRank
Headline
  the holonomic rank
Usage
  gkzRank G
Description
  Text
    [HG] Theorem 1.1.
///

doc ///
Key
  rankJump
Headline
  the rank jump
Usage
  rankJump G
Description
  Text
    For consistent Euler equations, the holonomic rank minus the normalized volume, the rank jump of [HG] Corollary 5.3 and Corollary 5.4; it is nonnegative, and a negative value is an internal check failure. For inconsistent Euler equations there are no lattices, the solution space is zero, and the value is 0, the sum of the empty lattice contributions; isConsistent G tells this case apart from a consistent system without a rank jump.
///

doc ///
Key
  SeriesBasisElement
Headline
  the type of elements of series bases
///

doc ///
Key
  seriesBasis
Headline
  a basis of the formal series solutions
Usage
  seriesBasis G
Description
  Text
    [HG] Propositions 2.5 and 3.4.
///

doc ///
Key
  seriesCoefficient
Headline
  the coefficient of an exponent, a polynomial in the logarithms
Usage
  seriesCoefficient(S, v)
///

doc ///
Key
  seriesInBox
Headline
  the terms whose exponents lie in a box
Usage
  seriesInBox(S, lower, upper)
Description
  Text
    All terms {v, c} with lower <= v <= upper coordinatewise, computed by imposing the box inequalities before enumerating lattice points.
///

doc ///
Key
  truncatedSeries
Headline
  the terms of weight at most K
Usage
  truncatedSeries(S, K)
///

doc ///
Key
  checkSeries
Headline
  substitution of a truncated series into the equations
Usage
  checkSeries(S, K)
///

doc ///
Key
  checkBasisIndependence
Headline
  linear independence of the series basis
Usage
  checkBasisIndependence G
///

doc ///
Key
  leadingGroups
Headline
  the groups of leading terms
Usage
  leadingGroups G
Description
  Text
    [HG] Proposition 3.6. A support is realized, and its lowest points are actual exponents, when some series has a term of least weight at a lowest point of its stratum ([HG] Section 6.2, first paragraph). For a weight that is generic with respect to the lattice these agree with the exponents in the sense of [SST] by Okuyama (arXiv:2609.02449v3, Theorem 7.11 (2)); for other weights, lowest points of several strata may share the least weight.
  Text
    Every group of every realized support is listed, including groups whose leading coefficient spaces are zero. This needs the lowest points of all strata, which are computed on the first call and kept with the system.
///

doc ///
Key
  actualExponents
Headline
  the actual exponents
Usage
  actualExponents G
Description
  Text
    See leadingGroups for the definition. The computation uses only the fake exponents whose negative support is a good face: such a point is actual exactly when the monomial of its negative support is not in the submodule generated by the fake exponents of strictly smaller weight, in the degree of its negative support. The strata of the other supports are not computed.
///

doc ///
Key
  leadingLogarithmicProfile
Headline
  the generating function of the logarithmic degrees of the leading coefficients
Usage
  leadingLogarithmicProfile G
Description
  Text
    [HG] Proposition 3.6. The filtration is taken over the keys (weight, cardinality of the negative support) of the fake exponents whose negative support is a good face; the dimensions are differences of Hilbert functions of quotient rings. The strata of the other supports are not computed.
///

doc ///
Key
  jointLogarithmicProfile
Headline
  the joint distribution of the leading and full logarithmic degrees
Usage
  jointLogarithmicProfile G
Description
  Text
    Computed from the fake exponents as in leadingLogarithmicProfile.
///

doc ///
Key
  fakeIndicialIdeal
Headline
  generators of the fake indicial ideal
Usage
  fakeIndicialIdeal G
Description
  Text
    In the variables s_0, ..., s_(n-1) standing for theta_j: the linear forms sum_j a_ij s_j - beta_i, then the distractions of the minimal generators of initialIdeal G in their order ([SST] Section 3.1). The zeros are the fake exponents. When the Euler equations are inconsistent, the Euler operators of all rows generate the unit ideal, and the list is the single generator 1.
///

doc ///
Key
  fakeExponents
Headline
  the fake exponents
Usage
  fakeExponents G
Description
  Text
    [SST] Theorem 3.2.10. When initialIdeal G is squarefree, the standard pairs are the pairs (0, sigma) for the maximal simplices sigma, and the fake exponents are computed as the solutions supported on sigma without computing the standard pairs. Every fake exponent v satisfies A v = beta on all rows of the input matrix; this is checked. When the Euler equations are inconsistent, the list is empty; the standard pairs do not depend on beta and are the same as for consistent systems.
///

doc ///
Key
  unrealizedFakeExponents
Headline
  the fake exponents that are not actual
Usage
  unrealizedFakeExponents G
Description
  Text
    See leadingGroups for the definition. Computed with actualExponents.
///

doc ///
Key
  canonicalBase
Headline
  the base points of the lattices
Usage
  canonicalBase G
Description
  Text
    In each lattice, the lexicographically least point of least weight among the fake exponents whose negative support is a good face. It equals the lexicographically least point of least weight among the lowest points of the realized strata, and the strata are not computed.
///

doc ///
Key
  coefficientModules
Headline
  bases of the leading coefficient spaces
Usage
  coefficientModules G
Description
  Text
    One entry for every group of leadingGroups, including the groups whose spaces are zero.
///

doc ///
Key
  seriesString
Headline
  a truncated series as a string
Usage
  seriesString(S, K)
///

doc ///
Key
  latticeContributions
Headline
  the contributions of the lattices to the rank jump
Usage
  latticeContributions G
Description
  Text
    [HG] Lemma 5.1 and Corollary 5.4. For consistent Euler equations, the sum of the excesses and the alternating sum of the higher Euler-Koszul ranks are checked against rankJump G. For inconsistent Euler equations there are no lattices, the list is empty, and these identities are not checked.
///

doc ///
Key
  parameterNeighborhood
Headline
  the neighborhood of the parameter and its links
Usage
  parameterNeighborhood G
Description
  Text
    [HG] Lemma 5.9, Theorem 5.10 and Corollary 5.11.
///

doc ///
Key
  nearbyParameter
Headline
  the profile and ranks at beta + eta
Usage
  nearbyParameter(G, eta, Verify => false)
Description
  Text
    [HG] Theorem 5.10.
///

doc ///
Key
  jumpIdeals
Headline
  the jump ideals of the parameter
Usage
  jumpIdeals G
Description
  Text
    [HG] Lemma 5.7 and Corollary 5.8. No radical is taken.
///

doc ///
Key
  columnJumpIdeals
Headline
  the jump ideals of a column variation
Usage
  columnJumpIdeals(columns, faces, s, t, p, D, NVariables => m)
Description
  Text
    [VK] Theorem 4.5, Corollaries 4.8 and 4.9. Ideals of minors of the Koszul differential over QQ[u]; no radical is taken. The key splitIdeals gives the ideals of maximal minors of the maximal faces of the interval, which suffice for the hypothesis of [VK] by [VK] Remark 3.1.
///

doc ///
Key
  rankDrop
Headline
  the drop of the rank of the differential at a point
Usage
  rankDrop(J, point)
///

doc ///
Key
  [intervalHomology, Backend]
Headline
  the method for the interval homology
Description
  Text
    "support" (default), "direct", "link" or "cycles".
///

doc ///
Key
  [relativeFaceModule, NVertices]
Headline
  the number of vertices
Description
  Text
    Required when there are no forms.
///

doc ///
Key
  [columnJumpIdeals, NVariables]
Headline
  the number of parameters
Description
  Text
    The entries of the columns are polynomials in this many parameters.
///

doc ///
Key
  [spectralSequenceData, Verify]
Headline
  compare the formula for R_p with direct linear algebra
///

doc ///
Key
  [nearbyParameter, Verify]
Headline
  compare the formula of [HG] Theorem 5.10 with the direct computation
///

TEST ///
G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"5","1","1","4"})
assert(normalizedVolume G == 4)
assert(triangulation G == {{0,1},{1,2},{2,3}})
assert(simplexIndices G == {{{0,1},1},{{1,2},2},{{2,3},1}})
assert(gkzRank G == 5)
assert(rankJump G == 1)
///

TEST ///
G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
assert(triangulation G == {{0,1},{1,3}})
assert(simplexIndices G == {{{0,1},1},{{1,3},3}})
///

TEST ///
G = gkzSystem({{1,1,1},{0,0,1}}, {"1/2","1/3"}, {"1","0","0"})
assert(gkzRank G == 1)
assert(triangulation G == {{1,2}})
assert(fakeExponents G == {{0_QQ, 1/6, 1/3}})
///

TEST ///
G = gkzSystem({{1,1,1,1,1,1},{0,1,2,3,4,5}}, {"0","0"}, {"0","1","3","7","15","31"})
assert(normalizedVolume G == 5)
assert(gkzRank G == 5)
assert(eulerKoszulRanks G == {5,0,0})
///
