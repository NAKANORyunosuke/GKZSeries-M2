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
    result := new HashTable from {"ring" => R, "theta" => theta, "IK" => IK, "J" => gensUpTo};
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

checkInterval = (N, s, t) -> (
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

intervalHomology = {Backend => "direct"} >> opts -> args -> (
    (N, s, t, p, D) := args;
    checkInterval(N, s, t);
    if p < 0 or D < 0 or p > D then return 0;
    if opts.Backend =!= "direct" then (
        if not member(opts.Backend, {"link", "cycles"}) then gkzInvalid("unknown backend " | toString opts.Backend | "; use \"direct\", \"link\" or \"cycles\"");
        return backendHomology(N, s, t, p, D, opts.Backend));
    h := intervalDimensions(N, s, t);
    if h#?(p, D) then h#(p, D) else 0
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

cycleKernel = (N, data, z, D) -> (
    totals := data#"totals";
    if z < 0 or z >= #totals then return 0;
    total := totals#z;
    if total == 0 then return 0;
    Mz := if z < #(data#"M") then (data#"M")#z else map(QQ^0, QQ^total, 0);
    T := gens ker Mz;
    dimT := numColumns T;
    if D == 0 then return dimT;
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
    Cm := if #cons == 0 then map(QQ^0, QQ^(2 * nE), 0) else matrix(QQ, cons);
    Psi := gens ker Cm;
    prows := flatten apply(cuts, k -> {k, nE + k});
    projected := if #prows == 0 then map(QQ^0, QQ^(numColumns Psi), 0) else Psi^prows;
    picked := {};
    scan(numColumns projected, j -> if rank projected_(append(picked, j)) > #picked then picked = append(picked, j));
    P := projected_picked;
    ell := #picked;
    mu = mu + numColumns Psi - ell;
    if ell == 0 then return mu;
    x := getSymbol "x";
    S := QQ(monoid[x_0..x_(b - 1)]);
    xs := gens S;
    shift := map(S, S, apply(b, j -> xs#j + lambda#j));
    best := infinity;
    for c from 0 to ell // 2 do (
        rest := ell - 2 * c;
        scan(subsets(b, c), S2 -> (
            others := select(b, j -> not member(j, S2));
            if rest <= #others and c < best then scan(subsets(others, rest), S1 -> (
                Z := sum(subsets S1, A0 -> (
                    rows := flatten apply(b, j -> if member(j, S2) then {2 * j, 2 * j + 1} else if member(j, A0) then {2 * j} else if member(j, S1) then {2 * j + 1} else {});
                    (if odd(#A0) then -1 else 1) * det(P^rows) * product(A0, j -> xs#j)));
                if Z != 0 then (
                    W := shift(Z_S);
                    o := min apply(terms W, m -> first degree m);
                    if c + o < best then best = c + o))))));
    if best === infinity then error "GKZSeries: internal check failed: every cycle polynomial vanishes";
    mu + best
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
    cycleKernel(N, data, z, D) + cycleKernel(N, data, z - 1, D) - transferRankCount(N, data, z - 1, D)
    )

cval = (N, p, s, t, D) -> if p < 0 or s >= t then 0 else intervalHomology(N, s, t, p, D)

intervalHomologyTable = method()
intervalHomologyTable RelativeFaceModule := N -> (
    e := N#"e";
    out := new MutableHashTable;
    for s from -1 to e do for t from s + 1 to e do (
        h := intervalDimensions(N, s, t);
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
    h := intervalDimensions(N, -1, e);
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

laurentMonomial = (T, d, v) -> (
    k := max(0, - min v);
    (T_0)^k * product(d, i -> (T_(i + 1))^(v#i + k))
    )

semigroupMember = (G, S, eta) -> (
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
        J := ideal(T_0 * product(d, i -> T_(i + 1)) - 1) + ideal apply(m, j -> T_(d + 1 + j) - laurentMonomial(T, d, generators#j));
        gb J;
        G#"cache"#key = (T, J, d)
        );
    (TT, JJ, dd) := data;
    r := laurentMonomial(TT, dd, eta) % JJ;
    all(support r, v -> index v > dd)
    )

gkzSystem = method()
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
    d := rank Aq;
    if d == 0 then gkzInvalid "A has rank zero";
    consistent := rank(Aq | transpose matrix{b}) == d;
    rows := {};
    scan(numRows Aq, i -> if rank(Aq^(append(rows, i))) == #rows + 1 then rows = append(rows, i));
    A := lift(Aq^rows, ZZ);
    br := b_rows;
    if rank(Aq^rows || matrix{toList(n : 1_QQ)}) != d then gkzUnsupported "A is not homogeneous: (1,...,1) is not in the row space";
    shifted := apply(w, x -> x - min w);
    scale := lcm apply(shifted, denominator);
    wInt := apply(shifted, x -> lift(x * scale, ZZ));
    x := getSymbol "x";
    S := QQ(monoid[x_0..x_(n - 1), MonomialOrder => {Weights => wInt}]);
    lattice := gens ker A;
    binomial := u -> product(n, j -> (S_j)^(max(u#j, 0))) - product(n, j -> (S_j)^(max(- u#j, 0)));
    IA := if numColumns lattice == 0 then ideal(0_S) else saturate(ideal apply(numColumns lattice, k -> binomial flatten entries lattice_{k}), product gens S);
    GB := flatten entries gens gb IA;
    scan(GB, g -> if #(terms leadTerm(1, g)) != 1 then gkzUnsupported "the weight is not generic: in_w(I_A) is not a monomial ideal");
    inw := if #GB == 0 then monomialIdeal(0_S) else monomialIdeal apply(GB, g -> leadMonomial g);
    facets := if numColumns lattice == 0 then {toList(0..n - 1)} else apply(independentSets inw, m -> sort apply(support m, index));
    if any(facets, F -> #F != d) then error "GKZSeries internal error: a maximal face of rad(in_w(I_A)) does not have d elements";
    facets = sortFaces(facets, n);
    volume := if numColumns lattice == 0 then (
        abs(det sub(A, QQ)) / gcd flatten entries gens minors(d, A)
        ) else degree(S / IA);
    g := gcd flatten entries gens minors(d, A);
    if volume != sum(facets, F -> abs det A_F) // g then error "GKZSeries internal error: degree(S/I_A) differs from the sum over the triangulation";
    G := new GKZSystem from {
        "matrix" => A,
        "inputMatrix" => Aq,
        "inputBeta" => b,
        "beta" => br,
        "weight" => w,
        "rows" => rows,
        "consistent" => consistent,
        "initialIdeal" => inw,
        "toricIdeal" => IA,
        "facets" => facets,
        "volume" => lift(volume, ZZ),
        "cache" => new MutableHashTable
        };
    lattices := {};
    G#"indices" = apply(facets, F -> {F, lift(abs det A_F // g, ZZ)});
    if consistent then (
        found := new MutableHashTable;
        classCount := new MutableHashTable;
        AQ := sub(A, QQ);
        (DA, PA, QA) := smithNormalForm A;
        T := QA_(select(n, j -> DA_{j} != 0));
        Binv := inverse sub(A * T, QQ);
        scan(facets, sigma -> (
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
rankJump GKZSystem := G -> gkzRank G - G#"volume"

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

stratumPoints = (lambda, K, V, I, wk, bound) -> (
    m := numColumns K;
    n := #lambda;
    rowsH := append(stratumRows(lambda, K, V, I), {wk, bound});
    if m == 0 then return (if all(rowsH, r -> r#1 >= 0) then {lambda} else {});
    apply(integerPointsBySlices rowsH, cc -> apply(n, j -> lambda#j + sum(m, i -> K_(j, i) * cc#i)))
    )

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

monomialSupport = (V, a) -> select(#V, k -> a#k > 0)

degreeModuleData = (N, Q, JE, IK, D) -> (
    a := ambientData N;
    R := a#"ring";
    nv := N#"n";
    if nv == 0 then (
        one := {0, {}, 1_R};
        return new HashTable from {"monomials" => {one}, "chosen" => {one}, "nf" => (f -> {lift(f, QQ)}), "matrix" => matrix{{1_QQ}}, "std" => {1_R}, "dual" => new HashTable from {{} => {1_QQ}}});
    mons := select(flatten entries basis(D, R), mm -> N#"faceSet"#?(monomialSupport(toList(0..nv - 1), first exponents mm)));
    mons = apply(sort apply(mons, mm -> (
        ex := first exponents mm;
        {N#"birth"#(monomialSupport(toList(0..nv - 1), ex)), ex, mm})), t -> t);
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
    scan(L#"goodFaces", I -> (
        r := lowestPoints(G, L#"lambda", V, I);
        if r =!= null then lowest#I = r));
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
    a := ambientData N;
    IK := a#"IK";
    JE := (a#"J")(N#"e");
    R := a#"ring";
    Q := IK + ideal(flatten apply(N#"e", i -> apply(flatten entries gens JE, g -> (a#"theta")_(0, i) * g)) | {0_R});
    degrees := apply(N#"e" + 1, D -> degreeModuleData(N, Q, JE, IK, D));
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
canonicalBase GKZSystem := G -> apply(seriesData G, L -> L#"lambda")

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
    dualTable := deg#"dual";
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
    form := j -> if member(j, V) then R_(position(V, k -> k == j)) else (
        u := position(U, k -> k == j);
        sum(nv, k -> (L#"B")_(u, k) * R_k));
    T := if nv == 0 then R else (
        if not R.cache#?("truncation", deg0) then R.cache#("truncation", deg0) = R / (ideal gens R)^(deg0 + 1);
        R.cache#("truncation", deg0));
    formsKey := ("forms", deg0, U, V, entries L#"B");
    forms := if nv == 0 then apply(n, j -> sub(form j, T)) else (
        if not R.cache#?formsKey then R.cache#formsKey = apply(n, j -> sub(form j, T));
        R.cache#formsKey);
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
    scan(compositionsUpTo(n, deg0), alpha -> (
        p := unit * product(n, j -> (forms#j)^(alpha#j));
        q := part(deg0, lift(p, R));
        if nv == 0 then q = lift(p, R);
        vals := toList(nchosen:0_QQ);
        scan(terms(q * sI), tt -> (
            ex := first exponents leadMonomial tt;
            if dualTable#?ex then vals = vals + (leadCoefficient tt) * dualTable#ex));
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
    K := sum(n, j -> max(w#j * (lo#j - lam#j), w#j * (hi#j - lam#j)));
    if K < 0 then return {};
    select(truncatedSeries(S, K), t -> all(n, j -> lo#j <= t#0#j and t#0#j <= hi#j)))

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
    extent := max values L#"omega" - weightOf(w, L#"lambda");
    ts := truncatedSeries(S, extent + parseRational K0);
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
            chosen := {};
            H0 := hstar(D, upto ai);
            floor0 := hstar(D, upto(ai + 1));
            current := H0;
            scan(L#"degrees"#D#"monomials", c -> (
                supp := set apply(select(#V, k -> c#1#k > 0), k -> V#k);
                if current > floor0 and any(groups#ai, I -> isSubset(set I, supp)) then (
                    h := hstar(D, upto ai + ideal(apply(chosen, x -> x#2) | {c#2}));
                    if h < current then (current = h; chosen = append(chosen, c)))));
            space = append(space, apply(chosen, c -> apply(n, j -> if member(j, V) then c#1#(position(V, v -> v == j)) else 0)));
            if H0 - current != hstar(D, upto ai) - hstar(D, upto(ai + 1)) then error "GKZSeries internal error: the basis of a leading coefficient space has the wrong size";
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
actualExponents GKZSystem := G -> sort unique flatten apply(leadingGroups G, g -> apply(g#"exponents", v -> {g#"lattice", v}))

leadingLogarithmicProfile = method()
leadingLogarithmicProfile GKZSystem := G -> (
    len := systemRank G + 1;
    p := new MutableList from toList(len : 0);
    scan(leadingGroups G, g -> scan(g#"joint", t -> p#(t#0) = p#(t#0) + t#2));
    toList p
    )

jointLogarithmicProfile = method()
jointLogarithmicProfile GKZSystem := G -> (
    len := systemRank G + 1;
    M := mutableMatrix(ZZ, len, len);
    scan(leadingGroups G, g -> scan(g#"joint", t -> M_(t#0, t#1) = M_(t#0, t#1) + t#2));
    matrix M
    )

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
    linear := apply(numRows A, i -> sum(n, j -> A_(i, j) * R_j) - (G#"beta")#i);
    distractions := apply(flatten entries gens G#"initialIdeal", m -> (
        u := first exponents m;
        product(n, j -> product(u#j, k -> R_j - k))));
    linear | distractions)

fakeExponents = method()
fakeExponents GKZSystem := G -> (
    A := sub(G#"matrix", QQ);
    beta := G#"beta";
    n := numColumns A;
    sort unique flatten apply(standardPairs G, p -> (
        (a, sigma) := toSequence p;
        rhs := apply(numRows A, i -> beta#i - sum(n, j -> A_(i, j) * a#j));
        As := A_sigma;
        if #sigma > 0 and rank(As | transpose matrix{rhs}) != rank As then {}
        else if #sigma == 0 and any(rhs, x -> x != 0) then {}
        else (
            sol := if #sigma == 0 then {} else flatten entries solve(As, transpose matrix(QQ, {rhs}));
            {apply(n, j -> if member(j, sigma) then sol#(position(sigma, k -> k == j)) else (a#j)_QQ)})))
    )

unrealizedFakeExponents = method()
unrealizedFakeExponents GKZSystem := G -> (
    act := set apply(actualExponents G, last);
    select(fakeExponents G, v -> not act#?v)
    )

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
    out := apply(#(G#"lattices"), i -> contributionOf(i, (G#"lattices")#i#"module", (G#"lattices")#i#"simplexCount"));
    if sum(out, c -> c#"excess") != rankJump G then error "GKZSeries: internal check failed: the excesses do not add up to the rank jump";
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
    scan(rho, j -> (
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
    A-hypergeometric systems, GKZSeries-papers, tag v1, https://github.com/NAKANORyunosuke/GKZSeries-papers;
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
    An option of intervalHomology: "direct" (default), "link" or "cycles" ([VK] Theorem 3.3, Corollary 3.4 and Proposition 4.4).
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
  intervalHomology(N, s, t, p, D, Backend => "direct")
Description
  Text
    The backends "link" and "cycles" follow [VK] Theorem 3.3, Corollary 3.4 and Proposition 4.4; the cycles backend refuses more than 14 independent cycles.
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
    [HG] Corollary 5.4.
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
    All terms {v, c} with lower <= v <= upper coordinatewise, computed from truncatedSeries with the largest weight on the box.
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
    See leadingGroups for the definition.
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
    [HG] Proposition 3.6.
///

doc ///
Key
  jointLogarithmicProfile
Headline
  the joint distribution of the leading and full logarithmic degrees
Usage
  jointLogarithmicProfile G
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
    In the variables s_0, ..., s_(n-1) standing for theta_j: the linear forms sum_j a_ij s_j - beta_i, then the distractions of the minimal generators of initialIdeal G in their order ([SST] Section 3.1). The zeros are the fake exponents.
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
    [SST] Theorem 3.2.10.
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
    See leadingGroups for the definition.
///

doc ///
Key
  canonicalBase
Headline
  the base points of the lattices
Usage
  canonicalBase G
///

doc ///
Key
  coefficientModules
Headline
  bases of the leading coefficient spaces
Usage
  coefficientModules G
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
    [HG] Lemma 5.1 and Corollary 5.4.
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
    "direct" (default), "link" or "cycles".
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
