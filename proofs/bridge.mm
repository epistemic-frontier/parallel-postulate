  ${
    $d P a b s t u v x y z $.
    $d I a b c u v x y z $.
    $d D a b c u v x y z $.
    $d Z a b $.
    $d Y a b $.
    $d X a b $.
    $d V a b $.
    $d U a b $.
    $d I a b s t u v x y z $.
    $d P a b c u v x y z $.
    ppmdiff.p $e |- P e. _V $.
    ppmdiff.d $e |- D e. _V $.
    ppmdiff.i $e |- I e. _V $.
    ppmdiff.a1 $e |- A. x e. P A. y e. P ( x D y ) = ( y D x ) $.
    ppmdiff.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x
      = y ) $.
    ppmdiff.a6 $e |- A. x e. P A. y e. P ( y e. ( x I x ) -> x = y ) $.
    ppmdiff.a7 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. v e. P ( ( u e.
      ( x I z ) /\ v e. ( y I z ) ) -> E. a e. P ( a e. ( u I y ) /\ a e. ( v I
      x ) ) ) $.
    ppmdiff.a11 $e |- A. s e. ~P P A. t e. ~P P ( E. a e. P A. x e. s A. y e. t
      x e. ( a I y ) -> E. b e. P A. x e. s A. y e. t b e. ( x I y ) ) $.
    ppmdiff.a5 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. a e. P A. b e.
      P A. c e. P A. v e. P ( ( ( x =/= y /\ y e. ( x I z ) /\ b e. ( a I c ) )
      /\ ( ( ( x D y ) = ( a D b ) /\ ( y D z ) = ( b D c ) ) /\ ( ( x D u ) =
      ( a D v ) /\ ( y D u ) = ( b D v ) ) ) ) -> ( z D u ) = ( c D v ) ) $.
    ppmdiff.a4 $e |- A. x e. P A. y e. P A. a e. P A. b e. P E. z e. P ( y e. (
      x I z ) /\ ( y D z ) = ( a D b ) ) $.
    ppmdiff.x $e |- X e. P $.
    ppmdiff.y $e |- Y e. P $.
    ppmdiff.z $e |- Z e. P $.
    ppmdiff.u $e |- U e. P $.
    ppmdiff.v $e |- V e. P $.
    ppmdiff.xu $e |- U e. ( X I V ) $.
    ppmdiff.yu $e |- U e. ( Y I Z ) $.
    ppmdiff.ne $e |- X =/= U $.
    ppmdiff.no $e |- -. E. a e. P E. b e. P ( Y e. ( X I a ) /\ Z e. ( X I b )
      /\ V e. ( a I b ) ) $.
    $( Combine the explicit structure constructor with the five-point
      refutation. This inference still requires both the neutral axioms for P,
      D, I and the five-point obstruction. $)
    ppmdiff $p |- ( TarskiG \ TarskiGE ) =/= (/) $=
      wtru cstrkg cstrkge cdif c0 wne tru wtru cP cU cnx cbs cfv cP cop cnx cds
        cfv cD cop cnx citv cfv cI cop ctp cnx clng cfv vx vy cP cP vx cv csn
        cdif vz cv vx cv vy cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx
        cv vz cv cI co wcel w3o vz cP crab cmpo cop csts co cI cV cX cY cZ va
        vb cD cP cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp
        cnx clng cfv vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel vx
        cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab
        cmpo cop csts co cI vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co
        wcel vx cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz
        cP crab cmpo cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop
        ctp ppmdiff.p cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop
        ctp eqid cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp
        cnx clng cfv vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel vx
        cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab
        cmpo cop csts co eqid ppmbase cD cP cnx cbs cfv cP cop cnx cds cfv cD
        cop cnx citv cfv cI cop ctp cnx clng cfv vx vy cP cP vx cv csn cdif vz
        cv vx cv vy cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx cv vz
        cv cI co wcel w3o vz cP crab cmpo cop csts co cI vx vy cP cP vx cv csn
        cdif vz cv vx cv vy cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx
        cv vz cv cI co wcel w3o vz cP crab cmpo cnx cbs cfv cP cop cnx cds cfv
        cD cop cnx citv cfv cI cop ctp ppmdiff.i cnx cbs cfv cP cop cnx cds cfv
        cD cop cnx citv cfv cI cop ctp eqid cnx cbs cfv cP cop cnx cds cfv cD
        cop cnx citv cfv cI cop ctp cnx clng cfv vx vy cP cP vx cv csn cdif vz
        cv vx cv vy cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx cv vz
        cv cI co wcel w3o vz cP crab cmpo cop csts co eqid ppmitv cX cP wcel
        wtru ppmdiff.x a1i cY cP wcel wtru ppmdiff.y a1i cZ cP wcel wtru
        ppmdiff.z a1i cU cP wcel wtru ppmdiff.u a1i cV cP wcel wtru ppmdiff.v
        a1i cU cX cV cI co wcel wtru ppmdiff.xu a1i cU cY cZ cI co wcel wtru
        ppmdiff.yu a1i cX cU wne wtru ppmdiff.ne a1i cY cX va cv cI co wcel cZ
        cX vb cv cI co wcel cV va cv vb cv cI co wcel w3a vb cP wrex va cP wrex
        wn wtru ppmdiff.no a1i cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv
        cfv cI cop ctp cnx clng cfv vx vy cP cP vx cv csn cdif vz cv vx cv vy
        cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel
        w3o vz cP crab cmpo cop csts co cstrkg wcel wtru vx vy vz vv vu vt cD
        cP cI vs va vb vc ppmdiff.p ppmdiff.d ppmdiff.i ppmdiff.a1 ppmdiff.a3
        ppmdiff.a6 ppmdiff.a7 ppmdiff.a11 ppmdiff.a5 ppmdiff.a4 ppmraw a1i
        ppnegdiff ax-mp $.
  $}
