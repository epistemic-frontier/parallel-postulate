  ${
    ppmbase.p $e |- P e. _V $.
    ppmbase.w $e |- W = { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. ,
      <. ( Itv ` ndx ) , I >. } $.
    ppmbase.g $e |- G = ( W sSet <. ( LineG ` ndx ) , L >. ) $.
    $( Adding a LineG component preserves the base. $)
    ppmbase $p |- P = ( Base ` G ) $=
      cP cW cnx clng cfv cL cop csts co cbs cfv cG cbs cfv cP cW cbs cfv cW cnx
        clng cfv cL cop csts co cbs cfv cP cvv wcel cP cW cbs cfv wceq
        ppmbase.p cD cP cI cvv cW ppmbase.w trkgbas ax-mp cL cnx clng cfv cbs
        cW baseid cnx clng cfv cnx cbs cfv cnx clng cfv cnx cbs cfv wne cnx
        clng cfv cnx cplusg cfv wne cnx clng cfv cnx cbs cfv wne cnx clng cfv
        cnx cplusg cfv wne wa cnx clng cfv cnx cvsca cfv wne cnx clng cfv cnx
        cds cfv wne wa slotslnbpsd simpli simpli necomi setsnid eqtri cG cW cnx
        clng cfv cL cop csts co cbs ppmbase.g fveq2i eqtr4i $.
  $}

  ${
    ppmdist.d $e |- D e. _V $.
    ppmdist.w $e |- W = { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. ,
      <. ( Itv ` ndx ) , I >. } $.
    ppmdist.g $e |- G = ( W sSet <. ( LineG ` ndx ) , L >. ) $.
    $( Adding a LineG component preserves the distance invariant. $)
    ppmdist $p |- D = ( dist ` G ) $=
      cD cW cnx clng cfv cL cop csts co cds cfv cG cds cfv cD cW cds cfv cW cnx
        clng cfv cL cop csts co cds cfv cD cvv wcel cD cW cds cfv wceq
        ppmdist.d cD cP cI cvv cW ppmdist.w trkgdist ax-mp cL cnx clng cfv cds
        cW dsid cnx clng cfv cnx cds cfv cnx clng cfv cnx cvsca cfv wne cnx
        clng cfv cnx cds cfv wne cnx clng cfv cnx cbs cfv wne cnx clng cfv cnx
        cplusg cfv wne wa cnx clng cfv cnx cvsca cfv wne cnx clng cfv cnx cds
        cfv wne wa slotslnbpsd simpri simpri necomi setsnid eqtri cG cW cnx
        clng cfv cL cop csts co cds ppmdist.g fveq2i eqtr4i $.
  $}

  ${
    ppmitv.i $e |- I e. _V $.
    ppmitv.w $e |- W = { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. ,
      <. ( Itv ` ndx ) , I >. } $.
    ppmitv.g $e |- G = ( W sSet <. ( LineG ` ndx ) , L >. ) $.
    $( Adding a LineG component preserves the interval operation. $)
    ppmitv $p |- I = ( Itv ` G ) $=
      cI cW cnx clng cfv cL cop csts co citv cfv cG citv cfv cI cW citv cfv cW
        cnx clng cfv cL cop csts co citv cfv cI cvv wcel cI cW citv cfv wceq
        ppmitv.i cD cP cI cvv cW ppmitv.w trkgitv ax-mp cL cnx clng cfv citv cW
        itvid cnx clng cfv cnx citv cfv lngndxnitvndx necomi setsnid eqtri cG
        cW cnx clng cfv cL cop csts co citv ppmitv.g fveq2i eqtr4i $.
  $}

  ${
    ppmgex.g $e |- G = ( W sSet <. ( LineG ` ndx ) , L >. ) $.
    $( The upgraded structure is a set. $)
    ppmgex $p |- G e. _V $=
      cG cW cnx clng cfv cL cop csts co cvv ppmgex.g cW cnx clng cfv cL cop
        csts ovex eqeltri $.
  $}

  ${
    $d P x y $.
    ppmline.p $e |- P e. _V $.
    ppmline.w $e |- W = { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. ,
      <. ( Itv ` ndx ) , I >. } $.
    ppmline.g $e |- G = ( W sSet <. ( LineG ` ndx ) , L >. ) $.
    ppmline.l $e |- L = ( x e. P , y e. ( P \ { x } ) |-> { z e. P | ( z e. ( x
      I y ) \/ x e. ( z I y ) \/ y e. ( x I z ) ) } ) $.
    $( Compute the entire LineG operation from the interval operation. Its
      second domain excludes the first point. $)
    ppmline $p |- ( LineG ` G ) = ( x e. P , y e. ( P \ { x } ) |-> { z e. P |
      ( z e. ( x I y ) \/ x e. ( z I y ) \/ y e. ( x I z ) ) } ) $=
      cL cG clng cfv vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel vx
        cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab
        cmpo cL cW cnx clng cfv cL cop csts co clng cfv cG clng cfv cW cvv wcel
        cL cvv wcel cL cW cnx clng cfv cL cop csts co clng cfv wceq cW cnx cbs
        cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp cvv ppmline.w cnx
        cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop tpex eqeltri cL
        vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel vx cv vz cv vy
        cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab cmpo cvv
        ppmline.l vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel vx cv
        vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab
        ppmline.p cP vx cv csn ppmline.p difexi mpoex eqeltri cvv cL clng cvv
        cW lngid setsid mp2an cG cW cnx clng cfv cL cop csts co clng ppmline.g
        fveq2i eqtr4i ppmline.l eqtr3i $.
  $}

  ${
    $d P x y z $.
    $d I x y z $.
    $d D x y z $.
    ppmgc.p $e |- P = ( Base ` G ) $.
    ppmgc.d $e |- D = ( dist ` G ) $.
    ppmgc.i $e |- I = ( Itv ` G ) $.
    ppmgc.s $e |- G e. _V $.
    ppmgc.a1 $e |- A. x e. P A. y e. P ( x D y ) = ( y D x ) $.
    ppmgc.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x =
      y ) $.
    $( Symmetry and separation suffice for congruence. Equality supplies
      transitivity. $)
    ppmgc $p |- G e. TarskiGC $=
      cG cstrkgc wcel cG cvv wcel vx cv vy cv cD co vy cv vx cv cD co wceq vy
        cP wral vx cP wral vx cv vy cv cD co vz cv vz cv cD co wceq vx cv vy cv
        wceq wi vz cP wral vy cP wral vx cP wral wa ppmgc.s vx cv vy cv cD co
        vy cv vx cv cD co wceq vy cP wral vx cP wral vx cv vy cv cD co vz cv vz
        cv cD co wceq vx cv vy cv wceq wi vz cP wral vy cP wral vx cP wral
        ppmgc.a1 ppmgc.a3 pm3.2i vx vy vz cP cG cI cD ppmgc.p ppmgc.d ppmgc.i
        istrkgc mpbir2an $.
  $}

  ${
    $d P a b s t u v x y z $.
    $d I a b s t u v x y z $.
    $d D a b u v x y z $.
    ppmgb.p $e |- P = ( Base ` G ) $.
    ppmgb.d $e |- D = ( dist ` G ) $.
    ppmgb.i $e |- I = ( Itv ` G ) $.
    ppmgb.s $e |- G e. _V $.
    ppmgb.a6 $e |- A. x e. P A. y e. P ( y e. ( x I x ) -> x = y ) $.
    ppmgb.a7 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. v e. P ( ( u e. (
      x I z ) /\ v e. ( y I z ) ) -> E. a e. P ( a e. ( u I y ) /\ a e. ( v I x
      ) ) ) $.
    ppmgb.a11 $e |- A. s e. ~P P A. t e. ~P P ( E. a e. P A. x e. s A. y e. t x
      e. ( a I y ) -> E. b e. P A. x e. s A. y e. t b e. ( x I y ) ) $.
    $( The interval identities, inner Pasch and full set continuity give the
      order part. $)
    ppmgb $p |- G e. TarskiGB $=
      cG cstrkgb wcel cG cvv wcel vy cv vx cv vx cv cI co wcel vx cv vy cv wceq
        wi vy cP wral vx cP wral vu cv vx cv vz cv cI co wcel vv cv vy cv vz cv
        cI co wcel wa va cv vu cv vy cv cI co wcel va cv vv cv vx cv cI co wcel
        wa va cP wrex wi vv cP wral vu cP wral vz cP wral vy cP wral vx cP wral
        vx cv va cv vy cv cI co wcel vy vt cv wral vx vs cv wral va cP wrex vb
        cv vx cv vy cv cI co wcel vy vt cv wral vx vs cv wral vb cP wrex wi vt
        cP cpw wral vs cP cpw wral w3a ppmgb.s vy cv vx cv vx cv cI co wcel vx
        cv vy cv wceq wi vy cP wral vx cP wral vu cv vx cv vz cv cI co wcel vv
        cv vy cv vz cv cI co wcel wa va cv vu cv vy cv cI co wcel va cv vv cv
        vx cv cI co wcel wa va cP wrex wi vv cP wral vu cP wral vz cP wral vy
        cP wral vx cP wral vx cv va cv vy cv cI co wcel vy vt cv wral vx vs cv
        wral va cP wrex vb cv vx cv vy cv cI co wcel vy vt cv wral vx vs cv
        wral vb cP wrex wi vt cP cpw wral vs cP cpw wral ppmgb.a6 ppmgb.a7
        ppmgb.a11 3pm3.2i vx vy vz vv vu vt cP cG cI cD vs va vb ppmgb.p
        ppmgb.d ppmgb.i istrkgb mpbir2an $.
  $}

  ${
    $d P a b c u v x y z $.
    $d I a b c u v x y z $.
    $d D a b c u v x y z $.
    ppmgcb.p $e |- P = ( Base ` G ) $.
    ppmgcb.d $e |- D = ( dist ` G ) $.
    ppmgcb.i $e |- I = ( Itv ` G ) $.
    ppmgcb.s $e |- G e. _V $.
    ppmgcb.a5 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. a e. P A. b e. P
      A. c e. P A. v e. P ( ( ( x =/= y /\ y e. ( x I z ) /\ b e. ( a I c ) )
      /\ ( ( ( x D y ) = ( a D b ) /\ ( y D z ) = ( b D c ) ) /\ ( ( x D u ) =
      ( a D v ) /\ ( y D u ) = ( b D v ) ) ) ) -> ( z D u ) = ( c D v ) ) $.
    ppmgcb.a4 $e |- A. x e. P A. y e. P A. a e. P A. b e. P E. z e. P ( y e. (
      x I z ) /\ ( y D z ) = ( a D b ) ) $.
    $( The five-segment implication and unrestricted segment construction give
      compatibility. $)
    ppmgcb $p |- G e. TarskiGCB $=
      cG cstrkgcb wcel cG cvv wcel vx cv vy cv wne vy cv vx cv vz cv cI co wcel
        vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co
        wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va
        cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa
        vz cv vu cv cD co vc cv vv cv cD co wceq wi vv cP wral vc cP wral vb cP
        wral va cP wral vu cP wral vz cP wral vy cP wral vx cP wral vy cv vx cv
        vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex
        vb cP wral va cP wral vy cP wral vx cP wral wa ppmgcb.s vx cv vy cv wne
        vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy
        cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co
        wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb
        cv vv cv cD co wceq wa wa wa vz cv vu cv cD co vc cv vv cv cD co wceq
        wi vv cP wral vc cP wral vb cP wral va cP wral vu cP wral vz cP wral vy
        cP wral vx cP wral vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv
        vb cv cD co wceq wa vz cP wrex vb cP wral va cP wral vy cP wral vx cP
        wral ppmgcb.a5 ppmgcb.a4 pm3.2i vx vy vz vv vu cP cG cI cD va vb vc
        ppmgcb.p ppmgcb.d ppmgcb.i istrkgcb mpbir2an $.
  $}

${
  ppinmem.1 $e |- A e. B $.
  ppinmem.2 $e |- A e. C $.
  $( Use the reverse direction of intersection membership. Each input occurs
     once in the expanded proof. $)
  ppinmem $p |- A e. ( B i^i C ) $=
    cA cB wcel cA cC wcel cA cB cC cin wcel ppinmem.1 ppinmem.2 cA cB cC cin
      wcel cA cB wcel cA cC wcel wa cA cB cC elin biimpri mp2an $.
$}

  ${
    $d P f i p x y z $.
    $d I f i p x y z $.
    $d D f i p x y z $.
    $d G f i p $.
    ppmassemble.p $e |- P = ( Base ` G ) $.
    ppmassemble.d $e |- D = ( dist ` G ) $.
    ppmassemble.i $e |- I = ( Itv ` G ) $.
    ppmassemble.c $e |- G e. TarskiGC $.
    ppmassemble.b $e |- G e. TarskiGB $.
    ppmassemble.cb $e |- G e. TarskiGCB $.
    ppmassemble.l $e |- ( LineG ` G ) = ( x e. P , y e. ( P \ { x } ) |-> { z
      e. P | ( z e. ( x I y ) \/ x e. ( z I y ) \/ y e. ( x I z ) ) } ) $.
    $( Assemble exactly the four components of df-trkg. No dimension axiom or
      Euclidean axiom occurs. $)
    ppmassemble $p |- G e. TarskiG $=
    cG cstrkgc cstrkgb cin cstrkgcb vf cv clng cfv vx vy vp cv vp cv vx cv csn
      cdif vz cv vx cv vy cv vi cv co wcel vx cv vz cv vy cv vi cv co wcel vy
      cv vx cv vz cv vi cv co wcel w3o vz vp cv crab cmpo wceq vi vf cv citv
      cfv wsbc vp vf cv cbs cfv wsbc vf cab cin cin cstrkg cG cstrkgc cstrkgb
      cin cstrkgcb vf cv clng cfv vx vy vp cv vp cv vx cv csn cdif vz cv vx cv
      vy cv vi cv co wcel vx cv vz cv vy cv vi cv co wcel vy cv vx cv vz cv vi
      cv co wcel w3o vz vp cv crab cmpo wceq vi vf cv citv cfv wsbc vp vf cv
      cbs cfv wsbc vf cab cin cG cstrkgc cstrkgb ppmassemble.c ppmassemble.b
      ppinmem cG cstrkgcb vf cv clng cfv vx vy vp cv vp cv vx cv csn cdif vz
      cv vx cv vy cv vi cv co wcel vx cv vz cv vy cv vi cv co wcel vy cv vx cv
      vz cv vi cv co wcel w3o vz vp cv crab cmpo wceq vi vf cv citv cfv wsbc
      vp vf cv cbs cfv wsbc vf cab ppmassemble.cb cG vf cv clng cfv vx vy vp
      cv vp cv vx cv csn cdif vz cv vx cv vy cv vi cv co wcel vx cv vz cv vy
      cv vi cv co wcel vy cv vx cv vz cv vi cv co wcel w3o vz vp cv crab cmpo
      wceq vi vf cv citv cfv wsbc vp vf cv cbs cfv wsbc vf cab wcel cG cvv
      wcel cG clng cfv vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel
      vx cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab
      cmpo wceq cG cstrkgc ppmassemble.c elexi ppmassemble.l vx vy vz cP vf vi
      cG cI cD vp ppmassemble.p ppmassemble.d ppmassemble.i istrkgl mpbir2an
      ppinmem ppinmem vx vy vz vf vi vp df-trkg eleqtrri $.
  $}

  ${
    $d P a b s t u v x y z $.
    $d I a b c u v x y z $.
    $d D a b c u v x y z $.
    $d I a b s t u v x y z $.
    $d P a b c u v x y z $.
    ppmmodel.p $e |- P e. _V $.
    ppmmodel.d $e |- D e. _V $.
    ppmmodel.i $e |- I e. _V $.
    ppmmodel.w $e |- W = { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >.
      , <. ( Itv ` ndx ) , I >. } $.
    ppmmodel.g $e |- G = ( W sSet <. ( LineG ` ndx ) , L >. ) $.
    ppmmodel.l $e |- L = ( x e. P , y e. ( P \ { x } ) |-> { z e. P | ( z e. (
      x I y ) \/ x e. ( z I y ) \/ y e. ( x I z ) ) } ) $.
    ppmmodel.a1 $e |- A. x e. P A. y e. P ( x D y ) = ( y D x ) $.
    ppmmodel.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) ->
      x = y ) $.
    ppmmodel.a6 $e |- A. x e. P A. y e. P ( y e. ( x I x ) -> x = y ) $.
    ppmmodel.a7 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. v e. P ( ( u
      e. ( x I z ) /\ v e. ( y I z ) ) -> E. a e. P ( a e. ( u I y ) /\ a e. (
      v I x ) ) ) $.
    ppmmodel.a11 $e |- A. s e. ~P P A. t e. ~P P ( E. a e. P A. x e. s A. y e.
      t x e. ( a I y ) -> E. b e. P A. x e. s A. y e. t b e. ( x I y ) ) $.
    ppmmodel.a5 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. a e. P A. b e.
      P A. c e. P A. v e. P ( ( ( x =/= y /\ y e. ( x I z ) /\ b e. ( a I c ) )
      /\ ( ( ( x D y ) = ( a D b ) /\ ( y D z ) = ( b D c ) ) /\ ( ( x D u ) =
      ( a D v ) /\ ( y D u ) = ( b D v ) ) ) ) -> ( z D u ) = ( c D v ) ) $.
    ppmmodel.a4 $e |- A. x e. P A. y e. P A. a e. P A. b e. P E. z e. P ( y e.
      ( x I z ) /\ ( y D z ) = ( a D b ) ) $.
    $( Construct a Tarski geometry from three sets and seven neutral component
      statements. W, G and L are abbreviations only. $)
    ppmmodel $p |- G e. TarskiG $=
      vx vy vz cD cP cG cI cD cP cG cI cL cW ppmmodel.p ppmmodel.w ppmmodel.g
        ppmbase cD cP cG cI cL cW ppmmodel.d ppmmodel.w ppmmodel.g ppmdist cD
        cP cG cI cL cW ppmmodel.i ppmmodel.w ppmmodel.g ppmitv vx vy vz cD cP
        cG cI cD cP cG cI cL cW ppmmodel.p ppmmodel.w ppmmodel.g ppmbase cD cP
        cG cI cL cW ppmmodel.d ppmmodel.w ppmmodel.g ppmdist cD cP cG cI cL cW
        ppmmodel.i ppmmodel.w ppmmodel.g ppmitv cG cL cW ppmmodel.g ppmgex
        ppmmodel.a1 ppmmodel.a3 ppmgc vx vy vz vv vu vt cD cP cG cI vs va vb cD
        cP cG cI cL cW ppmmodel.p ppmmodel.w ppmmodel.g ppmbase cD cP cG cI cL
        cW ppmmodel.d ppmmodel.w ppmmodel.g ppmdist cD cP cG cI cL cW
        ppmmodel.i ppmmodel.w ppmmodel.g ppmitv cG cL cW ppmmodel.g ppmgex
        ppmmodel.a6 ppmmodel.a7 ppmmodel.a11 ppmgb vx vy vz vv vu cD cP cG cI
        va vb vc cD cP cG cI cL cW ppmmodel.p ppmmodel.w ppmmodel.g ppmbase cD
        cP cG cI cL cW ppmmodel.d ppmmodel.w ppmmodel.g ppmdist cD cP cG cI cL
        cW ppmmodel.i ppmmodel.w ppmmodel.g ppmitv cG cL cW ppmmodel.g ppmgex
        ppmmodel.a5 ppmmodel.a4 ppmgcb vx vy vz cD cP cG cI cL cW ppmmodel.p
        ppmmodel.w ppmmodel.g ppmmodel.l ppmline ppmassemble $.
  $}

  ${
    $d P a b s t u v x y z $.
    $d I a b c u v x y z $.
    $d D a b c u v x y z $.
    $d I a b s t u v x y z $.
    $d P a b c u v x y z $.
    ppmraw.p $e |- P e. _V $.
    ppmraw.d $e |- D e. _V $.
    ppmraw.i $e |- I e. _V $.
    ppmraw.a1 $e |- A. x e. P A. y e. P ( x D y ) = ( y D x ) $.
    ppmraw.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x
      = y ) $.
    ppmraw.a6 $e |- A. x e. P A. y e. P ( y e. ( x I x ) -> x = y ) $.
    ppmraw.a7 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. v e. P ( ( u e.
      ( x I z ) /\ v e. ( y I z ) ) -> E. a e. P ( a e. ( u I y ) /\ a e. ( v I
      x ) ) ) $.
    ppmraw.a11 $e |- A. s e. ~P P A. t e. ~P P ( E. a e. P A. x e. s A. y e. t
      x e. ( a I y ) -> E. b e. P A. x e. s A. y e. t b e. ( x I y ) ) $.
    ppmraw.a5 $e |- A. x e. P A. y e. P A. z e. P A. u e. P A. a e. P A. b e. P
      A. c e. P A. v e. P ( ( ( x =/= y /\ y e. ( x I z ) /\ b e. ( a I c ) )
      /\ ( ( ( x D y ) = ( a D b ) /\ ( y D z ) = ( b D c ) ) /\ ( ( x D u ) =
      ( a D v ) /\ ( y D u ) = ( b D v ) ) ) ) -> ( z D u ) = ( c D v ) ) $.
    ppmraw.a4 $e |- A. x e. P A. y e. P A. a e. P A. b e. P E. z e. P ( y e. (
      x I z ) /\ ( y D z ) = ( a D b ) ) $.
    $( Discharge every structural abbreviation by reflexivity. The remaining
      hypotheses concern the three input sets only. $)
    ppmraw $p |- ( { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. , <. (
      Itv ` ndx ) , I >. } sSet <. ( LineG ` ndx ) , ( x e. P , y e. ( P \ { x
      } ) |-> { z e. P | ( z e. ( x I y ) \/ x e. ( z I y ) \/ y e. ( x I z ) )
      } ) >. ) e. TarskiG $=
      vx vy vz vv vu vt cD cP cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv
        cfv cI cop ctp cnx clng cfv vx vy cP cP vx cv csn cdif vz cv vx cv vy
        cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI co wcel
        w3o vz cP crab cmpo cop csts co cI vx vy cP cP vx cv csn cdif vz cv vx
        cv vy cv cI co wcel vx cv vz cv vy cv cI co wcel vy cv vx cv vz cv cI
        co wcel w3o vz cP crab cmpo cnx cbs cfv cP cop cnx cds cfv cD cop cnx
        citv cfv cI cop ctp vs va vb vc ppmraw.p ppmraw.d ppmraw.i cnx cbs cfv
        cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp eqid cnx cbs cfv cP
        cop cnx cds cfv cD cop cnx citv cfv cI cop ctp cnx clng cfv vx vy cP cP
        vx cv csn cdif vz cv vx cv vy cv cI co wcel vx cv vz cv vy cv cI co
        wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab cmpo cop csts co eqid
        vx vy cP cP vx cv csn cdif vz cv vx cv vy cv cI co wcel vx cv vz cv vy
        cv cI co wcel vy cv vx cv vz cv cI co wcel w3o vz cP crab cmpo eqid
        ppmraw.a1 ppmraw.a3 ppmraw.a6 ppmraw.a7 ppmraw.a11 ppmraw.a5 ppmraw.a4
        ppmmodel $.
  $}
