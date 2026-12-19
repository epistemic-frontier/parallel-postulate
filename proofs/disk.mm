$( The open Klein disk, scaled by 3.  The marked coordinates are 0 and +/-2. $)

${
  ppdiskabs.1 $e |- ( ph -> A e. RR ) $.
  ppdiskabs.2 $e |- ( ph -> ( A ^ 2 ) < 9 ) $.
$( From a squared bound to a strict absolute bound. $)
  ppdiskabsd $p |- ( ph -> ( abs ` A ) < 3 ) $=
    wph cA cabs cfv c3 clt wbr cA cabs cfv c2 cexp co c3 c2 cexp co clt wbr
      wph cA cabs cfv c2 cexp co c3 c2 cexp co clt wbr cA c2 cexp co c9 clt
      wbr ppdiskabs.2 wph cA cabs cfv c2 cexp co cA c2 cexp co c3 c2 cexp co
      c9 clt wph cA cr wcel cA cabs cfv c2 cexp co cA c2 cexp co wceq
      ppdiskabs.1 cA absresq syl c3 c2 cexp co c9 wceq wph sq3 a1i breq12d
      mpbird wph cA cabs cfv c3 wph cA wph cA ppdiskabs.1 recnd abscld c3 cr
      wcel wph 3re a1i wph cA wph cA ppdiskabs.1 recnd absge0d cc0 c3 cle wbr
      wph cc0 c3 0re 3re 3pos ltleii a1i lt2sqd mpbird $.
$( In particular, the coordinate lies below 3. $)
  ppdiskcapd $p |- ( ph -> A < 3 ) $=
    wph cA cA cabs cfv c3 ppdiskabs.1 wph cA wph cA ppdiskabs.1 recnd abscld
      c3 cr wcel wph 3re a1i wph cA ppdiskabs.1 leabsd wph cA ppdiskabs.1
      ppdiskabs.2 ppdiskabsd lelttrd $.
$}

${
  ppdiskxy.1 $e |- ( ph -> X e. RR ) $.
  ppdiskxy.2 $e |- ( ph -> Y e. RR ) $.
  ppdiskxy.3 $e |- ( ph -> ( ( X ^ 2 ) + ( Y ^ 2 ) ) < 9 ) $.
  ppdiskxsqd $p |- ( ph -> ( X ^ 2 ) < 9 ) $=
    wph cX c2 cexp co cX c2 cexp co cY c2 cexp co caddc co c9 wph cX
      ppdiskxy.1 resqcld wph cX c2 cexp co cY c2 cexp co wph cX ppdiskxy.1
      resqcld wph cY ppdiskxy.2 resqcld readdcld c9 cr wcel wph 9re a1i wph
      cc0 cY c2 cexp co cle wbr cX c2 cexp co cX c2 cexp co cY c2 cexp co
      caddc co cle wbr wph cY ppdiskxy.2 sqge0d wph cX c2 cexp co cY c2 cexp
      co wph cX ppdiskxy.1 resqcld wph cY ppdiskxy.2 resqcld addge01d mpbid
      ppdiskxy.3 lelttrd $.
  ppdiskxd $p |- ( ph -> X < 3 ) $=
    wph cX ppdiskxy.1 wph cX cY ppdiskxy.1 ppdiskxy.2 ppdiskxy.3 ppdiskxsqd
      ppdiskcapd $.
  ppdiskysqd $p |- ( ph -> ( Y ^ 2 ) < 9 ) $=
    wph cY c2 cexp co cX c2 cexp co cY c2 cexp co caddc co c9 wph cY
      ppdiskxy.2 resqcld wph cX c2 cexp co cY c2 cexp co wph cX ppdiskxy.1
      resqcld wph cY ppdiskxy.2 resqcld readdcld c9 cr wcel wph 9re a1i wph
      cc0 cX c2 cexp co cle wbr cY c2 cexp co cX c2 cexp co cY c2 cexp co
      caddc co cle wbr wph cX ppdiskxy.1 sqge0d wph cY c2 cexp co cX c2 cexp
      co wph cY ppdiskxy.2 resqcld wph cX ppdiskxy.1 resqcld addge02d mpbid
      ppdiskxy.3 lelttrd $.
  ppdiskyd $p |- ( ph -> Y < 3 ) $=
    wph cY ppdiskxy.2 wph cX cY ppdiskxy.1 ppdiskxy.2 ppdiskxy.3 ppdiskysqd
      ppdiskcapd $.
$}

$( Both coordinate bounds hold throughout the open disk. $)
  ppdiskxy $p |- ( ( X e. RR /\ Y e. RR /\ ( ( X ^ 2 ) + ( Y ^ 2 ) ) < 9 ) ->
    ( X < 3 /\ Y < 3 ) ) $=
    cX cr wcel cY cr wcel cX c2 cexp co cY c2 cexp co caddc co c9 clt wbr w3a
      cX c3 clt wbr cY c3 clt wbr cX cr wcel cY cr wcel cX c2 cexp co cY c2
      cexp co caddc co c9 clt wbr w3a cX cY cX cr wcel cY cr wcel cX c2 cexp
      co cY c2 cexp co caddc co c9 clt wbr simp1 cX cr wcel cY cr wcel cX c2
      cexp co cY c2 cexp co caddc co c9 clt wbr simp2 cX cr wcel cY cr wcel
      cX c2 cexp co cY c2 cexp co caddc co c9 clt wbr simp3 ppdiskxd cX cr
      wcel cY cr wcel cX c2 cexp co cY c2 cexp co caddc co c9 clt wbr w3a cX
      cY cX cr wcel cY cr wcel cX c2 cexp co cY c2 cexp co caddc co c9 clt
      wbr simp1 cX cr wcel cY cr wcel cX c2 cexp co cY c2 cexp co caddc co c9
      clt wbr simp2 cX cr wcel cY cr wcel cX c2 cexp co cY c2 cexp co caddc
      co c9 clt wbr simp3 ppdiskyd jca $.

  ppdiskm2sq $p |- ( -u 2 ^ 2 ) = 4 $=
    c2 cneg c2 cexp co c2 c2 cexp co c4 c2 cc wcel c2 cneg c2 cexp co c2 c2
      cexp co wceq 2cn c2 sqneg ax-mp sq2 eqtri $.
  ppdiskx $p |- ( -u 2 e. RR /\ -u 2 e. RR /\ ( ( -u 2 ^ 2 ) + ( -u 2 ^ 2 ) )
    < 9 ) $=
    c2 cneg cr wcel c2 cneg cr wcel c2 cneg c2 cexp co c2 cneg c2 cexp co
      caddc co c9 clt wbr c2 2re renegcli c2 2re renegcli c2 cneg c2 cexp co
      c2 cneg c2 cexp co caddc co c8 c9 clt c2 cneg c2 cexp co c2 cneg c2
      cexp co caddc co c4 c4 caddc co c8 c2 cneg c2 cexp co c4 c2 cneg c2
      cexp co c4 caddc ppdiskm2sq ppdiskm2sq oveq12i 4p4e8 eqtri 8lt9 eqbrtri
      3pm3.2i $.

  ppdisky $p |- ( 2 e. RR /\ -u 2 e. RR /\ ( ( 2 ^ 2 ) + ( -u 2 ^ 2 ) ) < 9 )
    $=
    c2 cr wcel c2 cneg cr wcel c2 c2 cexp co c2 cneg c2 cexp co caddc co c9
      clt wbr 2re c2 2re renegcli c2 c2 cexp co c2 cneg c2 cexp co caddc co
      c8 c9 clt c2 c2 cexp co c2 cneg c2 cexp co caddc co c4 c4 caddc co c8
      c2 c2 cexp co c4 c2 cneg c2 cexp co c4 caddc sq2 ppdiskm2sq oveq12i
      4p4e8 eqtri 8lt9 eqbrtri 3pm3.2i $.

  ppdiskz $p |- ( -u 2 e. RR /\ 2 e. RR /\ ( ( -u 2 ^ 2 ) + ( 2 ^ 2 ) ) < 9 )
    $=
    c2 cneg cr wcel c2 cr wcel c2 cneg c2 cexp co c2 c2 cexp co caddc co c9
      clt wbr c2 2re renegcli 2re c2 cneg c2 cexp co c2 c2 cexp co caddc co
      c8 c9 clt c2 cneg c2 cexp co c2 c2 cexp co caddc co c4 c4 caddc co c8
      c2 cneg c2 cexp co c4 c2 c2 cexp co c4 caddc ppdiskm2sq sq2 oveq12i
      4p4e8 eqtri 8lt9 eqbrtri 3pm3.2i $.

  ppdisku $p |- ( 0 e. RR /\ 0 e. RR /\ ( ( 0 ^ 2 ) + ( 0 ^ 2 ) ) < 9 ) $=
    cc0 cr wcel cc0 cr wcel cc0 c2 cexp co cc0 c2 cexp co caddc co c9 clt wbr
      0re 0re cc0 c2 cexp co cc0 c2 cexp co caddc co cc0 c9 clt cc0 c2 cexp
      co cc0 c2 cexp co caddc co cc0 cc0 caddc co cc0 cc0 c2 cexp co cc0 cc0
      c2 cexp co cc0 caddc sq0 sq0 oveq12i 00id eqtri 9pos eqbrtri 3pm3.2i $.

  ppdiskv $p |- ( 2 e. RR /\ 2 e. RR /\ ( ( 2 ^ 2 ) + ( 2 ^ 2 ) ) < 9 ) $=
    c2 cr wcel c2 cr wcel c2 c2 cexp co c2 c2 cexp co caddc co c9 clt wbr 2re
      2re c2 c2 cexp co c2 c2 cexp co caddc co c8 c9 clt c2 c2 cexp co c2 c2
      cexp co caddc co c4 c4 caddc co c8 c2 c2 cexp co c4 c2 c2 cexp co c4
      caddc sq2 sq2 oveq12i 4p4e8 eqtri 8lt9 eqbrtri 3pm3.2i $.

${
  ppleftpair.1 $e |- ( ph -> A = D ) $.
  ppleftpair.2 $e |- ( ph -> P = R ) $.
  $( Transport the first argument in each of two inner operations. $)
  ppleftpair $p |- ( ph -> ( ( A C B ) S ( P C Q ) ) = ( ( D C B ) S ( R C Q )
    ) ) $=
    wph cA cB cC co cD cB cC co cP cQ cC co cR cQ cC co cS wph cA cD cB cC
      ppleftpair.1 oveq1d wph cP cR cQ cC ppleftpair.2 oveq1d oveq12d $.
$}

$( The carrier is a set of ordered pairs. No new definition or axiom. $)

${
  $d x y $.
  ppdiskp.1 $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
$( The disk is contained in the real plane. $)
  ppdiskss $p |- P C_ ( RR X. RR ) $=
    cP vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab cr cr cxp ppdiskp.1 vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel wa vx vy copab cr cr cxp vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx cv cr wcel vy cv cr wcel wa vx vy vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr 3simpa
      ssopab2i vx vy cr cr df-xp sseqtrri eqsstri $.
  ppdiskex $p |- P e. _V $=
    cP cr cr cxp cr cr reex reex xpex vx vy cP ppdiskp.1 ppdiskss ssexi $.
  ppdiskrel $p |- Rel P $=
    vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy cP ppdiskp.1 relopabi $.

${
  $d x A $.
  $d x B $.
  $d y A $.
  $d y B $.
  ppdiskel.a $e |- A e. _V $.
  ppdiskel.b $e |- B e. _V $.
$( Membership of an ordered pair is exactly the coordinate test. $)
  ppdiskel $p |- ( <. A , B >. e. P <-> ( A e. RR /\ B e. RR /\ ( ( A ^ 2 ) +
    ( B ^ 2 ) ) < 9 ) ) $=
    cA cB cop cP wcel cA cB cop vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab wcel cA cr wcel cB
      cr wcel cA c2 cexp co cB c2 cexp co caddc co c9 clt wbr w3a cP vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab cA cB cop ppdiskp.1 eleq2i vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a cA cr wcel cB
      cr wcel cA c2 cexp co cB c2 cexp co caddc co c9 clt wbr w3a vx vy cA cB
      ppdiskel.a ppdiskel.b vx cv cA wceq vy cv cB wceq wa vx cv cr wcel cA cr
      wcel vy cv cr wcel cB cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr cA c2 cexp co cB c2 cexp co caddc co c9 clt wbr vx cv cA wceq
      vy cv cB wceq wa vx cv cA cr vx cv cA wceq vy cv cB wceq simpl eleq1d vx
      cv cA wceq vy cv cB wceq wa vy cv cB cr vx cv cA wceq vy cv cB wceq
      simpr eleq1d vx cv cA wceq vy cv cB wceq wa vx cv c2 cexp co vy cv c2
      cexp co caddc co cA c2 cexp co cB c2 cexp co caddc co c9 clt vx cv cA
      wceq vy cv cB wceq wa vx cv c2 cexp cA vy cv c2 cB caddc vx cv cA wceq
      vy cv cB wceq simpl vx cv cA wceq vy cv cB wceq simpr ppleftpair breq1d
      3anbi123d opelopaba bitri $.
$}

  ppdiskpx $p |- <. -u 2 , -u 2 >. e. P $=
    c2 cneg c2 cneg cop cP wcel c2 cneg cr wcel c2 cneg cr wcel c2 cneg c2
      cexp co c2 cneg c2 cexp co caddc co c9 clt wbr w3a ppdiskx vx vy c2
      cneg c2 cneg cP ppdiskp.1 c2 cneg cr c2 2re renegcli elexi c2 cneg cr
      c2 2re renegcli elexi ppdiskel mpbir $.
  ppdiskpy $p |- <. 2 , -u 2 >. e. P $=
    c2 c2 cneg cop cP wcel c2 cr wcel c2 cneg cr wcel c2 c2 cexp co c2 cneg
      c2 cexp co caddc co c9 clt wbr w3a ppdisky vx vy c2 c2 cneg cP
      ppdiskp.1 c2 cr 2re elexi c2 cneg cr c2 2re renegcli elexi ppdiskel
      mpbir $.
  ppdiskpz $p |- <. -u 2 , 2 >. e. P $=
    c2 cneg c2 cop cP wcel c2 cneg cr wcel c2 cr wcel c2 cneg c2 cexp co c2
      c2 cexp co caddc co c9 clt wbr w3a ppdiskz vx vy c2 cneg c2 cP
      ppdiskp.1 c2 cneg cr c2 2re renegcli elexi c2 cr 2re elexi ppdiskel
      mpbir $.
  ppdiskpu $p |- <. 0 , 0 >. e. P $=
    cc0 cc0 cop cP wcel cc0 cr wcel cc0 cr wcel cc0 c2 cexp co cc0 c2 cexp co
      caddc co c9 clt wbr w3a ppdisku vx vy cc0 cc0 cP ppdiskp.1 cc0 cr 0re
      elexi cc0 cr 0re elexi ppdiskel mpbir $.
  ppdiskpv $p |- <. 2 , 2 >. e. P $=
    c2 c2 cop cP wcel c2 cr wcel c2 cr wcel c2 c2 cexp co c2 c2 cexp co caddc
      co c9 clt wbr w3a ppdiskv vx vy c2 c2 cP ppdiskp.1 c2 cr 2re elexi c2
      cr 2re elexi ppdiskel mpbir $.

${
  $d x A $.
  $d y A $.
  ppdiskp.2 $e |- ( ph -> A e. P ) $.
  ppdiskpaird $p |- ( ph -> A = <. ( 1st ` A ) , ( 2nd ` A ) >. ) $=
    wph cA cP wcel cA cA c1st cfv cA c2nd cfv cop wceq ppdiskp.2 cP wrel cA
      cP wcel cA cA c1st cfv cA c2nd cfv cop wceq vx vy cP ppdiskp.1
      ppdiskrel cA cP 1st2nd mpan syl $.
$( Recover the two real coordinates and the disk bound. $)
  ppdiskcoordsd $p |- ( ph -> ( ( 1st ` A ) e. RR /\ ( 2nd ` A ) e. RR /\ ( (
    ( 1st ` A ) ^ 2 ) + ( ( 2nd ` A ) ^ 2 ) ) < 9 ) ) $=
    wph cA c1st cfv cA c2nd cfv cop cP wcel cA c1st cfv cr wcel cA c2nd cfv
      cr wcel cA c1st cfv c2 cexp co cA c2nd cfv c2 cexp co caddc co c9 clt
      wbr w3a wph cA cA c1st cfv cA c2nd cfv cop cP wph vx vy cA cP ppdiskp.1
      ppdiskp.2 ppdiskpaird ppdiskp.2 eqeltrrd vx vy cA c1st cfv cA c2nd cfv
      cP ppdiskp.1 cA c1st fvex cA c2nd fvex ppdiskel sylib $.
  ppdisk1red $p |- ( ph -> ( 1st ` A ) e. RR ) $=
    wph cA c1st cfv cr wcel cA c2nd cfv cr wcel cA c1st cfv c2 cexp co cA
      c2nd cfv c2 cexp co caddc co c9 clt wbr wph vx vy cA cP ppdiskp.1
      ppdiskp.2 ppdiskcoordsd simp1d $.
  ppdisk2red $p |- ( ph -> ( 2nd ` A ) e. RR ) $=
    wph cA c1st cfv cr wcel cA c2nd cfv cr wcel cA c1st cfv c2 cexp co cA
      c2nd cfv c2 cexp co caddc co c9 clt wbr wph vx vy cA cP ppdiskp.1
      ppdiskp.2 ppdiskcoordsd simp2d $.
  ppdiskrad2d $p |- ( ph -> ( ( ( 1st ` A ) ^ 2 ) + ( ( 2nd ` A ) ^ 2 ) ) < 9
    ) $=
    wph cA c1st cfv cr wcel cA c2nd cfv cr wcel cA c1st cfv c2 cexp co cA
      c2nd cfv c2 cexp co caddc co c9 clt wbr wph vx vy cA cP ppdiskp.1
      ppdiskp.2 ppdiskcoordsd simp3d $.
  ppdisk1ltd $p |- ( ph -> ( 1st ` A ) < 3 ) $=
    wph cA c1st cfv cA c2nd cfv wph vx vy cA cP ppdiskp.1 ppdiskp.2
      ppdisk1red wph vx vy cA cP ppdiskp.1 ppdiskp.2 ppdisk2red wph vx vy cA
      cP ppdiskp.1 ppdiskp.2 ppdiskrad2d ppdiskxd $.
  ppdisk2ltd $p |- ( ph -> ( 2nd ` A ) < 3 ) $=
    wph cA c1st cfv cA c2nd cfv wph vx vy cA cP ppdiskp.1 ppdiskp.2
      ppdisk1red wph vx vy cA cP ppdiskp.1 ppdiskp.2 ppdisk2red wph vx vy cA
      cP ppdiskp.1 ppdiskp.2 ppdiskrad2d ppdiskyd $.
${
  $d x B $.
  $d y B $.
  ppdiskp.3 $e |- ( ph -> B e. P ) $.
  ppdiskp.4 $e |- ( ph -> ( 1st ` A ) = ( 1st ` B ) ) $.
  ppdiskp.5 $e |- ( ph -> ( 2nd ` A ) = ( 2nd ` B ) ) $.
$( Equality of both coordinates implies equality of points. $)
  ppdiskeqd $p |- ( ph -> A = B ) $=
    wph cA c1st cfv cA c2nd cfv cop cB c1st cfv cB c2nd cfv cop cA cB wph cA
      c1st cfv cB c1st cfv cA c2nd cfv cB c2nd cfv ppdiskp.4 ppdiskp.5
      opeq12d wph vx vy cA cP ppdiskp.1 ppdiskp.2 ppdiskpaird wph vx vy cB cP
      ppdiskp.1 ppdiskp.3 ppdiskpaird 3eqtr4d $.
$}

$}

$}

$( Coordinate projections of the five witnesses. $)

  ppdiskx1 $p |- ( 1st ` <. -u 2 , -u 2 >. ) = -u 2 $=
    c2 cneg c2 cneg c2 cneg cr c2 2re renegcli elexi c2 cneg cr c2 2re
      renegcli elexi op1st $.
  ppdiskx2 $p |- ( 2nd ` <. -u 2 , -u 2 >. ) = -u 2 $=
    c2 cneg c2 cneg c2 cneg cr c2 2re renegcli elexi c2 cneg cr c2 2re
      renegcli elexi op2nd $.

  ppdisky1 $p |- ( 1st ` <. 2 , -u 2 >. ) = 2 $=
    c2 c2 cneg c2 cr 2re elexi c2 cneg cr c2 2re renegcli elexi op1st $.
  ppdisky2 $p |- ( 2nd ` <. 2 , -u 2 >. ) = -u 2 $=
    c2 c2 cneg c2 cr 2re elexi c2 cneg cr c2 2re renegcli elexi op2nd $.

  ppdiskz1 $p |- ( 1st ` <. -u 2 , 2 >. ) = -u 2 $=
    c2 cneg c2 c2 cneg cr c2 2re renegcli elexi c2 cr 2re elexi op1st $.
  ppdiskz2 $p |- ( 2nd ` <. -u 2 , 2 >. ) = 2 $=
    c2 cneg c2 c2 cneg cr c2 2re renegcli elexi c2 cr 2re elexi op2nd $.

  ppdisku1 $p |- ( 1st ` <. 0 , 0 >. ) = 0 $=
    cc0 cc0 cc0 cr 0re elexi cc0 cr 0re elexi op1st $.
  ppdisku2 $p |- ( 2nd ` <. 0 , 0 >. ) = 0 $=
    cc0 cc0 cc0 cr 0re elexi cc0 cr 0re elexi op2nd $.

  ppdiskv1 $p |- ( 1st ` <. 2 , 2 >. ) = 2 $=
    c2 c2 c2 cr 2re elexi c2 cr 2re elexi op1st $.
  ppdiskv2 $p |- ( 2nd ` <. 2 , 2 >. ) = 2 $=
    c2 c2 c2 cr 2re elexi c2 cr 2re elexi op2nd $.

$( The initial point differs from the common midpoint. $)
  ppdiskxu $p |- <. -u 2 , -u 2 >. =/= <. 0 , 0 >. $=
    c2 cneg c2 cneg cop cc0 cc0 cop wne c2 cneg cc0 wne c2 cneg cc0 wne wo c2
      cneg cc0 wne c2 cneg cc0 wne c2 2cn 2ne0 negne0i orci c2 cneg c2 cneg
      cc0 cc0 c2 cneg cr c2 2re renegcli elexi c2 cneg cr c2 2re renegcli
      elexi opthne mpbir $.
