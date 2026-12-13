${
  $d r q i j k s t f g h l m u v a b c $.
  $d P i j k s t f g h l m u v a b c $.
  $d I f g h l m u v a b c $.
  $d D k s t f g h l m u v a b c $.
  ppmodel.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 ) + (
    q ^ 2 ) ) < 9 ) } $.
  ppmodel.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppmodel.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( The disk satisfies the defining clauses of TarskiG including set continuity. $)
  ppmodel $p |- ( { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. , <.
    ( Itv ` ndx ) , I >. } sSet <. ( LineG ` ndx ) , ( f e. P , g e. ( P \ {
    f } ) |-> { h e. P | ( h e. ( f I g ) \/ f e. ( h I g ) \/ g e. ( f I h )
    ) } ) >. ) e. TarskiG $=
    vf vg vh vv vu vm cD cP cI vl va vb vc vr vq cP ppmodel.p ppdiskex cD cP
      vi vj vr vq cP ppmodel.p ppdiskex ppmodel.d ppmdex vt cP vi vj vk cI vs
      vr vq cP ppmodel.p ppdiskex ppmodel.i ppmiex vf vg cD cP vi vj vr vq cP
      ppmodel.p ppdiskss ppmodel.d ppma1 vf vg vh vq vr cD cP vi vj ppmodel.p
      ppmodel.d ppma3 vr vq vt cP vi vj vk cI vs vf vg ppmodel.p ppmodel.i
      ppid6all vr vq vv vu vt cP vi vj vk cI vs va vf vg vh ppmodel.p
      ppmodel.i ppasch7all vr vq vt cP vl vi vj vk vf vg cI vs va vb vm
      ppmodel.p ppmodel.i ppdcont vf vg vh vv vu cD cP cI va vb vc vf vg vh
      vq vr cD cP vi vj ppmodel.p ppmodel.d ppma3 vf vg vh vu vt cD cP vi vj
      vk cI vs vr vq ppmodel.p ppmodel.d ppmodel.i ppma5safe ppma5 vf vg vh
      vt cD cP vi vj vk cI vs vr vq va vb ppmodel.p ppmodel.i vf vg vh vt cD
      cP vi vj vk cI vs vr vq va vb ppmodel.p ppmodel.d ppmodel.i ppma4safe
      ppma4 ppmraw $.
$}

${
  $d x y i j k s t f g h l m u v a b c $.
$( Fully expanded neutral structure, identical to the witness of ppkleinnot. $)
  ppkleing $p |- ( { <. ( Base ` ndx ) , { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } >. , <. ( dist ` ndx ) , ( i e. { <.
    x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` j ) ) + ( ( 2nd ` i ) x. (
    2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` i ) ) + ( (
    2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st ` j ) x. ( 1st ` j ) )
    + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) >. , <. ( Itv ` ndx ) , ( i e.
    { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) }
    , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) )
    < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st `
    k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) )
    } ) >. } sSet <. ( LineG ` ndx ) , ( f e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , g e. ( { <. x , y >. | ( x
    e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } \ { f } ) |-> { h
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } | ( h e. ( f ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ (
    ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0
    <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. (
    1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j
    ) ) ) = ( 2nd ` k ) ) ) } ) g ) \/ f e. ( h ( i e. { <. x , y >. | ( x e.
    RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. |
    ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <.
    x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E.
    s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x.
    ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd `
    i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) g ) \/ g e. ( f ( i
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2
    ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ (
    s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = (
    1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k
    ) ) ) } ) h ) ) } ) >. ) e. TarskiG $=
    vt vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab c9 vi
      cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv cmul
      co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv cmul co
      vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv c1st
      cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co caddc
      co cmin co cmul co cdiv co cmpo vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vf vg vh
      vi vj vk vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv
      c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co
      caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo vs vx vy vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab eqid
      vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab c9 vi
      cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv cmul
      co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv cmul co
      vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv c1st
      cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co caddc
      co cmin co cmul co cdiv co cmpo eqid vi vj vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab
      vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
      cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st
      cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co
      vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr
      wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo eqid ppmodel
      $.
$( The same expanded structure lies in the difference. $)
  ppkleinmem $p |- ( { <. ( Base ` ndx ) , { <. x , y >. | ( x e. RR /\ y e.
    RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } >. , <. ( dist ` ndx ) , ( i e. {
    <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ,
    j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) <
    9 ) } |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` j ) ) + ( ( 2nd ` i ) x. (
    2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` i ) ) + ( (
    2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st ` j ) x. ( 1st ` j ) )
    + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) >. , <. ( Itv ` ndx ) , ( i e.
    { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) }
    , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) )
    < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st `
    k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) )
    } ) >. } sSet <. ( LineG ` ndx ) , ( f e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , g e. ( { <. x , y >. | ( x
    e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } \ { f } ) |-> { h
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } | ( h e. ( f ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ (
    ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0
    <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. (
    1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j
    ) ) ) = ( 2nd ` k ) ) ) } ) g ) \/ f e. ( h ( i e. { <. x , y >. | ( x e.
    RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. |
    ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <.
    x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E.
    s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x.
    ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd `
    i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) g ) \/ g e. ( f ( i
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2
    ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ (
    s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = (
    1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k
    ) ) ) } ) h ) ) } ) >. ) e. ( TarskiG \ TarskiGE ) $=
    cnx cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co
      vj cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co
      cmpo cop cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
      caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo cop ctp cnx clng cfv vf
      vg vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc
      co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif
      vh cv vf cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo co wcel vg cv vf cv vh cv vi vj vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo cop csts co cstrkg cstrkge cdif wcel cnx
      cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co
      vj cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co
      cmpo cop cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
      caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo cop ctp cnx clng cfv vf
      vg vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc
      co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif
      vh cv vf cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo co wcel vg cv vf cv vh cv vi vj vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo cop csts co cstrkg wcel cnx cbs cfv vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab
      vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv cmul co vi
      cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vi cv
      c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co
      caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd
      cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co cmpo cop
      cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo cop ctp cnx clng cfv vf vg vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif vh cv vf
      cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv
      c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co
      caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo co wcel vg cv vf cv vh cv vi vj vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo cop csts co cstrkge wcel wn vx vy vt vf
      vg vh vi vj vk vs ppkleing cnx cbs cfv vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cop
      cnx cds cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab
      c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv
      cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv
      cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv
      c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co
      caddc co cmin co cmul co cdiv co cmpo cop cnx citv cfv vi vj vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo cop ctp cnx clng cfv vf vg vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vf cv csn cdif vh cv vf cv vg cv vi vj vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo co wcel vf cv vh cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel vg cv vf cv vh
      cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi
      cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st
      cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co
      caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab crab cmpo cop csts co cstrkge vx vy vt vf vg vh vi vj vk vs
      ppkleinnot neli cnx cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv
      vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab c9 vi
      cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv cmul
      co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv cmul co
      vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv c1st
      cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co caddc
      co cmin co cmul co cdiv co cmpo cop cnx citv cfv vi vj vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo cop ctp
      cnx clng cfv vf vg vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vf cv csn cdif vh cv vf cv vg cv vi vj vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel
      vf cv vh cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel vg cv vf cv vh cv vi vj vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo co wcel w3o vh vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo cop csts co
      cstrkg cstrkge eldif mpbir2an $.
$( A neutral Tarski geometry violating the Euclidean axiom exists. $)
  ppnegative $p |- ( TarskiG \ TarskiGE ) =/= (/) $=
    cnx cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co
      vj cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co
      cmpo cop cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
      caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo cop ctp cnx clng cfv vf
      vg vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc
      co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif
      vh cv vf cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
      co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
      cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo co wcel vg cv vf cv vh cv vi vj vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo cop csts co cstrkg cstrkge cdif vx vy vt
      vf vg vh vi vj vk vs ppkleinmem ne0ii $.
$( Both the Euclidean and the non-Euclidean subclasses are inhabited. $)
  ppindep $p |- ( ( TarskiG i^i TarskiGE ) =/= (/) /\ ( TarskiG \ TarskiGE )
    =/= (/) ) $=
    cstrkg cstrkge cin c0 wne cstrkg cstrkge cdif c0 wne ppflatne ppnegative
      pm3.2i $.
$}
