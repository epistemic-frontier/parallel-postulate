${
  pp2dim.1 $e |- G e. TarskiG $.
  pp2dim.2 $e |- G TarskiGDim>= 2 $.
  pp2dim.3 $e |- -. G TarskiGDim>= 3 $.
  $( A neutral geometry with both dimension clauses belongs to the
    two-dimensional neutral class. Use the inverse images of the two singleton
    sets in df-trkg. $)
  pp2dim $p |- G e. ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) $=
    cG cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif
      wcel cG cstrkg cstrkgld ccnv c2 csn cima cin wcel cG cstrkgld ccnv c3
      csn cima wcel wn wa cG cstrkg cstrkgld ccnv c2 csn cima cin wcel cG
      cstrkgld ccnv c3 csn cima wcel wn cG cstrkg cstrkgld ccnv c2 csn cima
      cin wcel cG cstrkg wcel cG cstrkgld ccnv c2 csn cima wcel wa cG cstrkg
      wcel cG cstrkgld ccnv c2 csn cima wcel pp2dim.1 cG cstrkgld ccnv c2 csn
      cima wcel cG c2 cstrkgld wbr pp2dim.2 cG cstrkgld ccnv c2 csn cima wcel
      c2 cG cstrkgld ccnv wbr cG c2 cstrkgld wbr cstrkgld ccnv wrel cG
      cstrkgld ccnv c2 csn cima wcel c2 cG cstrkgld ccnv wbr wb cstrkgld
      relcnv c2 cG cstrkgld ccnv elrelimasn ax-mp c2 cG cstrkgld 2ex cG cstrkg
      pp2dim.1 elexi brcnv bitri mpbir pm3.2i cG cstrkg cstrkgld ccnv c2 csn
      cima elin mpbir cG cstrkgld ccnv c3 csn cima wcel cG c3 cstrkgld wbr
      pp2dim.3 cG cstrkgld ccnv c3 csn cima wcel c3 cG cstrkgld ccnv wbr cG c3
      cstrkgld wbr cstrkgld ccnv wrel cG cstrkgld ccnv c3 csn cima wcel c3 cG
      cstrkgld ccnv wbr wb cstrkgld relcnv c3 cG cstrkgld ccnv elrelimasn
      ax-mp c3 cG cstrkgld 3ex cG cstrkg pp2dim.1 elexi brcnv bitri mtbir
      pm3.2i cG cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima
      eldif mpbir $.
$}

${
  $( The very same Euclidean plane satisfies neutrality, A8 and A9. $)
  ppflat2 $p |- ( EEG ` 2 ) e. ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \
    ( `' TarskiGDim>= " { 3 } ) ) $=
    c2 ceeng cfv ppflatg ppflatld ppflatud pp2dim $.
$}

${
  pp2pos.1 $e |- G e. ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) $.
  pp2pos.2 $e |- G e. TarskiGE $.
  $( Use a single witness in both factors of the intersection. $)
  pp2pos $p |- ( ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) i^i TarskiGE ) =/= (/) $=
    cG cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif
      cstrkge cin cG cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn
      cima cdif cstrkge cin wcel cG cstrkg cstrkgld ccnv c2 csn cima cin
      cstrkgld ccnv c3 csn cima cdif wcel cG cstrkge wcel wa cG cstrkg
      cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif wcel cG
      cstrkge wcel pp2pos.1 pp2pos.2 pm3.2i cG cstrkg cstrkgld ccnv c2 csn
      cima cin cstrkgld ccnv c3 csn cima cdif cstrkge elin mpbir ne0ii $.
$}

${
  $( A two-dimensional neutral model satisfying A10 exists. $)
  pp2flatne $p |- ( ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) i^i TarskiGE ) =/= (/) $=
    c2 ceeng cfv ppflat2 ppflatge pp2pos $.
$}

${
  $d f g h i j k s t x y $.
  $( The very same Klein disk satisfies neutrality, A8 and A9. $)
  ppklein2 $p |- ( { <. ( Base ` ndx ) , { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } >. , <. ( dist ` ndx ) , ( i e. { <.
    x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 )
    } |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd
    ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i
    ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd
    ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) >. , <. ( Itv ` ndx ) , ( i e. { <. x , y
    >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <.
    x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> {
    k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( (
    ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. (
    2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) >. } sSet <. (
    LineG ` ndx ) , ( f e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 )
    + ( y ^ 2 ) ) < 9 ) } , g e. ( { <. x , y >. | ( x e. RR /\ y e. RR /\ ( (
    x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } \ { f } ) |-> { h e. { <. x , y >. | ( x e.
    RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | ( h e. ( f ( i e. {
    <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ,
    j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^
    2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) =
    1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\
    ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) g )
    \/ f e. ( h ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\
    ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0
    <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) )
    ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd
    ` k ) ) ) } ) g ) \/ g e. ( f ( i e. { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x
    e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + (
    t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) h ) ) } ) >. ) e. ( ( TarskiG i^i ( `'
    TarskiGDim>= " { 2 } ) ) \ ( `' TarskiGDim>= " { 3 } ) ) $=
    cnx cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj
      cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co cmpo
      cop cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo cop ctp cnx clng cfv vf vg vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif vh cv vf cv
      vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi
      cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv
      wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co
      vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel vg
      cv vf cv vh cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab crab cmpo cop csts co vx vy vt vf vg vh vi vj vk vs ppkleing vx vy
      vt vf vg vh vi vj vk vs ppkleinld vx vy vt vf vg vh vi vj vk vs
      ppkleinud pp2dim $.
$}

${
  pp2neg.1 $e |- G e. ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) $.
  pp2neg.2 $e |- G e/ TarskiGE $.
  $( Use a single witness in both factors of the difference. $)
  pp2neg $p |- ( ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) \ TarskiGE ) =/= (/) $=
    cG cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif
      cstrkge cdif cG cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3
      csn cima cdif cstrkge cdif wcel cG cstrkg cstrkgld ccnv c2 csn cima cin
      cstrkgld ccnv c3 csn cima cdif wcel cG cstrkge wcel wn wa cG cstrkg
      cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif wcel cG
      cstrkge wcel wn pp2neg.1 cG cstrkge pp2neg.2 neli pm3.2i cG cstrkg
      cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif cstrkge
      eldif mpbir ne0ii $.
$}

${
  $d f g h i j k s t x y $.
  $( A two-dimensional neutral model refuting A10 exists. $)
  pp2kleinne $p |- ( ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) \ TarskiGE ) =/= (/) $=
    cnx cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj
      cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co cmpo
      cop cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo cop ctp cnx clng cfv vf vg vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif vh cv vf cv
      vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi
      cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv
      wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co
      vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel vg
      cv vf cv vh cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel w3o vh vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab crab cmpo cop csts co vx vy vt vf vg vh vi vj vk vs ppklein2 vx vy
      vt vf vg vh vi vj vk vs ppkleinnot pp2neg $.
$}

${
  $( Model separation for A10 with both dimension conditions and full set
    continuity. This is a statement about two nonempty classes. $)
  pp2indep $p |- ( ( ( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `'
    TarskiGDim>= " { 3 } ) ) i^i TarskiGE ) =/= (/) /\ ( ( ( TarskiG i^i ( `'
    TarskiGDim>= " { 2 } ) ) \ ( `' TarskiGDim>= " { 3 } ) ) \ TarskiGE ) =/=
    (/) ) $=
    cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3 csn cima cdif
      cstrkge cin c0 wne cstrkg cstrkgld ccnv c2 csn cima cin cstrkgld ccnv c3
      csn cima cdif cstrkge cdif c0 wne pp2flatne pp2kleinne pm3.2i $.
$}
