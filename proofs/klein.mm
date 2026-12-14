${
  $d x y i j k s t a b $.
  $d i j k s t a b P $.
  $d a b I $.
  $d a b G $.
  ppanti.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppanti.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppanti.base $e |- P = ( Base ` G ) $.
  ppanti.itv $e |- I = ( Itv ` G ) $.
$( Any structure with this carrier and these intervals fails A10. $)
  ppanti $p |- G e/ TarskiGE $=
    cG cstrkge wnel wtru cP cc0 cc0 cop cG cI c2 c2 cop c2 cneg c2 cneg cop
      c2 c2 cneg cop c2 cneg c2 cop va vb ppanti.base ppanti.itv c2 cneg c2
      cneg cop cP wcel wtru vx vy cP ppanti.p ppdiskpx a1i c2 c2 cneg cop cP
      wcel wtru vx vy cP ppanti.p ppdiskpy a1i c2 cneg c2 cop cP wcel wtru vx
      vy cP ppanti.p ppdiskpz a1i cc0 cc0 cop cP wcel wtru vx vy cP ppanti.p
      ppdiskpu a1i c2 c2 cop cP wcel wtru vx vy cP ppanti.p ppdiskpv a1i cc0
      cc0 cop c2 cneg c2 cneg cop c2 c2 cop cI co wcel wtru vx vy vt cP vi vj
      vk cI vs ppanti.p ppanti.i ppmid1 a1i cc0 cc0 cop c2 c2 cneg cop c2
      cneg c2 cop cI co wcel wtru vx vy vt cP vi vj vk cI vs ppanti.p
      ppanti.i ppmid2 a1i c2 cneg c2 cneg cop cc0 cc0 cop wne wtru ppdiskxu
      a1i c2 c2 cneg cop c2 cneg c2 cneg cop va cv cI co wcel c2 cneg c2 cop
      c2 cneg c2 cneg cop vb cv cI co wcel c2 c2 cop va cv vb cv cI co wcel
      w3a vb cP wrex va cP wrex wn wtru vx vy vt cP vi vj vk cI vs va vb
      ppanti.p ppanti.i ppfail a1i ppnegax mptru $.
$}

${
  $d x y i j k s t a b $.
  $d i j k s t a b P $.
  $d a b I $.
  $d a b D $.
  $d a b L $.
  ppstructure.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 )
    + ( y ^ 2 ) ) < 9 ) } $.
  ppstructure.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
    ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( Changing the distance or line entries cannot repair the missing chord. $)
  ppantistruct $p |- ( { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >.
    , <. ( Itv ` ndx ) , I >. } sSet <. ( LineG ` ndx ) , L >. ) e/ TarskiGE
    $=
    vx vy vt cP vi vj vk cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv
      cI cop ctp cnx clng cfv cL cop csts co cI vs ppstructure.p
      ppstructure.i cD cP cnx cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv
      cI cop ctp cnx clng cfv cL cop csts co cI cL cnx cbs cfv cP cop cnx cds
      cfv cD cop cnx citv cfv cI cop ctp vx vy cP ppstructure.p ppdiskex cnx
      cbs cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp eqid cnx cbs
      cfv cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp cnx clng cfv cL
      cop csts co eqid ppmbase cD cP cnx cbs cfv cP cop cnx cds cfv cD cop
      cnx citv cfv cI cop ctp cnx clng cfv cL cop csts co cI cL cnx cbs cfv
      cP cop cnx cds cfv cD cop cnx citv cfv cI cop ctp vt cP vi vj vk cI vs
      vx vy cP ppstructure.p ppdiskex ppstructure.i ppmiex cnx cbs cfv cP cop
      cnx cds cfv cD cop cnx citv cfv cI cop ctp eqid cnx cbs cfv cP cop cnx
      cds cfv cD cop cnx citv cfv cI cop ctp cnx clng cfv cL cop csts co eqid
      ppmitv ppanti $.
$}

${
  $d x y i j k s t a b f g h $.
$( Explicit Klein structure outside TarskiGE. No essential hypotheses. $)
  ppkleinnot $p |- ( { <. ( Base ` ndx ) , { <. x , y >. | ( x e. RR /\ y e.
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
    ) ) ) } ) h ) ) } ) >. ) e/ TarskiGE $=
    vx vy vt vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab c9
      vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv
      cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv
      cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv
      c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co
      caddc co cmin co cmul co cdiv co cmpo vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vi vj
      vk vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi
      cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st
      cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co
      caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab crab cmpo vf vg vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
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
      copab crab cmpo vs vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab eqid vi vj vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv
      vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd
      cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq
      wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo
      eqid ppantistruct $.
$}
