${
  $d x y i j k s t a b $.
  $d i j k s t a b P $.
  $d a b I $.
  ppfail.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppfail.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( No pair of points in the disk meets the three interval tests. $)
  ppfailpair $p |- ( ( T. /\ a e. P /\ b e. P ) -> -. ( <. 2 , -u 2 >. e. (
    <. -u 2 , -u 2 >. I a ) /\ <. -u 2 , 2 >. e. ( <. -u 2 , -u 2 >. I b ) /\
    <. 2 , 2 >. e. ( a I b ) ) ) $=
    wtru va cv cP wcel vb cv cP wcel w3a c2 c2 cneg cop c2 cneg c2 cneg cop
      va cv cI co wcel c2 cneg c2 cop c2 cneg c2 cneg cop vb cv cI co wcel c2
      c2 cop va cv vb cv cI co wcel w3a cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv va cv c1st
      cfv cmul co caddc co c2 wceq vs cv c2 cneg cmul co vt cv va cv c2nd cfv
      cmul co caddc co c2 cneg wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg
      cmul co vt cv vb cv c1st cfv cmul co caddc co c2 cneg wceq vs cv c2
      cneg cmul co vt cv vb cv c2nd cfv cmul co caddc co c2 wceq wa wa vt cr
      wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a vs cv va cv c1st cfv cmul co vt cv vb cv c1st cfv cmul
      co caddc co c2 wceq vs cv va cv c2nd cfv cmul co vt cv vb cv c2nd cfv
      cmul co caddc co c2 wceq wa wa vt cr wrex vs cr wrex w3a wtru va cv cP
      wcel vb cv cP wcel w3a vt va cv c1st cfv vb cv c2nd cfv va cv c2nd cfv
      vb cv c1st cfv vs wtru va cv cP wcel vb cv cP wcel w3a vx vy va cv cP
      ppfail.p wtru va cv cP wcel vb cv cP wcel simp2 ppdisk1red wtru va cv
      cP wcel vb cv cP wcel w3a vx vy va cv cP ppfail.p wtru va cv cP wcel vb
      cv cP wcel simp2 ppdisk2red wtru va cv cP wcel vb cv cP wcel w3a vx vy
      vb cv cP ppfail.p wtru va cv cP wcel vb cv cP wcel simp3 ppdisk1red
      wtru va cv cP wcel vb cv cP wcel w3a vx vy vb cv cP ppfail.p wtru va cv
      cP wcel vb cv cP wcel simp3 ppdisk2red wtru va cv cP wcel vb cv cP wcel
      w3a vx vy va cv cP ppfail.p wtru va cv cP wcel vb cv cP wcel simp2
      ppdisk1ltd wtru va cv cP wcel vb cv cP wcel w3a vx vy vb cv cP ppfail.p
      wtru va cv cP wcel vb cv cP wcel simp3 ppdisk2ltd ppcross wtru va cv cP
      wcel vb cv cP wcel w3a c2 c2 cneg cop c2 cneg c2 cneg cop va cv cI co
      wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv c2 cneg cmul co vt cv va cv c1st cfv cmul co caddc co c2 wceq
      vs cv c2 cneg cmul co vt cv va cv c2nd cfv cmul co caddc co c2 cneg
      wceq wa wa vt cr wrex vs cr wrex c2 cneg c2 cop c2 cneg c2 cneg cop vb
      cv cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv c2 cneg cmul co vt cv vb cv c1st cfv cmul co caddc co
      c2 cneg wceq vs cv c2 cneg cmul co vt cv vb cv c2nd cfv cmul co caddc
      co c2 wceq wa wa vt cr wrex vs cr wrex c2 c2 cop va cv vb cv cI co wcel
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv va cv c1st cfv cmul co vt cv vb cv c1st cfv cmul co caddc co c2 wceq
      vs cv va cv c2nd cfv cmul co vt cv vb cv c2nd cfv cmul co caddc co c2
      wceq wa wa vt cr wrex vs cr wrex wtru va cv cP wcel vb cv cP wcel w3a
      c2 c2 cneg cop c2 cneg c2 cneg cop va cv cI co wcel cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg c2
      cneg cop c1st cfv cmul co vt cv va cv c1st cfv cmul co caddc co c2 c2
      cneg cop c1st cfv wceq vs cv c2 cneg c2 cneg cop c2nd cfv cmul co vt cv
      va cv c2nd cfv cmul co caddc co c2 c2 cneg cop c2nd cfv wceq wa wa vt
      cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv va cv c1st cfv cmul co
      caddc co c2 wceq vs cv c2 cneg cmul co vt cv va cv c2nd cfv cmul co
      caddc co c2 cneg wceq wa wa vt cr wrex vs cr wrex wtru va cv cP wcel vb
      cv cP wcel w3a vt cP vi vj vk cI c2 cneg c2 cneg cop va cv c2 c2 cneg
      cop vs ppfail.i c2 cneg c2 cneg cop cP wcel wtru va cv cP wcel vb cv cP
      wcel w3a vx vy cP ppfail.p ppdiskpx a1i wtru va cv cP wcel vb cv cP
      wcel simp2 c2 c2 cneg cop cP wcel wtru va cv cP wcel vb cv cP wcel w3a
      vx vy cP ppfail.p ppdiskpy a1i cP cvv wcel wtru va cv cP wcel vb cv cP
      wcel w3a vx vy cP ppfail.p ppdiskex a1i ppitv wtru va cv cP wcel vb cv
      cP wcel w3a vt c2 cneg c2 cneg cop c1st cfv va cv c1st cfv c2 c2 cneg
      cop c1st cfv c2 cneg c2 cneg cop c2nd cfv va cv c2nd cfv c2 c2 cneg cop
      c2nd cfv c2 cneg va cv c1st cfv c2 c2 cneg va cv c2nd cfv c2 cneg vs c2
      cneg c2 cneg cop c1st cfv c2 cneg wceq wtru va cv cP wcel vb cv cP wcel
      w3a ppdiskx1 a1i wtru va cv cP wcel vb cv cP wcel w3a va cv c1st cfv
      eqidd c2 c2 cneg cop c1st cfv c2 wceq wtru va cv cP wcel vb cv cP wcel
      w3a ppdisky1 a1i c2 cneg c2 cneg cop c2nd cfv c2 cneg wceq wtru va cv
      cP wcel vb cv cP wcel w3a ppdiskx2 a1i wtru va cv cP wcel vb cv cP wcel
      w3a va cv c2nd cfv eqidd c2 c2 cneg cop c2nd cfv c2 cneg wceq wtru va
      cv cP wcel vb cv cP wcel w3a ppdisky2 a1i ppcoeq bitrd wtru va cv cP
      wcel vb cv cP wcel w3a c2 cneg c2 cop c2 cneg c2 cneg cop vb cv cI co
      wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv c2 cneg c2 cneg cop c1st cfv cmul co vt cv vb cv c1st cfv
      cmul co caddc co c2 cneg c2 cop c1st cfv wceq vs cv c2 cneg c2 cneg cop
      c2nd cfv cmul co vt cv vb cv c2nd cfv cmul co caddc co c2 cneg c2 cop
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv vb
      cv c1st cfv cmul co caddc co c2 cneg wceq vs cv c2 cneg cmul co vt cv
      vb cv c2nd cfv cmul co caddc co c2 wceq wa wa vt cr wrex vs cr wrex
      wtru va cv cP wcel vb cv cP wcel w3a vt cP vi vj vk cI c2 cneg c2 cneg
      cop vb cv c2 cneg c2 cop vs ppfail.i c2 cneg c2 cneg cop cP wcel wtru
      va cv cP wcel vb cv cP wcel w3a vx vy cP ppfail.p ppdiskpx a1i wtru va
      cv cP wcel vb cv cP wcel simp3 c2 cneg c2 cop cP wcel wtru va cv cP
      wcel vb cv cP wcel w3a vx vy cP ppfail.p ppdiskpz a1i cP cvv wcel wtru
      va cv cP wcel vb cv cP wcel w3a vx vy cP ppfail.p ppdiskex a1i ppitv
      wtru va cv cP wcel vb cv cP wcel w3a vt c2 cneg c2 cneg cop c1st cfv vb
      cv c1st cfv c2 cneg c2 cop c1st cfv c2 cneg c2 cneg cop c2nd cfv vb cv
      c2nd cfv c2 cneg c2 cop c2nd cfv c2 cneg vb cv c1st cfv c2 cneg c2 cneg
      vb cv c2nd cfv c2 vs c2 cneg c2 cneg cop c1st cfv c2 cneg wceq wtru va
      cv cP wcel vb cv cP wcel w3a ppdiskx1 a1i wtru va cv cP wcel vb cv cP
      wcel w3a vb cv c1st cfv eqidd c2 cneg c2 cop c1st cfv c2 cneg wceq wtru
      va cv cP wcel vb cv cP wcel w3a ppdiskz1 a1i c2 cneg c2 cneg cop c2nd
      cfv c2 cneg wceq wtru va cv cP wcel vb cv cP wcel w3a ppdiskx2 a1i wtru
      va cv cP wcel vb cv cP wcel w3a vb cv c2nd cfv eqidd c2 cneg c2 cop
      c2nd cfv c2 wceq wtru va cv cP wcel vb cv cP wcel w3a ppdiskz2 a1i
      ppcoeq bitrd wtru va cv cP wcel vb cv cP wcel w3a c2 c2 cop va cv vb cv
      cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv va cv c1st cfv cmul co vt cv vb cv c1st cfv cmul co
      caddc co c2 c2 cop c1st cfv wceq vs cv va cv c2nd cfv cmul co vt cv vb
      cv c2nd cfv cmul co caddc co c2 c2 cop c2nd cfv wceq wa wa vt cr wrex
      vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv va cv c1st cfv cmul co vt cv vb cv c1st cfv cmul co
      caddc co c2 wceq vs cv va cv c2nd cfv cmul co vt cv vb cv c2nd cfv cmul
      co caddc co c2 wceq wa wa vt cr wrex vs cr wrex wtru va cv cP wcel vb
      cv cP wcel w3a vt cP vi vj vk cI va cv vb cv c2 c2 cop vs ppfail.i wtru
      va cv cP wcel vb cv cP wcel simp2 wtru va cv cP wcel vb cv cP wcel
      simp3 c2 c2 cop cP wcel wtru va cv cP wcel vb cv cP wcel w3a vx vy cP
      ppfail.p ppdiskpv a1i cP cvv wcel wtru va cv cP wcel vb cv cP wcel w3a
      vx vy cP ppfail.p ppdiskex a1i ppitv wtru va cv cP wcel vb cv cP wcel
      w3a vt va cv c1st cfv vb cv c1st cfv c2 c2 cop c1st cfv va cv c2nd cfv
      vb cv c2nd cfv c2 c2 cop c2nd cfv va cv c1st cfv vb cv c1st cfv c2 va
      cv c2nd cfv vb cv c2nd cfv c2 vs wtru va cv cP wcel vb cv cP wcel w3a
      va cv c1st cfv eqidd wtru va cv cP wcel vb cv cP wcel w3a vb cv c1st
      cfv eqidd c2 c2 cop c1st cfv c2 wceq wtru va cv cP wcel vb cv cP wcel
      w3a ppdiskv1 a1i wtru va cv cP wcel vb cv cP wcel w3a va cv c2nd cfv
      eqidd wtru va cv cP wcel vb cv cP wcel w3a vb cv c2nd cfv eqidd c2 c2
      cop c2nd cfv c2 wceq wtru va cv cP wcel vb cv cP wcel w3a ppdiskv2 a1i
      ppcoeq bitrd 3anbi123d mtbird $.
$( The exact denial of the existential clause of the Euclidean axiom. $)
  ppfail $p |- -. E. a e. P E. b e. P ( <. 2 , -u 2 >. e. ( <. -u 2 , -u 2 >.
    I a ) /\ <. -u 2 , 2 >. e. ( <. -u 2 , -u 2 >. I b ) /\ <. 2 , 2 >. e. (
    a I b ) ) $=
    c2 c2 cneg cop c2 cneg c2 cneg cop va cv cI co wcel c2 cneg c2 cop c2
      cneg c2 cneg cop vb cv cI co wcel c2 c2 cop va cv vb cv cI co wcel w3a
      vb cP wrex va cP wrex wn wtru cP cI c2 c2 cop c2 cneg c2 cneg cop c2 c2
      cneg cop c2 cneg c2 cop va vb vx vy vt cP vi vj vk cI vs va vb ppfail.p
      ppfail.i ppfailpair ppnowit mptru $.
$}

${
  $d x y i j k s t a b $.
$( Closed, fully expanded five-point obstruction. No definition hypotheses. $)
  ppfailclosed $p |- -. E. a e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x
    ^ 2 ) + ( y ^ 2 ) ) < 9 ) } E. b e. { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ( <. 2 , -u 2 >. e. ( <. -u 2 , -u 2
    >. ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 )
    ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( (
    x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_
    t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) )
    = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd
    ` k ) ) ) } ) a ) /\ <. -u 2 , 2 >. e. ( <. -u 2 , -u 2 >. ( i e. { <. x
    , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e.
    { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) }
    |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2
    ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1
    ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ (
    ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) b )
    /\ <. 2 , 2 >. e. ( a ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( (
    x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR
    /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) b ) ) $=
    vx vy vt vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vi vj vk vi vj vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo vs va vb
      vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab eqid vi vj vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab crab cmpo eqid ppfail $.
$}
