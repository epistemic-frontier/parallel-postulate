${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j k s t U $.
  $d i j k s t V $.
  $d x y X $.
  $d x y Y $.
  $d x y Z $.
  $d x y U $.
  $d x y V $.
  $d i j ph $.
  $d a I $.
  $d a P $.
  $d a X $.
  $d a Y $.
  $d a U $.
  $d a V $.
  $d r p X $.
  $d r p Y $.
  $d r p Z $.
  $d r p U $.
  $d r p V $.
  $d r p I $.
  $d r p P $.
  $d r p a $.
  $d r p ph $.
  $d r p i $.
  $d r p j $.
  $d r p k $.
  $d r p s $.
  $d r p t $.
  $d r p x $.
  $d r p y $.
  $d r p h $.
  $d r p l $.
  $d r p m $.
  $d r p n $.
  $d h l X $.
  $d h l Y $.
  $d h l U $.
  $d h l V $.
  $d h l Z $.
  $d h l I $.
  $d h l P $.
  $d h l a $.
  $d h l i $.
  $d h l j $.
  $d h l k $.
  $d h l s $.
  $d h l t $.
  $d h l m $.
  $d h l n $.
  $d h l ph $.
  $d m n X $.
  $d m n Y $.
  $d m n U $.
  $d m n V $.
  $d m n Z $.
  $d m n I $.
  $d m n P $.
  $d m n a $.
  $d m n i $.
  $d m n j $.
  $d m n k $.
  $d m n s $.
  $d m n t $.
  $d m n ph $.
  ppasch7d.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } $.
  ppasch7d.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppasch7d.1 $e |- ( ph -> X e. P ) $.
  ppasch7d.2 $e |- ( ph -> Y e. P ) $.
  ppasch7d.3 $e |- ( ph -> Z e. P ) $.
  ppasch7d.4 $e |- ( ph -> U e. P ) $.
  ppasch7d.5 $e |- ( ph -> V e. P ) $.
$( Inner Pasch on the open disk. $)
  ppasch7d $p |- ( ph -> ( ( U e. ( X I Z ) /\ V e. ( Y I Z ) ) -> E. a e. P
    ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) ) $=
    wph vx vy vt cP cU vi vj vk cI cV cX cY cZ vs vr va ppasch7d.p ppasch7d.i
      wph vr cv cc0 c1 cicc co wcel wa vx vy cU cY cP c1 vr cv cmin co vr cv
      ppasch7d.p wph cU cP wcel vr cv cc0 c1 cicc co wcel ppasch7d.4 adantr
      wph cY cP wcel vr cv cc0 c1 cicc co wcel ppasch7d.2 adantr wph vr cv cc0
      c1 cicc co wcel wa c1 vr cv wph vr cv cc0 c1 cicc co wcel wa 1red wph vr
      cv cc0 c1 cicc co wcel wa vr cv wph vr cv cc0 c1 cicc co wcel simpr
      ppunitre resubcld wph vr cv cc0 c1 cicc co wcel wa vr cv wph vr cv cc0
      c1 cicc co wcel simpr ppunitre wph vr cv cc0 c1 cicc co wcel wa cc0 c1
      vr cv cmin co cle wbr vr cv c1 cle wbr wph vr cv cc0 c1 cicc co wcel wa
      vr cv cr wcel cc0 vr cv cle wbr vr cv c1 cle wbr wph vr cv cc0 c1 cicc
      co wcel wa vr cv cc0 c1 cicc co wcel vr cv cr wcel cc0 vr cv cle wbr vr
      cv c1 cle wbr w3a wph vr cv cc0 c1 cicc co wcel simpr vr cv elicc01
      sylib simp3d wph vr cv cc0 c1 cicc co wcel wa c1 vr cv wph vr cv cc0 c1
      cicc co wcel wa 1red wph vr cv cc0 c1 cicc co wcel wa vr cv wph vr cv
      cc0 c1 cicc co wcel simpr ppunitre subge0d mpbird wph vr cv cc0 c1 cicc
      co wcel wa vr cv cr wcel cc0 vr cv cle wbr vr cv c1 cle wbr wph vr cv
      cc0 c1 cicc co wcel wa vr cv cc0 c1 cicc co wcel vr cv cr wcel cc0 vr cv
      cle wbr vr cv c1 cle wbr w3a wph vr cv cc0 c1 cicc co wcel simpr vr cv
      elicc01 sylib simp2d wph vr cv cc0 c1 cicc co wcel wa c1 vr cv wph vr cv
      cc0 c1 cicc co wcel wa 1cnd wph vr cv cc0 c1 cicc co wcel wa vr cv wph
      vr cv cc0 c1 cicc co wcel wa vr cv wph vr cv cc0 c1 cicc co wcel simpr
      ppunitre recnd npcand ppdiskcvxd ppasch7d.1 ppasch7d.2 ppasch7d.3
      ppasch7d.4 ppasch7d.5 ppaschred $.
$}

${
  $( Retain the first of two membership facts under a further premise. $)
  ppkeepmem $p |- ( ( ( ( ph /\ x e. A ) /\ y e. A ) /\ ps ) -> x e. A ) $=
    wph vx cv cA wcel wa vy cv cA wcel wa vx cv cA wcel wps wph vx cv cA wcel
      wa vx cv cA wcel vy cv cA wcel wph vx cv cA wcel simpr adantr adantr $.
$}

${
  $d A x $.
  $d ph x $.
  $d ph y $.
  $d x y $.
  ppgenpair.1 $e |- ( ( ( ph /\ y e. A ) /\ x e. A ) -> ps ) $.
  $( Generalize two successive memberships in the same domain. $)
  ppgenpair $p |- ( ph -> A. y e. A A. x e. A ps ) $=
    wph wps vx cA wral vy cA wph vy cv cA wcel wa wps vx cA ppgenpair.1
      ralrimiva ralrimiva $.
$}

${
  ppaddmem.1 $e |- ( ph -> ps ) $.
  $( Keep a conclusion when adjoining membership and a further premise. $)
  ppaddmem $p |- ( ( ( ph /\ x e. A ) /\ ch ) -> ps ) $=
    wph vx cv cA wcel wa wps wch wph wps vx cv cA wcel ppaddmem.1 adantr
      adantr $.
$}

${
  $d x y i j k s t a b c d u v $.
  $d i j k s t a b c d u v P $.
  $d a b c d u v I $.
  ppasch7all.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 )
    + ( y ^ 2 ) ) < 9 ) } $.
  ppasch7all.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
    ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( Quantify all five input points as in the TarskiGB conjunct. $)
  ppasch7all $p |- A. b e. P A. c e. P A. d e. P A. u e. P A. v e. P ( ( u e.
    ( b I d ) /\ v e. ( c I d ) ) -> E. a e. P ( a e. ( u I c ) /\ a e. ( v I
    b ) ) ) $=
    vu cv vb cv vd cv cI co wcel vv cv vc cv vd cv cI co wcel wa va cv vu cv
      vc cv cI co wcel va cv vv cv vb cv cI co wcel wa va cP wrex wi vv cP
      wral vu cP wral vd cP wral vc cP wral vb cP vb cv cP wcel vu cv vb cv vd
      cv cI co wcel vv cv vc cv vd cv cI co wcel wa va cv vu cv vc cv cI co
      wcel va cv vv cv vb cv cI co wcel wa va cP wrex wi vv cP wral vu cP wral
      vd vc cP vb cv cP wcel vc cv cP wcel wa vd cv cP wcel wa vu cv vb cv vd
      cv cI co wcel vv cv vc cv vd cv cI co wcel wa va cv vu cv vc cv cI co
      wcel va cv vv cv vb cv cI co wcel wa va cP wrex wi vv vu cP vb cv cP
      wcel vc cv cP wcel wa vd cv cP wcel wa vu cv cP wcel wa vv cv cP wcel wa
      vx vy vt cP vu cv vi vj vk cI vv cv vb cv vc cv vd cv vs va ppasch7all.p
      ppasch7all.i vb cv cP wcel vc cv cP wcel wa vd cv cP wcel wa vb cv cP
      wcel vv cv cP wcel vu cP vb cv cP wcel vb cv cP wcel vd cv cP wcel vc cP
      vb cv cP wcel id ppaddmem ppaddmem vb cv cP wcel vc cv cP wcel wa vd cv
      cP wcel wa vu cv cP wcel wa vc cv cP wcel vv cv cP wcel vb cv cP wcel vu
      cv cP wcel vc vd cP ppkeepmem adantr vb cv cP wcel vc cv cP wcel wa vv
      cv cP wcel vd vu cP ppkeepmem vb cv cP wcel vc cv cP wcel wa vd cv cP
      wcel wa vu cv cP wcel wa vu cv cP wcel vv cv cP wcel vb cv cP wcel vc cv
      cP wcel wa vd cv cP wcel wa vu cv cP wcel simpr adantr vb cv cP wcel vc
      cv cP wcel wa vd cv cP wcel wa vu cv cP wcel wa vv cv cP wcel simpr
      ppasch7d ppgenpair ppgenpair rgen $.
$}

${
  $d x y i j k s t a b c d u v $.
$( Inner Pasch with the open disk and its interval operation expanded. $)
  ppasch7closed $p |- A. b e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^
    2 ) + ( y ^ 2 ) ) < 9 ) } A. c e. { <. x , y >. | ( x e. RR /\ y e. RR /\
    ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } A. d e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } A. u e. { <. x , y >. | ( x e.
    RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } A. v e. { <. x , y >.
    | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ( ( u e. ( b
    ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) )
    < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y
    ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x
    ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t
    /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) =
    ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd `
    k ) ) ) } ) d ) /\ v e. ( c ( i e. { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\
    y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | (
    x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t
    e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) )
    + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x.
    ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) d ) ) -> E. a e. { <. x , y >. | (
    x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ( a e. ( u ( i e.
    { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) }
    , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) )
    < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st `
    k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) )
    } ) c ) /\ a e. ( v ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x
    ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR
    /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR
    /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) b ) ) ) $=
    vx vy vv vu vt vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab vi vj vk vi vj vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo vs va vb
      vc vd vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab eqid vi vj vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo eqid
      ppasch7all $.
$}
