${
  $d r q i j k s t X $.
  $d r q i j k s t Y $.
  $d r q i j k s t Z $.
  $d r q i j k s t U $.
  $d i j k s t P $.
  $d s t D $.
  $d s t ph $.
  $d i j ph $.
  ppcompd.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 ) + (
    q ^ 2 ) ) < 9 ) } $.
  ppcompd.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppcompd.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppcompd.x $e |- ( ph -> X e. P ) $.
  ppcompd.y $e |- ( ph -> Y e. P ) $.
  ppcompd.z $e |- ( ph -> Z e. P ) $.
  ppcompd.u $e |- ( ph -> U e. P ) $.
  ppcompd.n $e |- ( ph -> X =/= Y ) $.
$( Eliminate the affine weights before assuming interval membership. $)
  ppcompd $p |- ( ph -> ( Y e. ( X I Z ) -> ( Z D U ) = ( ( ( ( ( sqrt ` ( Y
    D Z ) ) + ( ( sqrt ` ( X D Y ) ) x. ( sqrt ` ( ( ( Y D Z ) - 1 ) / ( ( X
    D Y ) - 1 ) ) ) ) ) x. ( sqrt ` ( Y D U ) ) ) - ( ( sqrt ` ( ( ( Y D Z )
    - 1 ) / ( ( X D Y ) - 1 ) ) ) x. ( sqrt ` ( X D U ) ) ) ) ^ 2 ) ) ) $=
    wph cY cX cZ cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul
      co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd
      cfv cmul co caddc co cY c2nd cfv wceq wa wa vt cr wrex vs cr wrex cZ cU
      cD co cY cZ cD co csqrt cfv cX cY cD co csqrt cfv cY cZ cD co c1 cmin
      co cX cY cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co cY cU cD
      co csqrt cfv cmul co cY cZ cD co c1 cmin co cX cY cD co c1 cmin co cdiv
      co csqrt cfv cX cU cD co csqrt cfv cmul co cmin co c2 cexp co wceq wph
      vt cP vi vj vk cI cX cZ cY vs ppcompd.i ppcompd.x ppcompd.z ppcompd.y
      cP cvv wcel wph vr vq cP ppcompd.p ppdiskex a1i ppitv wph cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cZ c1st cfv cmul co caddc co cY c1st cfv wceq vs cv
      cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq
      wa wa cZ cU cD co cY cZ cD co csqrt cfv cX cY cD co csqrt cfv cY cZ cD
      co c1 cmin co cX cY cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co
      cY cU cD co csqrt cfv cmul co cY cZ cD co c1 cmin co cX cY cD co c1
      cmin co cdiv co csqrt cfv cX cU cD co csqrt cfv cmul co cmin co c2 cexp
      co wceq vs vt cr cr wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cZ c1st cfv cmul co caddc co cY c1st cfv wceq vs cv
      cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq
      wa wa cZ cU cD co cY cZ cD co csqrt cfv cX cY cD co csqrt cfv cY cZ cD
      co c1 cmin co cX cY cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co
      cY cU cD co csqrt cfv cmul co cY cZ cD co c1 cmin co cX cY cD co c1
      cmin co cdiv co csqrt cfv cX cU cD co csqrt cfv cmul co cmin co c2 cexp
      co wceq wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co
      vt cv cZ c1st cfv cmul co caddc co cY c1st cfv wceq vs cv cX c2nd cfv
      cmul co vt cv cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wa wa wa vq
      vr cD cP vs cv vt cv cU vi vj cX cY cZ ppcompd.p ppcompd.d wph cX cP
      wcel vs cv cr wcel vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ
      c1st cfv cmul co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt
      cv cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wa wa ppcompd.x
      ad2antrr wph cY cP wcel vs cv cr wcel vt cv cr wcel wa cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cZ c1st cfv cmul co caddc co cY c1st cfv wceq vs cv
      cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq
      wa wa ppcompd.y ad2antrr wph cZ cP wcel vs cv cr wcel vt cv cr wcel wa
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cY c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cY
      c2nd cfv wceq wa wa ppcompd.z ad2antrr wph cU cP wcel vs cv cr wcel vt
      cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc
      co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co
      caddc co cY c2nd cfv wceq wa wa ppcompd.u ad2antrr wph cX cY wne vs cv
      cr wcel vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
      cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv
      cmul co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ
      c2nd cfv cmul co caddc co cY c2nd cfv wceq wa wa ppcompd.n ad2antrr wph
      vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv
      vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv
      cmul co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ
      c2nd cfv cmul co caddc co cY c2nd cfv wceq wa wa simplrl wph vs cv cr
      wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul
      co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd
      cfv cmul co caddc co cY c2nd cfv wceq wa wa simplrr wph vs cv cr wcel
      vt cv cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul
      co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd
      cfv cmul co caddc co cY c2nd cfv wceq wa wa simpr ppchain ex rexlimdvva
      sylbid $.
$}

${
  $d r q i j k s t x $.
  $d r q i j k s t y $.
  $d r q i j k s t z $.
  $d r q i j k s t u $.
  $d i j k s t P $.
  $d s t D $.
  $d x y z u P $.
  ppma5safe.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 ) +
    ( q ^ 2 ) ) < 9 ) } $.
  ppma5safe.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppma5safe.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
    ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( The four-point comparison law on the open disk. $)
  ppma5safe $p |- A. x e. P A. y e. P A. z e. P A. u e. P ( ( x =/= y /\ y e.
    ( x I z ) ) -> ( z D u ) = ( ( ( ( ( sqrt ` ( y D z ) ) + ( ( sqrt ` ( x
    D y ) ) x. ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1 ) ) ) ) ) x. (
    sqrt ` ( y D u ) ) ) - ( ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1 )
    ) ) x. ( sqrt ` ( x D u ) ) ) ) ^ 2 ) ) $=
    vx cv vy cv wne vy cv vx cv vz cv cI co wcel wa vz cv vu cv cD co vy cv
      vz cv cD co csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz cv cD co c1
      cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co
      vy cv vu cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin co vx cv
      vy cv cD co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD co csqrt cfv
      cmul co cmin co c2 cexp co wceq wi vu cP wral vz cP wral vx vy cP vx cv
      cP wcel vy cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel
      wa vz cv vu cv cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co
      csqrt cfv vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co
      cdiv co csqrt cfv cmul co caddc co vy cv vu cv cD co csqrt cfv cmul co
      vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt
      cfv vx cv vu cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi vu
      cP wral vz cP vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vx cv vy
      cv wne vy cv vx cv vz cv cI co wcel wa vz cv vu cv cD co vy cv vz cv cD
      co csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz cv cD co c1 cmin co
      vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co vy cv
      vu cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin co vx cv vy cv
      cD co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD co csqrt cfv cmul co
      cmin co c2 cexp co wceq wi vu cP vx cv cP wcel vy cv cP wcel wa vz cv
      cP wcel wa vu cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co
      wcel vz cv vu cv cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co
      csqrt cfv vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co
      cdiv co csqrt cfv cmul co caddc co vy cv vu cv cD co csqrt cfv cmul co
      vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt
      cfv vx cv vu cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq vx cv
      cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa vx cv vy cv
      wne vy cv vx cv vz cv cI co wcel vz cv vu cv cD co vy cv vz cv cD co
      csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz cv cD co c1 cmin co vx
      cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co vy cv vu
      cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin co vx cv vy cv cD
      co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD co csqrt cfv cmul co
      cmin co c2 cexp co wceq wi vx cv cP wcel vy cv cP wcel wa vz cv cP wcel
      wa vu cv cP wcel wa vx cv vy cv wne wa vt cD cP vu cv vi vj vk cI vx cv
      vy cv vz cv vs vr vq ppma5safe.p ppma5safe.d ppma5safe.i vx cv cP wcel
      vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa vx cv cP wcel vx cv
      vy cv wne vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vx cv cP wcel
      vu cv cP wcel vx cv cP wcel vy cv cP wcel wa vx cv cP wcel vz cv cP
      wcel vx cv cP wcel vx cv cP wcel vy cv cP wcel vx cv cP wcel id adantr
      adantr adantr adantr vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu
      cv cP wcel wa vy cv cP wcel vx cv vy cv wne vx cv cP wcel vy cv cP wcel
      wa vz cv cP wcel wa vy cv cP wcel vu cv cP wcel vx cv cP wcel vy cv cP
      wcel wa vy cv cP wcel vz cv cP wcel vx cv cP wcel vy cv cP wcel simpr
      adantr adantr adantr vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu
      cv cP wcel wa vz cv cP wcel vx cv vy cv wne vx cv cP wcel vy cv cP wcel
      wa vz cv cP wcel wa vz cv cP wcel vu cv cP wcel vx cv cP wcel vy cv cP
      wcel wa vz cv cP wcel simpr adantr adantr vx cv cP wcel vy cv cP wcel
      wa vz cv cP wcel wa vu cv cP wcel wa vu cv cP wcel vx cv vy cv wne vx
      cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel simpr adantr
      vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa vx cv
      vy cv wne simpr ppcompd ex impd ralrimiva ralrimiva rgen2a $.
$}
