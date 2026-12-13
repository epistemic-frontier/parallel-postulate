${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppalphare.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppalphare.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppalphare.m1 $e |- ( ph -> X e. P ) $.
  ppalphare.m2 $e |- ( ph -> Y e. P ) $.
  ppalphare.m3 $e |- ( ph -> Z e. P ) $.
  ppalphare.ne $e |- ( ph -> X =/= Y ) $.
  ppalphare.r1 $e |- ( ph -> S e. RR ) $.
  ppalphare.r2 $e |- ( ph -> T e. RR ) $.
  ppalphare.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( (
    ( S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( The first lift coefficient is real. $)
  ppalphare $p |- ( ph -> ( ( sqrt ` ( 9 - ( ( ( 1st ` Y ) x. ( 1st ` Y ) ) +
    ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) / ( T x. ( sqrt ` ( 9 - ( ( ( 1st `
    Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) ) ) ) ) e. RR )
    $=
    wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ
      c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co wph vv
      vu cY cP ppalphare.p ppalphare.m2 pplifthre wph cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv ppalphare.r2 wph vv vu cZ cP ppalphare.p ppalphare.m3 pplifthre
      remulcld wph cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co wph cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv ppalphare.r2 wph vv vu cZ cP ppalphare.p ppalphare.m3 pplifthre wph
      vv vu cD cP cS cT vi vj cX cY cZ ppalphare.p ppalphare.d ppalphare.m1
      ppalphare.m2 ppalphare.m3 ppalphare.ne ppalphare.r1 ppalphare.r2
      ppalphare.aff ppweightpos wph vv vu cZ cP ppalphare.p ppalphare.m3
      pplifthpos mulgt0d gt0ne0d redivcld $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppbetare.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppbetare.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppbetare.m1 $e |- ( ph -> X e. P ) $.
  ppbetare.m2 $e |- ( ph -> Y e. P ) $.
  ppbetare.m3 $e |- ( ph -> Z e. P ) $.
  ppbetare.ne $e |- ( ph -> X =/= Y ) $.
  ppbetare.r1 $e |- ( ph -> S e. RR ) $.
  ppbetare.r2 $e |- ( ph -> T e. RR ) $.
  ppbetare.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( The second lift coefficient is real. $)
  ppbetare $p |- ( ph -> ( ( S x. ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. ( 1st ` X
    ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) / ( T x. ( sqrt ` ( 9 - ( (
    ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) ) ) ) )
    e. RR ) $=
    wph cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      wph cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul
      co caddc co cmin co csqrt cfv ppbetare.r1 wph vv vu cX cP ppbetare.p
      ppbetare.m1 pplifthre remulcld wph cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      ppbetare.r2 wph vv vu cZ cP ppbetare.p ppbetare.m3 pplifthre remulcld
      wph cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co wph cT c9 cZ c1st cfv cZ c1st cfv
      cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      ppbetare.r2 wph vv vu cZ cP ppbetare.p ppbetare.m3 pplifthre wph vv vu
      cD cP cS cT vi vj cX cY cZ ppbetare.p ppbetare.d ppbetare.m1
      ppbetare.m2 ppbetare.m3 ppbetare.ne ppbetare.r1 ppbetare.r2
      ppbetare.aff ppweightpos wph vv vu cZ cP ppbetare.p ppbetare.m3
      pplifthpos mulgt0d gt0ne0d redivcld $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppbetann.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppbetann.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppbetann.m1 $e |- ( ph -> X e. P ) $.
  ppbetann.m2 $e |- ( ph -> Y e. P ) $.
  ppbetann.m3 $e |- ( ph -> Z e. P ) $.
  ppbetann.ne $e |- ( ph -> X =/= Y ) $.
  ppbetann.r1 $e |- ( ph -> S e. RR ) $.
  ppbetann.r2 $e |- ( ph -> T e. RR ) $.
  ppbetann.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( Nonnegative affine weights select the nonnegative branch. $)
  ppbetann $p |- ( ph -> 0 <_ ( ( S x. ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. (
    1st ` X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) / ( T x. ( sqrt ` (
    9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) )
    ) ) ) ) $=
    wph cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      wph cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul
      co caddc co cmin co csqrt cfv ppbetann.r1 wph vv vu cX cP ppbetann.p
      ppbetann.m1 pplifthre remulcld wph cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      wph cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul
      co caddc co cmin co csqrt cfv ppbetann.r2 wph vv vu cZ cP ppbetann.p
      ppbetann.m3 pplifthre remulcld wph cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      ppbetann.r2 wph vv vu cZ cP ppbetann.p ppbetann.m3 pplifthre wph vv vu
      cD cP cS cT vi vj cX cY cZ ppbetann.p ppbetann.d ppbetann.m1
      ppbetann.m2 ppbetann.m3 ppbetann.ne ppbetann.r1 ppbetann.r2
      ppbetann.aff ppweightpos wph vv vu cZ cP ppbetann.p ppbetann.m3
      pplifthpos mulgt0d elrpd wph cS c9 cX c1st cfv cX c1st cfv cmul co cX
      c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv ppbetann.r1 wph
      vv vu cX cP ppbetann.p ppbetann.m1 pplifthre wph cc0 cS cle wbr cc0 cT
      cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0 cT cle wbr cS cT
      caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cY c2nd cfv wceq wa ppbetann.aff simpld simp1d wph cc0 c9 cX
      c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co
      cmin co csqrt cfv cc0 cr wcel wph 0re a1i wph vv vu cX cP ppbetann.p
      ppbetann.m1 pplifthre wph vv vu cX cP ppbetann.p ppbetann.m1 pplifthpos
      ltled mulge0d divge0d $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  $d u v i j U $.
  ppaffheight.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 )
    + ( v ^ 2 ) ) < 9 ) } $.
  ppaffheight.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x.
    ( 1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppaffheight.m1 $e |- ( ph -> X e. P ) $.
  ppaffheight.m2 $e |- ( ph -> Y e. P ) $.
  ppaffheight.m3 $e |- ( ph -> Z e. P ) $.
  ppaffheight.m4 $e |- ( ph -> U e. P ) $.
  ppaffheight.ne $e |- ( ph -> X =/= Y ) $.
  ppaffheight.r1 $e |- ( ph -> S e. RR ) $.
  ppaffheight.r2 $e |- ( ph -> T e. RR ) $.
  ppaffheight.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ (
    ( ( S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x.
    ( 2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( Use the normalized Lorentz pairing and cancel the height of the fourth point. $)
  ppaffheight $p |- ( ph -> ( ( sqrt ` ( 9 - ( ( ( 1st ` Y ) x. ( 1st ` Y ) )
    + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) x. ( sqrt ` ( Y D U ) ) ) = ( ( (
    S x. ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. ( 1st ` X ) ) + ( ( 2nd ` X ) x. (
    2nd ` X ) ) ) ) ) ) x. ( sqrt ` ( X D U ) ) ) + ( ( T x. ( sqrt ` ( 9 - (
    ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) ) ) )
    x. ( sqrt ` ( Z D U ) ) ) ) ) $=
    wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co csqrt cfv c9 cX c1st cfv cX c1st cfv cmul co cX c2nd
      cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cS cT c9 cZ c1st cfv
      cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co
      csqrt cfv c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv
      cmul co caddc co cmin co csqrt cfv cX cU cD co csqrt cfv cY cU cD co
      csqrt cfv cZ cU cD co csqrt cfv wph vv vu cY cP ppaffheight.p
      ppaffheight.m2 pplifthre wph vv vu cX cP ppaffheight.p ppaffheight.m1
      pplifthre wph vv vu cZ cP ppaffheight.p ppaffheight.m3 pplifthre wph vv
      vu cU cP ppaffheight.p ppaffheight.m4 pplifthre wph vv vu cX cU cD cP
      vi vj ppaffheight.p ppaffheight.d ppaffheight.m1 ppaffheight.m4
      ppliftmre wph vv vu cY cU cD cP vi vj ppaffheight.p ppaffheight.d
      ppaffheight.m2 ppaffheight.m4 ppliftmre wph vv vu cZ cU cD cP vi vj
      ppaffheight.p ppaffheight.d ppaffheight.m3 ppaffheight.m4 ppliftmre
      ppaffheight.r1 ppaffheight.r2 wph c9 cU c1st cfv cU c1st cfv cmul co cU
      c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv wph vv vu cU cP
      ppaffheight.p ppaffheight.m4 pplifthpos gt0ne0d wph c9 cY c1st cfv cU
      c1st cfv cmul co cY c2nd cfv cU c2nd cfv cmul co caddc co cmin co cS c9
      cX c1st cfv cU c1st cfv cmul co cX c2nd cfv cU c2nd cfv cmul co caddc
      co cmin co cmul co cT c9 cZ c1st cfv cU c1st cfv cmul co cZ c2nd cfv cU
      c2nd cfv cmul co caddc co cmin co cmul co caddc co c9 cY c1st cfv cY
      c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt
      cfv cY cU cD co csqrt cfv cmul co c9 cU c1st cfv cU c1st cfv cmul co cU
      c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cS c9
      cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc
      co cmin co csqrt cfv cX cU cD co csqrt cfv cmul co c9 cU c1st cfv cU
      c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv
      cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cZ cU cD co csqrt cfv
      cmul co c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co cmul co caddc co wph vv vu cD cP
      cS cT cU vi vj cX cY cZ ppaffheight.p ppaffheight.d ppaffheight.m1
      ppaffheight.m2 ppaffheight.m3 ppaffheight.m4 ppaffheight.r1
      ppaffheight.r2 ppaffheight.aff ppaffdisk wph vv vu cY cU cD cP vi vj
      ppaffheight.p ppaffheight.d ppaffheight.m2 ppaffheight.m4 ppliftpair
      wph cS c9 cX c1st cfv cU c1st cfv cmul co cX c2nd cfv cU c2nd cfv cmul
      co caddc co cmin co cmul co cS c9 cX c1st cfv cX c1st cfv cmul co cX
      c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cX cU cD co
      csqrt cfv cmul co c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cmul co cT c9 cZ
      c1st cfv cU c1st cfv cmul co cZ c2nd cfv cU c2nd cfv cmul co caddc co
      cmin co cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ
      c2nd cfv cmul co caddc co cmin co csqrt cfv cZ cU cD co csqrt cfv cmul
      co c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cmul co caddc wph c9 cX c1st cfv cU
      c1st cfv cmul co cX c2nd cfv cU c2nd cfv cmul co caddc co cmin co c9 cX
      c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co
      cmin co csqrt cfv cX cU cD co csqrt cfv cmul co c9 cU c1st cfv cU c1st
      cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cS cmul wph vv vu cX cU cD cP vi vj ppaffheight.p ppaffheight.d
      ppaffheight.m1 ppaffheight.m4 ppliftpair oveq2d wph c9 cZ c1st cfv cU
      c1st cfv cmul co cZ c2nd cfv cU c2nd cfv cmul co caddc co cmin co c9 cZ
      c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co
      cmin co csqrt cfv cZ cU cD co csqrt cfv cmul co c9 cU c1st cfv cU c1st
      cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cT cmul wph vv vu cZ cU cD cP vi vj ppaffheight.p ppaffheight.d
      ppaffheight.m3 ppaffheight.m4 ppliftpair oveq2d oveq12d 3eqtr3d
      ppafcancel $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  $d u v i j U $.
  ppaffmove.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppaffmove.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppaffmove.m1 $e |- ( ph -> X e. P ) $.
  ppaffmove.m2 $e |- ( ph -> Y e. P ) $.
  ppaffmove.m3 $e |- ( ph -> Z e. P ) $.
  ppaffmove.m4 $e |- ( ph -> U e. P ) $.
  ppaffmove.ne $e |- ( ph -> X =/= Y ) $.
  ppaffmove.r1 $e |- ( ph -> S e. RR ) $.
  ppaffmove.r2 $e |- ( ph -> T e. RR ) $.
  ppaffmove.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( (
    ( S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( A single pair of coefficients moves all fourth-point pairings. $)
  ppaffmove $p |- ( ph -> ( sqrt ` ( Z D U ) ) = ( ( ( ( sqrt ` ( 9 - ( ( (
    1st ` Y ) x. ( 1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) / ( T
    x. ( sqrt ` ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. (
    2nd ` Z ) ) ) ) ) ) ) x. ( sqrt ` ( Y D U ) ) ) - ( ( ( S x. ( sqrt ` ( 9
    - ( ( ( 1st ` X ) x. ( 1st ` X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) )
    ) / ( T x. ( sqrt ` ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z
    ) x. ( 2nd ` Z ) ) ) ) ) ) ) x. ( sqrt ` ( X D U ) ) ) ) ) $=
    wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co csqrt cfv cS c9 cX c1st cfv cX c1st cfv cmul co cX
      c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cT c9
      cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc
      co cmin co csqrt cfv cmul co cX cU cD co csqrt cfv cY cU cD co csqrt
      cfv cZ cU cD co csqrt cfv wph vv vu cY cP ppaffmove.p ppaffmove.m2
      pplifthre wph cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd
      cfv cmul co caddc co cmin co csqrt cfv ppaffmove.r1 wph vv vu cX cP
      ppaffmove.p ppaffmove.m1 pplifthre remulcld wph cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv ppaffmove.r2 wph vv vu cZ cP ppaffmove.p ppaffmove.m3 pplifthre
      remulcld wph vv vu cX cU cD cP vi vj ppaffmove.p ppaffmove.d
      ppaffmove.m1 ppaffmove.m4 ppliftmre wph vv vu cY cU cD cP vi vj
      ppaffmove.p ppaffmove.d ppaffmove.m2 ppaffmove.m4 ppliftmre wph vv vu
      cZ cU cD cP vi vj ppaffmove.p ppaffmove.d ppaffmove.m3 ppaffmove.m4
      ppliftmre wph cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co wph cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv ppaffmove.r2 wph vv vu cZ cP ppaffmove.p ppaffmove.m3 pplifthre wph
      vv vu cD cP cS cT vi vj cX cY cZ ppaffmove.p ppaffmove.d ppaffmove.m1
      ppaffmove.m2 ppaffmove.m3 ppaffmove.ne ppaffmove.r1 ppaffmove.r2
      ppaffmove.aff ppweightpos wph vv vu cZ cP ppaffmove.p ppaffmove.m3
      pplifthpos mulgt0d gt0ne0d wph vv vu cD cP cS cT cU vi vj cX cY cZ
      ppaffmove.p ppaffmove.d ppaffmove.m1 ppaffmove.m2 ppaffmove.m3
      ppaffmove.m4 ppaffmove.ne ppaffmove.r1 ppaffmove.r2 ppaffmove.aff
      ppaffheight ppafsolve $.
$}
