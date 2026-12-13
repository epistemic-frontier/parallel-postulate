${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppaffqy.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppaffqy.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppaffqy.m1 $e |- ( ph -> X e. P ) $.
  ppaffqy.m2 $e |- ( ph -> Y e. P ) $.
  ppaffqy.m3 $e |- ( ph -> Z e. P ) $.
  ppaffqy.ne $e |- ( ph -> X =/= Y ) $.
  ppaffqy.r1 $e |- ( ph -> S e. RR ) $.
  ppaffqy.r2 $e |- ( ph -> T e. RR ) $.
  ppaffqy.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( Pair first with the middle point. $)
  ppaffqy $p |- ( ph -> ( sqrt ` ( Y D Z ) ) = ( ( ( sqrt ` ( 9 - ( ( ( 1st `
    Y ) x. ( 1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) / ( T x. (
    sqrt ` ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd `
    Z ) ) ) ) ) ) ) - ( ( ( S x. ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. ( 1st ` X
    ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) / ( T x. ( sqrt ` ( 9 - ( (
    ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) ) ) ) )
    x. ( sqrt ` ( X D Y ) ) ) ) ) $=
    wph cY cZ cD co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv
      cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cdiv co cY cY cD co csqrt cfv cmul co cS c9 cX c1st cfv cX
      c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co cX cY cD co
      csqrt cfv cmul co cmin co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
      cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cdiv co cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv
      cX c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st
      cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin
      co csqrt cfv cmul co cdiv co cX cY cD co csqrt cfv cmul co cmin co wph
      cY cZ cD co csqrt cfv cZ cY cD co csqrt cfv c9 cY c1st cfv cY c1st cfv
      cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT
      c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co cY cY cD co csqrt cfv cmul
      co cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv
      cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co cdiv co cX cY cD co csqrt cfv cmul co cmin co wph vv vu cY cZ cD cP
      vi vj ppaffqy.p ppaffqy.d ppaffqy.m2 ppaffqy.m3 ppliftmcom wph vv vu cD
      cP cS cT cY vi vj cX cY cZ ppaffqy.p ppaffqy.d ppaffqy.m1 ppaffqy.m2
      ppaffqy.m3 ppaffqy.m2 ppaffqy.ne ppaffqy.r1 ppaffqy.r2 ppaffqy.aff
      ppaffmove eqtrd wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
      c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st
      cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cdiv co cY cY cD co csqrt cfv cmul co c9 cY c1st cfv cY c1st
      cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv
      cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co cS c9 cX c1st cfv cX c1st
      cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv
      cmul co caddc co cmin co csqrt cfv cmul co cdiv co cX cY cD co csqrt
      cfv cmul co cmin wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
      c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st
      cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cdiv co cY cY cD co csqrt cfv cmul co c9 cY c1st cfv cY c1st
      cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv
      cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co c1 cmul co c9 cY c1st cfv cY
      c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt
      cfv cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co cdiv co wph cY cY cD co csqrt cfv
      c1 c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ
      c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co
      cmul wph vv vu cY cD cP vi vj ppaffqy.p ppaffqy.d ppaffqy.m2 ppliftm1
      oveq2d wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
      cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cdiv co wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
      cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cdiv co wph vv vu cD cP cS cT vi vj cX cY cZ ppaffqy.p ppaffqy.d
      ppaffqy.m1 ppaffqy.m2 ppaffqy.m3 ppaffqy.ne ppaffqy.r1 ppaffqy.r2
      ppaffqy.aff ppalphare recnd mulridd eqtrd oveq1d eqtrd $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppaffqx.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppaffqx.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppaffqx.m1 $e |- ( ph -> X e. P ) $.
  ppaffqx.m2 $e |- ( ph -> Y e. P ) $.
  ppaffqx.m3 $e |- ( ph -> Z e. P ) $.
  ppaffqx.ne $e |- ( ph -> X =/= Y ) $.
  ppaffqx.r1 $e |- ( ph -> S e. RR ) $.
  ppaffqx.r2 $e |- ( ph -> T e. RR ) $.
  ppaffqx.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( Pair next with the first point. $)
  ppaffqx $p |- ( ph -> ( sqrt ` ( X D Z ) ) = ( ( ( ( sqrt ` ( 9 - ( ( ( 1st
    ` Y ) x. ( 1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) / ( T x. (
    sqrt ` ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd `
    Z ) ) ) ) ) ) ) x. ( sqrt ` ( X D Y ) ) ) - ( ( S x. ( sqrt ` ( 9 - ( ( (
    1st ` X ) x. ( 1st ` X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) / ( T
    x. ( sqrt ` ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. (
    2nd ` Z ) ) ) ) ) ) ) ) ) $=
    wph cX cZ cD co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv
      cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cdiv co cY cX cD co csqrt cfv cmul co cS c9 cX c1st cfv cX
      c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co cX cX cD co
      csqrt cfv cmul co cmin co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
      cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cdiv co cX cY cD co csqrt cfv cmul co cS c9 cX c1st cfv cX
      c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co cmin co wph cX
      cZ cD co csqrt cfv cZ cX cD co csqrt cfv c9 cY c1st cfv cY c1st cfv
      cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT
      c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co cY cX cD co csqrt cfv cmul
      co cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv
      cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co cdiv co cX cX cD co csqrt cfv cmul co cmin co wph vv vu cX cZ cD cP
      vi vj ppaffqx.p ppaffqx.d ppaffqx.m1 ppaffqx.m3 ppliftmcom wph vv vu cD
      cP cS cT cX vi vj cX cY cZ ppaffqx.p ppaffqx.d ppaffqx.m1 ppaffqx.m2
      ppaffqx.m3 ppaffqx.m1 ppaffqx.ne ppaffqx.r1 ppaffqx.r2 ppaffqx.aff
      ppaffmove eqtrd wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
      c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st
      cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cdiv co cY cX cD co csqrt cfv cmul co c9 cY c1st cfv cY c1st
      cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv
      cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co cX cY cD co csqrt cfv cmul
      co cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv
      cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co cdiv co cX cX cD co csqrt cfv cmul co cS c9 cX c1st cfv cX c1st cfv
      cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co cdiv co cmin wph cY cX cD co
      csqrt cfv cX cY cD co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co cY
      c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st
      cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin
      co csqrt cfv cmul co cdiv co cmul wph vv vu cY cX cD cP vi vj ppaffqx.p
      ppaffqx.d ppaffqx.m2 ppaffqx.m1 ppliftmcom oveq2d wph cS c9 cX c1st cfv
      cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co
      csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co cX cX cD co
      csqrt cfv cmul co cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv
      cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co
      csqrt cfv cmul co cdiv co c1 cmul co cS c9 cX c1st cfv cX c1st cfv cmul
      co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co wph cX cX cD co csqrt cfv c1
      cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cdiv co cmul wph vv vu cX cD cP vi vj ppaffqx.p ppaffqx.d ppaffqx.m1
      ppliftm1 oveq2d wph cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv
      cX c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st
      cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin
      co csqrt cfv cmul co cdiv co wph cS c9 cX c1st cfv cX c1st cfv cmul co
      cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cT
      c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cdiv co wph vv vu cD cP cS cT vi vj
      cX cY cZ ppaffqx.p ppaffqx.d ppaffqx.m1 ppaffqx.m2 ppaffqx.m3
      ppaffqx.ne ppaffqx.r1 ppaffqx.r2 ppaffqx.aff ppbetare recnd mulridd
      eqtrd oveq12d eqtrd $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppaffqz.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppaffqz.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppaffqz.m1 $e |- ( ph -> X e. P ) $.
  ppaffqz.m2 $e |- ( ph -> Y e. P ) $.
  ppaffqz.m3 $e |- ( ph -> Z e. P ) $.
  ppaffqz.ne $e |- ( ph -> X =/= Y ) $.
  ppaffqz.r1 $e |- ( ph -> S e. RR ) $.
  ppaffqz.r2 $e |- ( ph -> T e. RR ) $.
  ppaffqz.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( The pairing with the endpoint supplies the unit norm. $)
  ppaffqz $p |- ( ph -> 1 = ( ( ( ( sqrt ` ( 9 - ( ( ( 1st ` Y ) x. ( 1st ` Y
    ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) / ( T x. ( sqrt ` ( 9 - ( ( (
    1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) ) ) ) ) x.
    ( sqrt ` ( Y D Z ) ) ) - ( ( ( S x. ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. (
    1st ` X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) / ( T x. ( sqrt ` (
    9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) )
    ) ) ) x. ( sqrt ` ( X D Z ) ) ) ) ) $=
    wph cZ cZ cD co csqrt cfv c1 c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
      cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ
      c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cdiv co cY cZ cD co csqrt cfv cmul co cS c9 cX c1st cfv cX
      c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co cX cZ cD co
      csqrt cfv cmul co cmin co wph vv vu cZ cD cP vi vj ppaffqz.p ppaffqz.d
      ppaffqz.m3 ppliftm1 wph vv vu cD cP cS cT cZ vi vj cX cY cZ ppaffqz.p
      ppaffqz.d ppaffqz.m1 ppaffqz.m2 ppaffqz.m3 ppaffqz.m3 ppaffqz.ne
      ppaffqz.r1 ppaffqz.r2 ppaffqz.aff ppaffmove eqtr3d $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  $d u v i j U $.
  ppchain.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppchain.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppchain.m1 $e |- ( ph -> X e. P ) $.
  ppchain.m2 $e |- ( ph -> Y e. P ) $.
  ppchain.m3 $e |- ( ph -> Z e. P ) $.
  ppchain.m4 $e |- ( ph -> U e. P ) $.
  ppchain.ne $e |- ( ph -> X =/= Y ) $.
  ppchain.r1 $e |- ( ph -> S e. RR ) $.
  ppchain.r2 $e |- ( ph -> T e. RR ) $.
  ppchain.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( The four-point comparison formula for all real affine weights on the disk. $)
  ppchain $p |- ( ph -> ( Z D U ) = ( ( ( ( ( sqrt ` ( Y D Z ) ) + ( ( sqrt `
    ( X D Y ) ) x. ( sqrt ` ( ( ( Y D Z ) - 1 ) / ( ( X D Y ) - 1 ) ) ) ) )
    x. ( sqrt ` ( Y D U ) ) ) - ( ( sqrt ` ( ( ( Y D Z ) - 1 ) / ( ( X D Y )
    - 1 ) ) ) x. ( sqrt ` ( X D U ) ) ) ) ^ 2 ) ) $=
    wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co csqrt cfv cT c9 cZ c1st cfv cZ c1st cfv cmul co cZ
      c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co
      cS c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cT c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cdiv co cY cU cD co cX cU cD co cZ cU cD co cX cY cD co cY cZ cD co cX
      cZ cD co wph vv vu cX cY cD cP vi vj ppchain.p ppchain.d ppchain.m1
      ppchain.m2 ppdiskdre wph vv vu cY cZ cD cP vi vj ppchain.p ppchain.d
      ppchain.m2 ppchain.m3 ppdiskdre wph vv vu cX cY cD cP vi vj ppchain.p
      ppchain.d ppchain.m1 ppchain.m2 ppchain.ne ppdiskdgt wph vv vu cY cZ cD
      cP vi vj ppchain.p ppchain.d ppchain.m2 ppchain.m3 ppdiskdge wph vv vu
      cD cP cS cT vi vj cX cY cZ ppchain.p ppchain.d ppchain.m1 ppchain.m2
      ppchain.m3 ppchain.ne ppchain.r1 ppchain.r2 ppchain.aff ppalphare wph
      vv vu cD cP cS cT vi vj cX cY cZ ppchain.p ppchain.d ppchain.m1
      ppchain.m2 ppchain.m3 ppchain.ne ppchain.r1 ppchain.r2 ppchain.aff
      ppbetare wph vv vu cD cP cS cT vi vj cX cY cZ ppchain.p ppchain.d
      ppchain.m1 ppchain.m2 ppchain.m3 ppchain.ne ppchain.r1 ppchain.r2
      ppchain.aff ppbetann wph vv vu cD cP cS cT vi vj cX cY cZ ppchain.p
      ppchain.d ppchain.m1 ppchain.m2 ppchain.m3 ppchain.ne ppchain.r1
      ppchain.r2 ppchain.aff ppaffqy wph vv vu cD cP cS cT vi vj cX cY cZ
      ppchain.p ppchain.d ppchain.m1 ppchain.m2 ppchain.m3 ppchain.ne
      ppchain.r1 ppchain.r2 ppchain.aff ppaffqx wph vv vu cD cP cS cT vi vj
      cX cY cZ ppchain.p ppchain.d ppchain.m1 ppchain.m2 ppchain.m3
      ppchain.ne ppchain.r1 ppchain.r2 ppchain.aff ppaffqz wph vv vu cZ cU cD
      cP vi vj ppchain.p ppchain.d ppchain.m3 ppchain.m4 ppdiskdre wph vv vu
      cD cP cS cT cU vi vj cX cY cZ ppchain.p ppchain.d ppchain.m1 ppchain.m2
      ppchain.m3 ppchain.m4 ppchain.ne ppchain.r1 ppchain.r2 ppchain.aff
      ppaffmove ppma5eval $.
$}
