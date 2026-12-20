${
  pp2cross.1 $e |- ( ph -> A e. RR ) $.
  pp2cross.2 $e |- ( ph -> B e. RR ) $.
  pp2cross.3 $e |- ( ph -> R e. RR ) $.
  pp2cross.4 $e |- ( ph -> S e. RR ) $.
  pp2cross.5 $e |- ( ph -> T e. RR ) $.
  pp2cross.6 $e |- ( ph -> 0 < R ) $.
  pp2cross.7 $e |- ( ph -> 0 < S ) $.
  pp2cross.8 $e |- ( ph -> 0 < T ) $.
  pp2cross.9 $e |- ( ph -> ( A / ( R x. S ) ) = ( B / ( R x. T ) ) ) $.
  $( Cancel only a positive common factor after clearing both denominators. $)
  pp2cross $p |- ( ph -> ( A x. T ) = ( B x. S ) ) $=
    wph cA cT cmul co cB cS cmul co cR wph cA cT wph cA pp2cross.1 recnd wph
      cT pp2cross.5 recnd mulcld wph cB cS wph cB pp2cross.2 recnd wph cS
      pp2cross.4 recnd mulcld wph cR pp2cross.3 recnd wph cR pp2cross.6
      gt0ne0d wph cA cR cT cmul co cmul co cB cR cS cmul co cmul co cR cA cT
      cmul co cmul co cR cB cS cmul co cmul co wph cA cR cS cmul co cdiv co cB
      cR cT cmul co cdiv co wceq cA cR cT cmul co cmul co cB cR cS cmul co
      cmul co wceq pp2cross.9 wph cA cR cS cmul co cB cR cT cmul co wph cA
      pp2cross.1 recnd wph cR cS wph cR pp2cross.3 recnd wph cS pp2cross.4
      recnd mulcld wph cB pp2cross.2 recnd wph cR cT wph cR pp2cross.3 recnd
      wph cT pp2cross.5 recnd mulcld wph cR cS wph cR pp2cross.3 recnd wph cS
      pp2cross.4 recnd wph cR pp2cross.6 gt0ne0d wph cS pp2cross.7 gt0ne0d
      mulne0d wph cR cT wph cR pp2cross.3 recnd wph cT pp2cross.5 recnd wph cR
      pp2cross.6 gt0ne0d wph cT pp2cross.8 gt0ne0d mulne0d divmuleqd mpbid wph
      cA cR cT wph cA pp2cross.1 recnd wph cR pp2cross.3 recnd wph cT
      pp2cross.5 recnd mul12d wph cB cR cS wph cB pp2cross.2 recnd wph cR
      pp2cross.3 recnd wph cS pp2cross.4 recnd mul12d 3eqtr3d mulcanad $.
$}

${
  pp2weight.1 $e |- ( ph -> X e. CC ) $.
  pp2weight.2 $e |- ( ph -> Y e. CC ) $.
  pp2weight.3 $e |- ( ph -> A e. CC ) $.
  pp2weight.4 $e |- ( ph -> B e. CC ) $.
  pp2weight.5 $e |- ( ph -> T e. CC ) $.
  $( Move the height into each spatial coordinate. $)
  pp2weight $p |- ( ph -> ( ( 9 - ( ( X x. A ) + ( Y x. B ) ) ) x. T ) = ( ( 9
    x. T ) - ( ( X x. ( A x. T ) ) + ( Y x. ( B x. T ) ) ) ) ) $=
    wph c9 cX cA cmul co cY cB cmul co caddc co cmin co cT cmul co c9 cT cmul
      co cX cA cmul co cY cB cmul co caddc co cT cmul co cmin co c9 cT cmul co
      cX cA cT cmul co cmul co cY cB cT cmul co cmul co caddc co cmin co wph
      c9 cX cA cmul co cY cB cmul co caddc co cT c9 cc wcel wph 9cn a1i wph cX
      cA cmul co cY cB cmul co wph cX cA pp2weight.1 pp2weight.3 mulcld wph cY
      cB pp2weight.2 pp2weight.4 mulcld addcld pp2weight.5 subdird wph cX cA
      cmul co cY cB cmul co caddc co cT cmul co cX cA cT cmul co cmul co cY cB
      cT cmul co cmul co caddc co c9 cT cmul co cmin wph cX cA cmul co cY cB
      cmul co caddc co cT cmul co cX cA cmul co cT cmul co cY cB cmul co cT
      cmul co caddc co cX cA cT cmul co cmul co cY cB cT cmul co cmul co caddc
      co wph cX cA cmul co cY cB cmul co cT wph cX cA pp2weight.1 pp2weight.3
      mulcld wph cY cB pp2weight.2 pp2weight.4 mulcld pp2weight.5 adddird wph
      cX cA cmul co cT cmul co cX cA cT cmul co cmul co cY cB cmul co cT cmul
      co cY cB cT cmul co cmul co caddc wph cX cA cT pp2weight.1 pp2weight.3
      pp2weight.5 mulassd wph cY cB cT pp2weight.2 pp2weight.4 pp2weight.5
      mulassd oveq12d eqtrd oveq2d eqtrd $.
$}

${
  pp2klaw.1 $e |- ( ph -> X e. RR ) $.
  pp2klaw.2 $e |- ( ph -> Y e. RR ) $.
  pp2klaw.3 $e |- ( ph -> A e. RR ) $.
  pp2klaw.4 $e |- ( ph -> B e. RR ) $.
  pp2klaw.5 $e |- ( ph -> C e. RR ) $.
  pp2klaw.6 $e |- ( ph -> D e. RR ) $.
  pp2klaw.7 $e |- ( ph -> S e. RR ) $.
  pp2klaw.8 $e |- ( ph -> T e. RR ) $.
  pp2klaw.9 $e |- ( ph -> ( ( 9 - ( ( X x. A ) + ( Y x. B ) ) ) x. T ) = ( ( 9
    - ( ( X x. C ) + ( Y x. D ) ) ) x. S ) ) $.
  $( Linearize the cross-multiplied positive square roots using the
    homogeneous Cayley pairing. $)
  pp2klaw $p |- ( ph -> ( ( X x. ( ( A x. T ) - ( C x. S ) ) ) + ( Y x. ( ( B
    x. T ) - ( D x. S ) ) ) ) = ( 9 x. ( T - S ) ) ) $=
    wph cA cT cmul co cB cT cmul co cC cS cmul co cD cS cmul co cX cY cS cT c9
      pp2klaw.8 wph cA cT pp2klaw.3 pp2klaw.8 remulcld wph cB cT pp2klaw.4
      pp2klaw.8 remulcld pp2klaw.7 wph cC cS pp2klaw.5 pp2klaw.7 remulcld wph
      cD cS pp2klaw.6 pp2klaw.7 remulcld c9 cr wcel wph 9re a1i pp2klaw.1
      pp2klaw.2 wph c9 cX cA cmul co cY cB cmul co caddc co cmin co cT cmul co
      c9 cX cC cmul co cY cD cmul co caddc co cmin co cS cmul co c9 cT cmul co
      cX cA cT cmul co cmul co cY cB cT cmul co cmul co caddc co cmin co c9 cS
      cmul co cX cC cS cmul co cmul co cY cD cS cmul co cmul co caddc co cmin
      co pp2klaw.9 wph cA cB cT cX cY wph cX pp2klaw.1 recnd wph cY pp2klaw.2
      recnd wph cA pp2klaw.3 recnd wph cB pp2klaw.4 recnd wph cT pp2klaw.8
      recnd pp2weight wph cC cD cS cX cY wph cX pp2klaw.1 recnd wph cY
      pp2klaw.2 recnd wph cC pp2klaw.5 recnd wph cD pp2klaw.6 recnd wph cS
      pp2klaw.7 recnd pp2weight 3eqtr3d hclinear $.
$}

${
  pp2kheight.1 $e |- ( ph -> X e. CC ) $.
  pp2kheight.2 $e |- ( ph -> Y e. CC ) $.
  pp2kheight.3 $e |- ( ph -> S e. CC ) $.
  pp2kheight.4 $e |- ( ph -> T e. CC ) $.
  pp2kheight.5 $e |- ( ph -> G e. CC ) $.
  pp2kheight.6 $e |- ( ph -> H e. CC ) $.
  pp2kheight.7 $e |- ( ph -> ( ( X x. G ) + ( Y x. H ) ) = ( 9 x. ( T - S ) )
    ) $.
  pp2kheight.8 $e |- ( ph -> G = 0 ) $.
  pp2kheight.9 $e |- ( ph -> H = 0 ) $.
  $( If the spatial normal vanishes at a point on the line, equality of the
    heights follows by cancelling nine. $)
  pp2kheight $p |- ( ph -> T = S ) $=
    wph cT cS pp2kheight.4 pp2kheight.3 wph cT cS cmin co cc0 c9 wph cT cS
      pp2kheight.4 pp2kheight.3 subcld cc0 cc wcel wph 0cn a1i c9 cc wcel wph
      9cn a1i wph c9 cc0 c9 clt wbr wph 9pos a1i gt0ne0d wph c9 cT cS cmin co
      cmul co cc0 c9 cc0 cmul co wph c9 cT cS cmin co cmul co cc0 cc0 caddc co
      cc0 wph c9 cT cS cmin co cmul co cX cG cmul co cY cH cmul co caddc co
      cc0 cc0 caddc co wph cX cG cmul co cY cH cmul co caddc co c9 cT cS cmin
      co cmul co pp2kheight.7 eqcomd wph cX cG cmul co cc0 cY cH cmul co cc0
      caddc wph cX cG cmul co cX cc0 cmul co cc0 wph cG cc0 cX cmul
      pp2kheight.8 oveq2d wph cX pp2kheight.1 mul01d eqtrd wph cY cH cmul co
      cY cc0 cmul co cc0 wph cH cc0 cY cmul pp2kheight.9 oveq2d wph cY
      pp2kheight.2 mul01d eqtrd oveq12d eqtrd cc0 cc0 caddc co cc0 wceq wph
      00id a1i eqtrd wph c9 c9 cc wcel wph 9cn a1i mul01d eqtr4d mulcanad
      subeq0d $.
$}

${
  pp2kcancel.1 $e |- ( ph -> A e. CC ) $.
  pp2kcancel.2 $e |- ( ph -> C e. CC ) $.
  pp2kcancel.3 $e |- ( ph -> S e. CC ) $.
  pp2kcancel.4 $e |- ( ph -> T e. CC ) $.
  pp2kcancel.5 $e |- ( ph -> 0 < S ) $.
  pp2kcancel.6 $e |- ( ph -> T = S ) $.
  pp2kcancel.7 $e |- ( ph -> ( ( A x. T ) - ( C x. S ) ) = 0 ) $.
  $( Recover one coordinate when the two heights agree. $)
  pp2kcancel $p |- ( ph -> A = C ) $=
    wph cA cC cS pp2kcancel.1 pp2kcancel.2 pp2kcancel.3 wph cS pp2kcancel.5
      gt0ne0d wph cA cT cmul co cA cS cmul co cC cS cmul co wph cT cS cA cmul
      pp2kcancel.6 oveq2d wph cA cT cmul co cC cS cmul co wph cA cT
      pp2kcancel.1 pp2kcancel.4 mulcld wph cC cS pp2kcancel.2 pp2kcancel.3
      mulcld pp2kcancel.7 subeq0d eqtr3d mulcan2ad $.
$}

${
  pp2kzero.1 $e |- ( ph -> X e. CC ) $.
  pp2kzero.2 $e |- ( ph -> Y e. CC ) $.
  pp2kzero.3 $e |- ( ph -> A e. CC ) $.
  pp2kzero.4 $e |- ( ph -> B e. CC ) $.
  pp2kzero.5 $e |- ( ph -> C e. CC ) $.
  pp2kzero.6 $e |- ( ph -> D e. CC ) $.
  pp2kzero.7 $e |- ( ph -> S e. CC ) $.
  pp2kzero.8 $e |- ( ph -> T e. CC ) $.
  pp2kzero.9 $e |- ( ph -> 0 < S ) $.
  pp2kzero.10 $e |- ( ph -> ( ( X x. ( ( A x. T ) - ( C x. S ) ) ) + ( Y x. (
    ( B x. T ) - ( D x. S ) ) ) ) = ( 9 x. ( T - S ) ) ) $.
  pp2kzero.11 $e |- ( ph -> ( ( A x. T ) - ( C x. S ) ) = 0 ) $.
  pp2kzero.12 $e |- ( ph -> ( ( B x. T ) - ( D x. S ) ) = 0 ) $.
  $( A vanishing normal forces equality of both coordinate pairs. $)
  pp2kzero $p |- ( ph -> <. A , B >. = <. C , D >. ) $=
    wph cA cC cB cD wph cA cC cS cT pp2kzero.3 pp2kzero.5 pp2kzero.7
      pp2kzero.8 pp2kzero.9 wph cS cT cA cT cmul co cC cS cmul co cmin co cB
      cT cmul co cD cS cmul co cmin co cX cY pp2kzero.1 pp2kzero.2 pp2kzero.7
      pp2kzero.8 wph cA cT cmul co cC cS cmul co wph cA cT pp2kzero.3
      pp2kzero.8 mulcld wph cC cS pp2kzero.5 pp2kzero.7 mulcld subcld wph cB
      cT cmul co cD cS cmul co wph cB cT pp2kzero.4 pp2kzero.8 mulcld wph cD
      cS pp2kzero.6 pp2kzero.7 mulcld subcld pp2kzero.10 pp2kzero.11
      pp2kzero.12 pp2kheight pp2kzero.11 pp2kcancel wph cB cD cS cT pp2kzero.4
      pp2kzero.6 pp2kzero.7 pp2kzero.8 pp2kzero.9 wph cS cT cA cT cmul co cC
      cS cmul co cmin co cB cT cmul co cD cS cmul co cmin co cX cY pp2kzero.1
      pp2kzero.2 pp2kzero.7 pp2kzero.8 wph cA cT cmul co cC cS cmul co wph cA
      cT pp2kzero.3 pp2kzero.8 mulcld wph cC cS pp2kzero.5 pp2kzero.7 mulcld
      subcld wph cB cT cmul co cD cS cmul co wph cB cT pp2kzero.4 pp2kzero.8
      mulcld wph cD cS pp2kzero.6 pp2kzero.7 mulcld subcld pp2kzero.10
      pp2kzero.11 pp2kzero.12 pp2kheight pp2kzero.12 pp2kcancel opeq12d $.
$}

${
  $d P i j $.
  $d U i $.
  $d U j $.
  $d U u v $.
  $d V i $.
  $d V j $.
  $d V u $.
  $d V v $.
  $d X i $.
  $d X j $.
  $d X u $.
  $d X v $.
  pp2ksqrt.1 $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  pp2ksqrt.2 $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st
    ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
    1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
  pp2ksqrt.3 $e |- ( ph -> X e. P ) $.
  pp2ksqrt.4 $e |- ( ph -> U e. P ) $.
  pp2ksqrt.5 $e |- ( ph -> V e. P ) $.
  pp2ksqrt.6 $e |- ( ph -> ( X D U ) = ( X D V ) ) $.
  $( Take the positive square roots of both readings. The common height at X
    is strictly positive in the open disk. $)
  pp2ksqrt $p |- ( ph -> ( ( 9 - ( ( ( 1st ` X ) x. ( 1st ` U ) ) + ( ( 2nd `
    X ) x. ( 2nd ` U ) ) ) ) x. ( sqrt ` ( 9 - ( ( ( 1st ` V ) x. ( 1st ` V )
    ) + ( ( 2nd ` V ) x. ( 2nd ` V ) ) ) ) ) ) = ( ( 9 - ( ( ( 1st ` X ) x. (
    1st ` V ) ) + ( ( 2nd ` X ) x. ( 2nd ` V ) ) ) ) x. ( sqrt ` ( 9 - ( ( (
    1st ` U ) x. ( 1st ` U ) ) + ( ( 2nd ` U ) x. ( 2nd ` U ) ) ) ) ) ) ) $=
    wph c9 cX c1st cfv cU c1st cfv cmul co cX c2nd cfv cU c2nd cfv cmul co
      caddc co cmin co c9 cX c1st cfv cV c1st cfv cmul co cX c2nd cfv cV c2nd
      cfv cmul co caddc co cmin co c9 cX c1st cfv cX c1st cfv cmul co cX c2nd
      cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cU c1st cfv cU
      c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt
      cfv c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co
      caddc co cmin co csqrt cfv wph vv vu cX cU cP pp2ksqrt.1 pp2ksqrt.3
      pp2ksqrt.4 ppdisknred wph vv vu cX cV cP pp2ksqrt.1 pp2ksqrt.3
      pp2ksqrt.5 ppdisknred wph vv vu cX cP pp2ksqrt.1 pp2ksqrt.3 pplifthre
      wph vv vu cU cP pp2ksqrt.1 pp2ksqrt.4 pplifthre wph vv vu cV cP
      pp2ksqrt.1 pp2ksqrt.5 pplifthre wph vv vu cX cP pp2ksqrt.1 pp2ksqrt.3
      pplifthpos wph vv vu cU cP pp2ksqrt.1 pp2ksqrt.4 pplifthpos wph vv vu cV
      cP pp2ksqrt.1 pp2ksqrt.5 pplifthpos wph cX cU cD co csqrt cfv cX cV cD
      co csqrt cfv c9 cX c1st cfv cU c1st cfv cmul co cX c2nd cfv cU c2nd cfv
      cmul co caddc co cmin co c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv
      cX c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cU c1st cfv cU c1st
      cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv
      cmul co cdiv co c9 cX c1st cfv cV c1st cfv cmul co cX c2nd cfv cV c2nd
      cfv cmul co caddc co cmin co c9 cX c1st cfv cX c1st cfv cmul co cX c2nd
      cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cV c1st cfv cV
      c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cdiv co wph cX cU cD co cX cV cD co csqrt pp2ksqrt.6 fveq2d
      wph vv vu cX cU cD cP vi vj pp2ksqrt.1 pp2ksqrt.2 pp2ksqrt.3 pp2ksqrt.4
      ppliftquot wph vv vu cX cV cD cP vi vj pp2ksqrt.1 pp2ksqrt.2 pp2ksqrt.3
      pp2ksqrt.5 ppliftquot 3eqtr3d pp2cross $.
$}

${
  $d P i j $.
  $d U i $.
  $d U j $.
  $d U u v $.
  $d V i $.
  $d V j $.
  $d V u $.
  $d V v $.
  $d X i $.
  $d X j $.
  $d X u $.
  $d X v $.
  pp2kline.1 $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  pp2kline.2 $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st
    ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
    1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
  pp2kline.3 $e |- ( ph -> X e. P ) $.
  pp2kline.4 $e |- ( ph -> U e. P ) $.
  pp2kline.5 $e |- ( ph -> V e. P ) $.
  pp2kline.6 $e |- ( ph -> ( X D U ) = ( X D V ) ) $.
  $( The same affine equation applies to every test point X. Use S for the
    height at U and T for the height at V. $)
  pp2kline $p |- ( ph -> ( ( ( 1st ` X ) x. ( ( ( 1st ` U ) x. ( sqrt ` ( 9 -
    ( ( ( 1st ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. ( 2nd ` V ) ) ) ) ) )
    - ( ( 1st ` V ) x. ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. ( 1st ` U ) ) + ( (
    2nd ` U ) x. ( 2nd ` U ) ) ) ) ) ) ) ) + ( ( 2nd ` X ) x. ( ( ( 2nd ` U )
    x. ( sqrt ` ( 9 - ( ( ( 1st ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. (
    2nd ` V ) ) ) ) ) ) - ( ( 2nd ` V ) x. ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. (
    1st ` U ) ) + ( ( 2nd ` U ) x. ( 2nd ` U ) ) ) ) ) ) ) ) ) = ( 9 x. ( (
    sqrt ` ( 9 - ( ( ( 1st ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. ( 2nd ` V
    ) ) ) ) ) - ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. ( 1st ` U ) ) + ( ( 2nd ` U
    ) x. ( 2nd ` U ) ) ) ) ) ) ) ) $=
    wph cU c1st cfv cU c2nd cfv cV c1st cfv cV c2nd cfv c9 cU c1st cfv cU c1st
      cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv
      c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co caddc
      co cmin co csqrt cfv cX c1st cfv cX c2nd cfv wph vu vv cX cP pp2kline.1
      pp2kline.3 ppdisk1red wph vu vv cX cP pp2kline.1 pp2kline.3 ppdisk2red
      wph vu vv cU cP pp2kline.1 pp2kline.4 ppdisk1red wph vu vv cU cP
      pp2kline.1 pp2kline.4 ppdisk2red wph vu vv cV cP pp2kline.1 pp2kline.5
      ppdisk1red wph vu vv cV cP pp2kline.1 pp2kline.5 ppdisk2red wph vv vu cU
      cP pp2kline.1 pp2kline.4 pplifthre wph vv vu cV cP pp2kline.1 pp2kline.5
      pplifthre wph vv vu cD cP cU vi vj cV cX pp2kline.1 pp2kline.2
      pp2kline.3 pp2kline.4 pp2kline.5 pp2kline.6 pp2ksqrt pp2klaw $.
$}

${
  pp2knz.1 $e |- ( ph -> X e. CC ) $.
  pp2knz.2 $e |- ( ph -> Y e. CC ) $.
  pp2knz.3 $e |- ( ph -> A e. CC ) $.
  pp2knz.4 $e |- ( ph -> B e. CC ) $.
  pp2knz.5 $e |- ( ph -> C e. CC ) $.
  pp2knz.6 $e |- ( ph -> D e. CC ) $.
  pp2knz.7 $e |- ( ph -> S e. CC ) $.
  pp2knz.8 $e |- ( ph -> T e. CC ) $.
  pp2knz.9 $e |- ( ph -> 0 < S ) $.
  pp2knz.10 $e |- ( ph -> ( ( X x. ( ( A x. T ) - ( C x. S ) ) ) + ( Y x. ( (
    B x. T ) - ( D x. S ) ) ) ) = ( 9 x. ( T - S ) ) ) $.
  pp2knz.11 $e |- ( ph -> -. <. A , B >. = <. C , D >. ) $.
  $( A single solution of the linear equation and distinct anchor pairs
    suffice for nondegeneracy. $)
  pp2knz $p |- ( ph -> ( ( ( A x. T ) - ( C x. S ) ) =/= 0 \/ ( ( B x. T ) - (
    D x. S ) ) =/= 0 ) ) $=
    wph cA cT cmul co cC cS cmul co cmin co cc0 wceq cB cT cmul co cD cS cmul
      co cmin co cc0 wceq wa wn cA cT cmul co cC cS cmul co cmin co cc0 wne cB
      cT cmul co cD cS cmul co cmin co cc0 wne wo wph cA cT cmul co cC cS cmul
      co cmin co cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq wa cA
      cB cop cC cD cop wceq pp2knz.11 wph cA cT cmul co cC cS cmul co cmin co
      cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq wa wa cA cB cC cD
      cS cT cX cY wph cX cc wcel cA cT cmul co cC cS cmul co cmin co cc0 wceq
      cB cT cmul co cD cS cmul co cmin co cc0 wceq wa pp2knz.1 adantr wph cY
      cc wcel cA cT cmul co cC cS cmul co cmin co cc0 wceq cB cT cmul co cD cS
      cmul co cmin co cc0 wceq wa pp2knz.2 adantr wph cA cc wcel cA cT cmul co
      cC cS cmul co cmin co cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0
      wceq wa pp2knz.3 adantr wph cB cc wcel cA cT cmul co cC cS cmul co cmin
      co cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq wa pp2knz.4
      adantr wph cC cc wcel cA cT cmul co cC cS cmul co cmin co cc0 wceq cB cT
      cmul co cD cS cmul co cmin co cc0 wceq wa pp2knz.5 adantr wph cD cc wcel
      cA cT cmul co cC cS cmul co cmin co cc0 wceq cB cT cmul co cD cS cmul co
      cmin co cc0 wceq wa pp2knz.6 adantr wph cS cc wcel cA cT cmul co cC cS
      cmul co cmin co cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq wa
      pp2knz.7 adantr wph cT cc wcel cA cT cmul co cC cS cmul co cmin co cc0
      wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq wa pp2knz.8 adantr wph
      cc0 cS clt wbr cA cT cmul co cC cS cmul co cmin co cc0 wceq cB cT cmul
      co cD cS cmul co cmin co cc0 wceq wa pp2knz.9 adantr wph cX cA cT cmul
      co cC cS cmul co cmin co cmul co cY cB cT cmul co cD cS cmul co cmin co
      cmul co caddc co c9 cT cS cmin co cmul co wceq cA cT cmul co cC cS cmul
      co cmin co cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq wa
      pp2knz.10 adantr wph cA cT cmul co cC cS cmul co cmin co cc0 wceq cB cT
      cmul co cD cS cmul co cmin co cc0 wceq simprl wph cA cT cmul co cC cS
      cmul co cmin co cc0 wceq cB cT cmul co cD cS cmul co cmin co cc0 wceq
      simprr pp2kzero mtand cA cT cmul co cC cS cmul co cmin co cc0 cB cT cmul
      co cD cS cmul co cmin co cc0 neorian sylibr $.
$}

${
  $d U u v $.
  $d V u $.
  $d V v $.
  $d X u $.
  $d X v $.
  pp2knormal.1 $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  pp2knormal.2 $e |- ( ph -> X e. P ) $.
  pp2knormal.3 $e |- ( ph -> U e. P ) $.
  pp2knormal.4 $e |- ( ph -> V e. P ) $.
  pp2knormal.5 $e |- ( ph -> ( ( ( 1st ` X ) x. ( ( ( 1st ` U ) x. ( sqrt ` (
    9 - ( ( ( 1st ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. ( 2nd ` V ) ) ) )
    ) ) - ( ( 1st ` V ) x. ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. ( 1st ` U ) ) + (
    ( 2nd ` U ) x. ( 2nd ` U ) ) ) ) ) ) ) ) + ( ( 2nd ` X ) x. ( ( ( 2nd ` U
    ) x. ( sqrt ` ( 9 - ( ( ( 1st ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. (
    2nd ` V ) ) ) ) ) ) - ( ( 2nd ` V ) x. ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. (
    1st ` U ) ) + ( ( 2nd ` U ) x. ( 2nd ` U ) ) ) ) ) ) ) ) ) = ( 9 x. ( (
    sqrt ` ( 9 - ( ( ( 1st ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. ( 2nd ` V
    ) ) ) ) ) - ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. ( 1st ` U ) ) + ( ( 2nd ` U
    ) x. ( 2nd ` U ) ) ) ) ) ) ) ) $.
  pp2knormal.6 $e |- ( ph -> U =/= V ) $.
  $( Transfer nondegeneracy back to the open disk. No assumption on the other
    test points is used. $)
  pp2knormal $p |- ( ph -> ( ( ( ( 1st ` U ) x. ( sqrt ` ( 9 - ( ( ( 1st ` V )
    x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. ( 2nd ` V ) ) ) ) ) ) - ( ( 1st ` V )
    x. ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. ( 1st ` U ) ) + ( ( 2nd ` U ) x. (
    2nd ` U ) ) ) ) ) ) ) =/= 0 \/ ( ( ( 2nd ` U ) x. ( sqrt ` ( 9 - ( ( ( 1st
    ` V ) x. ( 1st ` V ) ) + ( ( 2nd ` V ) x. ( 2nd ` V ) ) ) ) ) ) - ( ( 2nd
    ` V ) x. ( sqrt ` ( 9 - ( ( ( 1st ` U ) x. ( 1st ` U ) ) + ( ( 2nd ` U )
    x. ( 2nd ` U ) ) ) ) ) ) ) =/= 0 ) ) $=
    wph cU c1st cfv cU c2nd cfv cV c1st cfv cV c2nd cfv c9 cU c1st cfv cU c1st
      cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv
      c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co caddc
      co cmin co csqrt cfv cX c1st cfv cX c2nd cfv wph cX c1st cfv wph vu vv
      cX cP pp2knormal.1 pp2knormal.2 ppdisk1red recnd wph cX c2nd cfv wph vu
      vv cX cP pp2knormal.1 pp2knormal.2 ppdisk2red recnd wph cU c1st cfv wph
      vu vv cU cP pp2knormal.1 pp2knormal.3 ppdisk1red recnd wph cU c2nd cfv
      wph vu vv cU cP pp2knormal.1 pp2knormal.3 ppdisk2red recnd wph cV c1st
      cfv wph vu vv cV cP pp2knormal.1 pp2knormal.4 ppdisk1red recnd wph cV
      c2nd cfv wph vu vv cV cP pp2knormal.1 pp2knormal.4 ppdisk2red recnd wph
      c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc
      co cmin co csqrt cfv wph vv vu cU cP pp2knormal.1 pp2knormal.3 pplifthre
      recnd wph c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv
      cmul co caddc co cmin co csqrt cfv wph vv vu cV cP pp2knormal.1
      pp2knormal.4 pplifthre recnd wph vv vu cU cP pp2knormal.1 pp2knormal.3
      pplifthpos pp2knormal.5 wph cU c1st cfv cU c2nd cfv cop cV c1st cfv cV
      c2nd cfv cop wph cU cV wne cU c1st cfv cU c2nd cfv cop cV c1st cfv cV
      c2nd cfv cop wne pp2knormal.6 wph cU cU c1st cfv cU c2nd cfv cop cV cV
      c1st cfv cV c2nd cfv cop wph vu vv cU cP pp2knormal.1 pp2knormal.3
      ppdiskpaird wph vu vv cV cP pp2knormal.1 pp2knormal.4 ppdiskpaird
      neeq12d mpbid neneqd pp2knz $.
$}

${
  $d P i j k s t $.
  $d X i $.
  $d X j $.
  $d X k $.
  $d X s $.
  $d X t $.
  $d Y i $.
  $d Y j $.
  $d Y k $.
  $d Y s $.
  $d Y t $.
  $d Z i $.
  $d Z j $.
  $d Z k $.
  $d Z s $.
  $d Z t $.
  pp2kitv.1 $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x.
    ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j
    ) ) ) = ( 2nd ` k ) ) ) } ) $.
  pp2kitv.2 $e |- P e. _V $.
  $( Specialize the interval first. Its dummy variables may also occur in the
    later metric formula. $)
  pp2kitv $p |- ( ( X e. P /\ Y e. P /\ Z e. P ) -> ( Z e. ( X I Y ) <-> E. s
    e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. (
    1st ` X ) ) + ( t x. ( 1st ` Y ) ) ) = ( 1st ` Z ) /\ ( ( s x. ( 2nd ` X )
    ) + ( t x. ( 2nd ` Y ) ) ) = ( 2nd ` Z ) ) ) ) ) $=
    cX cP wcel cY cP wcel cZ cP wcel w3a vt cP vi vj vk cI cX cY cZ vs
      pp2kitv.1 cX cP wcel cY cP wcel cZ cP wcel simp1 cX cP wcel cY cP wcel
      cZ cP wcel simp2 cX cP wcel cY cP wcel cZ cP wcel simp3 cP cvv wcel cX
      cP wcel cY cP wcel cZ cP wcel w3a pp2kitv.2 a1i ppitv $.
$}

${
  $d P i j k s t $.
  $d U i $.
  $d U j $.
  $d U u v $.
  $d V i $.
  $d V j $.
  $d V u $.
  $d V v $.
  $d X i $.
  $d X j $.
  $d X k $.
  $d X s $.
  $d X t $.
  $d X u $.
  $d X v $.
  $d Y i $.
  $d Y j $.
  $d Y k $.
  $d Y s $.
  $d Y t $.
  $d Y u $.
  $d Y v $.
  $d Z i $.
  $d Z j $.
  $d Z k $.
  $d Z s $.
  $d Z t $.
  $d Z u $.
  $d Z v $.
  pp2kcol.1 $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  pp2kcol.2 $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
    ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i
    ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st
    ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
  pp2kcol.3 $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x.
    ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j
    ) ) ) = ( 2nd ` k ) ) ) } ) $.
  pp2kcol.4 $e |- ( ph -> X e. P ) $.
  pp2kcol.5 $e |- ( ph -> Y e. P ) $.
  pp2kcol.6 $e |- ( ph -> Z e. P ) $.
  pp2kcol.7 $e |- ( ph -> U e. P ) $.
  pp2kcol.8 $e |- ( ph -> V e. P ) $.
  pp2kcol.9 $e |- ( ph -> ( X D U ) = ( X D V ) ) $.
  pp2kcol.10 $e |- ( ph -> ( Y D U ) = ( Y D V ) ) $.
  pp2kcol.11 $e |- ( ph -> ( Z D U ) = ( Z D V ) ) $.
  pp2kcol.12 $e |- ( ph -> U =/= V ) $.
  $( Apply affine order to the disk coordinates. Each disjunct supplies one
    pair of weights for both coordinates. Translate it to interval membership
    on this same carrier. $)
  pp2kcol $p |- ( ph -> ( Z e. ( X I Y ) \/ X e. ( Z I Y ) \/ Y e. ( X I Z ) )
    ) $=
    wph cZ cX cY cI co wcel cX cZ cY cI co wcel cY cX cZ cI co wcel w3o cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX
      c1st cfv cmul co vt cv cY c1st cfv cmul co caddc co cZ c1st cfv wceq vs
      cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co cZ c2nd cfv
      wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs
      cv vt cv caddc co c1 wceq w3a vs cv cZ c1st cfv cmul co vt cv cY c1st
      cfv cmul co caddc co cX c1st cfv wceq vs cv cZ c2nd cfv cmul co vt cv cY
      c2nd cfv cmul co caddc co cX c2nd cfv wceq wa wa vt cr wrex vs cr wrex
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cY c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cY
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex w3o wph cX c1st cfv cY c1st
      cfv cZ c1st cfv cX c2nd cfv vs vt cY c2nd cfv cZ c2nd cfv cU c1st cfv c9
      cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co cV c1st cfv c9 cU c1st cfv cU c1st cfv cmul co
      cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cmin
      co cU c2nd cfv c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd
      cfv cmul co caddc co cmin co csqrt cfv cmul co cV c2nd cfv c9 cU c1st
      cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co
      csqrt cfv cmul co cmin co c9 c9 cV c1st cfv cV c1st cfv cmul co cV c2nd
      cfv cV c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cU c1st cfv cU
      c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmin co cmul co wph vu vv cX cP pp2kcol.1 pp2kcol.4 ppdisk1red wph
      vu vv cX cP pp2kcol.1 pp2kcol.4 ppdisk2red wph vu vv cY cP pp2kcol.1
      pp2kcol.5 ppdisk1red wph vu vv cY cP pp2kcol.1 pp2kcol.5 ppdisk2red wph
      vu vv cZ cP pp2kcol.1 pp2kcol.6 ppdisk1red wph vu vv cZ cP pp2kcol.1
      pp2kcol.6 ppdisk2red wph cU c1st cfv c9 cV c1st cfv cV c1st cfv cmul co
      cV c2nd cfv cV c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cV
      c1st cfv c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul
      co caddc co cmin co csqrt cfv cmul co wph cU c1st cfv c9 cV c1st cfv cV
      c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co caddc co cmin co csqrt
      cfv wph vu vv cU cP pp2kcol.1 pp2kcol.7 ppdisk1red wph vv vu cV cP
      pp2kcol.1 pp2kcol.8 pplifthre remulcld wph cV c1st cfv c9 cU c1st cfv cU
      c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt
      cfv wph vu vv cV cP pp2kcol.1 pp2kcol.8 ppdisk1red wph vv vu cU cP
      pp2kcol.1 pp2kcol.7 pplifthre remulcld resubcld wph cU c2nd cfv c9 cV
      c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co cV c2nd cfv c9 cU c1st cfv cU c1st cfv cmul co
      cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co wph
      cU c2nd cfv c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd cfv
      cmul co caddc co cmin co csqrt cfv wph vu vv cU cP pp2kcol.1 pp2kcol.7
      ppdisk2red wph vv vu cV cP pp2kcol.1 pp2kcol.8 pplifthre remulcld wph cV
      c2nd cfv c9 cU c1st cfv cU c1st cfv cmul co cU c2nd cfv cU c2nd cfv cmul
      co caddc co cmin co csqrt cfv wph vu vv cV cP pp2kcol.1 pp2kcol.8
      ppdisk2red wph vv vu cU cP pp2kcol.1 pp2kcol.7 pplifthre remulcld
      resubcld wph c9 c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv cV c2nd
      cfv cmul co caddc co cmin co csqrt cfv c9 cU c1st cfv cU c1st cfv cmul
      co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv cmin co c9
      cr wcel wph 9re a1i wph c9 cV c1st cfv cV c1st cfv cmul co cV c2nd cfv
      cV c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cU c1st cfv cU c1st
      cfv cmul co cU c2nd cfv cU c2nd cfv cmul co caddc co cmin co csqrt cfv
      wph vv vu cV cP pp2kcol.1 pp2kcol.8 pplifthre wph vv vu cU cP pp2kcol.1
      pp2kcol.7 pplifthre resubcld remulcld wph vv vu cD cP cU vi vj cV cX
      pp2kcol.1 pp2kcol.2 pp2kcol.4 pp2kcol.7 pp2kcol.8 pp2kcol.9 pp2kline wph
      vv vu cD cP cU vi vj cV cY pp2kcol.1 pp2kcol.2 pp2kcol.5 pp2kcol.7
      pp2kcol.8 pp2kcol.10 pp2kline wph vv vu cD cP cU vi vj cV cZ pp2kcol.1
      pp2kcol.2 pp2kcol.6 pp2kcol.7 pp2kcol.8 pp2kcol.11 pp2kline wph vv vu cP
      cU cV cX pp2kcol.1 pp2kcol.4 pp2kcol.7 pp2kcol.8 wph vv vu cD cP cU vi
      vj cV cX pp2kcol.1 pp2kcol.2 pp2kcol.4 pp2kcol.7 pp2kcol.8 pp2kcol.9
      pp2kline pp2kcol.12 pp2knormal hcplane wph cZ cX cY cI co wcel cc0 vs cv
      cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cY c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa
      wa vt cr wrex vs cr wrex cX cZ cY cI co wcel cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cZ c1st cfv cmul co vt cv
      cY c1st cfv cmul co caddc co cX c1st cfv wceq vs cv cZ c2nd cfv cmul co
      vt cv cY c2nd cfv cmul co caddc co cX c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex cY cX cZ cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
      cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul
      co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv
      cmul co caddc co cY c2nd cfv wceq wa wa vt cr wrex vs cr wrex wph cX cP
      wcel cY cP wcel cZ cP wcel cZ cX cY cI co wcel cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt
      cv cY c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul
      co vt cv cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa vt cr wrex
      vs cr wrex wb pp2kcol.4 pp2kcol.5 pp2kcol.6 vt cP vi vj vk cI cX cY cZ
      vs pp2kcol.3 vu vv cP pp2kcol.1 ppdiskex pp2kitv syl3anc wph cZ cP wcel
      cY cP wcel cX cP wcel cX cZ cY cI co wcel cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cZ c1st cfv cmul co vt cv
      cY c1st cfv cmul co caddc co cX c1st cfv wceq vs cv cZ c2nd cfv cmul co
      vt cv cY c2nd cfv cmul co caddc co cX c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex wb pp2kcol.6 pp2kcol.5 pp2kcol.4 vt cP vi vj vk cI cZ cY cX vs
      pp2kcol.3 vu vv cP pp2kcol.1 ppdiskex pp2kitv syl3anc wph cX cP wcel cZ
      cP wcel cY cP wcel cY cX cZ cI co wcel cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ
      c1st cfv cmul co caddc co cY c1st cfv wceq vs cv cX c2nd cfv cmul co vt
      cv cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex wb pp2kcol.4 pp2kcol.6 pp2kcol.5 vt cP vi vj vk cI cX cZ cY vs
      pp2kcol.3 vu vv cP pp2kcol.1 ppdiskex pp2kitv syl3anc 3orbi123d mpbird
      $.
$}

${
  $d P b c i j k s t $.
  $d P p q $.
  $d a b p u v $.
  $d a c q $.
  $d a i $.
  $d a j $.
  $d a k $.
  $d a s $.
  $d a t $.
  $d b q $.
  $d c p $.
  $d c u $.
  $d c v $.
  $d i p $.
  $d i q $.
  $d j p $.
  $d j q $.
  $d q u $.
  $d q v $.
  pp2kall.1 $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  pp2kall.2 $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
    ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i
    ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st
    ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
  pp2kall.3 $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x.
    ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j
    ) ) ) = ( 2nd ` k ) ) ) } ) $.
  $( Quantify over the three test points followed by the two sites. None of
    the dummy variables occur in the definitions of the operations. $)
  pp2kall $p |- A. a e. P A. b e. P A. c e. P A. p e. P A. q e. P ( ( ( ( a D
    p ) = ( a D q ) /\ ( b D p ) = ( b D q ) /\ ( c D p ) = ( c D q ) ) /\ p
    =/= q ) -> ( c e. ( a I b ) \/ a e. ( c I b ) \/ b e. ( a I c ) ) ) $=
    va cv vp cv cD co va cv vq cv cD co wceq vb cv vp cv cD co vb cv vq cv cD
      co wceq vc cv vp cv cD co vc cv vq cv cD co wceq w3a vp cv vq cv wne wa
      vc cv va cv vb cv cI co wcel va cv vc cv vb cv cI co wcel vb cv va cv vc
      cv cI co wcel w3o wi vq cP wral vp cP wral va vb vc cP cP cP va cv cP
      wcel vb cv cP wcel vc cv cP wcel w3a va cv vp cv cD co va cv vq cv cD co
      wceq vb cv vp cv cD co vb cv vq cv cD co wceq vc cv vp cv cD co vc cv vq
      cv cD co wceq w3a vp cv vq cv wne wa vc cv va cv vb cv cI co wcel va cv
      vc cv vb cv cI co wcel vb cv va cv vc cv cI co wcel w3o wi vp vq cP cP
      va cv cP wcel vb cv cP wcel vc cv cP wcel w3a vp cv cP wcel vq cv cP
      wcel wa wa va cv vp cv cD co va cv vq cv cD co wceq vb cv vp cv cD co vb
      cv vq cv cD co wceq vc cv vp cv cD co vc cv vq cv cD co wceq w3a vp cv
      vq cv wne wa vc cv va cv vb cv cI co wcel va cv vc cv vb cv cI co wcel
      vb cv va cv vc cv cI co wcel w3o va cv cP wcel vb cv cP wcel vc cv cP
      wcel w3a vp cv cP wcel vq cv cP wcel wa wa va cv vp cv cD co va cv vq cv
      cD co wceq vb cv vp cv cD co vb cv vq cv cD co wceq vc cv vp cv cD co vc
      cv vq cv cD co wceq w3a vp cv vq cv wne wa wa vv vu vt cD cP vp cv vi vj
      vk cI vq cv va cv vb cv vc cv vs pp2kall.1 pp2kall.2 pp2kall.3 va cv cP
      wcel vb cv cP wcel vc cv cP wcel vp cv cP wcel vq cv cP wcel wa va cv vp
      cv cD co va cv vq cv cD co wceq vb cv vp cv cD co vb cv vq cv cD co wceq
      vc cv vp cv cD co vc cv vq cv cD co wceq w3a vp cv vq cv wne wa simpll1
      va cv cP wcel vb cv cP wcel vc cv cP wcel vp cv cP wcel vq cv cP wcel wa
      va cv vp cv cD co va cv vq cv cD co wceq vb cv vp cv cD co vb cv vq cv
      cD co wceq vc cv vp cv cD co vc cv vq cv cD co wceq w3a vp cv vq cv wne
      wa simpll2 va cv cP wcel vb cv cP wcel vc cv cP wcel vp cv cP wcel vq cv
      cP wcel wa va cv vp cv cD co va cv vq cv cD co wceq vb cv vp cv cD co vb
      cv vq cv cD co wceq vc cv vp cv cD co vc cv vq cv cD co wceq w3a vp cv
      vq cv wne wa simpll3 va cv cP wcel vb cv cP wcel vc cv cP wcel w3a vp cv
      cP wcel vq cv cP wcel va cv vp cv cD co va cv vq cv cD co wceq vb cv vp
      cv cD co vb cv vq cv cD co wceq vc cv vp cv cD co vc cv vq cv cD co wceq
      w3a vp cv vq cv wne wa simplrl va cv cP wcel vb cv cP wcel vc cv cP wcel
      w3a vp cv cP wcel vq cv cP wcel va cv vp cv cD co va cv vq cv cD co wceq
      vb cv vp cv cD co vb cv vq cv cD co wceq vc cv vp cv cD co vc cv vq cv
      cD co wceq w3a vp cv vq cv wne wa simplrr va cv vp cv cD co va cv vq cv
      cD co wceq vb cv vp cv cD co vb cv vq cv cD co wceq vc cv vp cv cD co vc
      cv vq cv cD co wceq vp cv vq cv wne va cv cP wcel vb cv cP wcel vc cv cP
      wcel w3a vp cv cP wcel vq cv cP wcel wa wa simprl1 va cv vp cv cD co va
      cv vq cv cD co wceq vb cv vp cv cD co vb cv vq cv cD co wceq vc cv vp cv
      cD co vc cv vq cv cD co wceq vp cv vq cv wne va cv cP wcel vb cv cP wcel
      vc cv cP wcel w3a vp cv cP wcel vq cv cP wcel wa wa simprl2 va cv vp cv
      cD co va cv vq cv cD co wceq vb cv vp cv cD co vb cv vq cv cD co wceq vc
      cv vp cv cD co vc cv vq cv cD co wceq vp cv vq cv wne va cv cP wcel vb
      cv cP wcel vc cv cP wcel w3a vp cv cP wcel vq cv cP wcel wa wa simprl3
      va cv cP wcel vb cv cP wcel vc cv cP wcel w3a vp cv cP wcel vq cv cP
      wcel wa wa va cv vp cv cD co va cv vq cv cD co wceq vb cv vp cv cD co vb
      cv vq cv cD co wceq vc cv vp cv cD co vc cv vq cv cD co wceq w3a vp cv
      vq cv wne simprr pp2kcol ex ralrimivva rgen3 $.
$}

${
  $d a b c i j k p q s t x y $.
  $d f g h i $.
  $d f j $.
  $d f k $.
  $d f s $.
  $d f t $.
  $d f x $.
  $d f y $.
  $d g j $.
  $d g k $.
  $d g s $.
  $d g t $.
  $d g x $.
  $d g y $.
  $d h j $.
  $d h k $.
  $d h s $.
  $d h t $.
  $d h x $.
  $d h y $.
  $( A9 on exactly the expanded structure of ppkleinld and ppkleinnot. Direct
    proof on the radius-three chart. $)
  ppkleinud $p |- -. ( { <. ( Base ` ndx ) , { <. x , y >. | ( x e. RR /\ y e.
    RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } >. , <. ( dist ` ndx ) , ( i e. {
    <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ,
    j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` j ) ) + ( ( 2nd ` i ) x. (
    2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd
    ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( (
    2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) >. , <. ( Itv ` ndx ) , ( i e. { <. x
    , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e.
    { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) }
    |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 )
    ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 )
    /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( (
    s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) >. }
    sSet <. ( LineG ` ndx ) , ( f e. { <. x , y >. | ( x e. RR /\ y e. RR /\ (
    ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , g e. ( { <. x , y >. | ( x e. RR /\ y e.
    RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } \ { f } ) |-> { h e. { <. x , y >.
    | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | ( h e. ( f (
    i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 )
    ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k
    ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } )
    g ) \/ f e. ( h ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 )
    + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x
    ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e.
    RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s
    /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st `
    j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) =
    ( 2nd ` k ) ) ) } ) g ) \/ g e. ( f ( i e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e.
    RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y
    >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e.
    RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st
    ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) +
    ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) h ) ) } ) >. ) TarskiGDim>= 3
    $=
    va vb vc vq vp vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab c9
      vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv cmul
      co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv cmul co
      vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv c1st cfv
      vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co caddc co
      cmin co cmul co cdiv co cmpo vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cnx cbs cfv vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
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
      copab crab cmpo cop csts co vi vj vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
      caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo vf vg vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vf cv csn cdif vh cv vf cv vg cv vi
      vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc
      co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st
      cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs
      cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel
      vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab
      crab cmpo co wcel vf cv vh cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel vg cv vf cv vh cv
      vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv
      cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv
      c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv
      wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co
      vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab crab cmpo co wcel w3o vh vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo cnx
      cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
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
      clt wbr w3a vx vy copab crab cmpo cop ctp vx vy vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab eqid ppdiskex vi vj vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj
      cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co cmpo
      vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab vi vj vx vy vx cv cr wcel vy cv cr wcel vx cv
      c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab eqid ppdiskex vi vj vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv
      vj cv c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi
      cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin
      co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd
      cfv cmul co caddc co cmin co cmul co cdiv co cmpo eqid ppmdex vt vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vi vj vk vi vj vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
      caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo vs vx vy vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab eqid ppdiskex vi vj vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo eqid ppmiex
      cnx cbs cfv vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp
      co caddc co c9 clt wbr w3a vx vy copab cop cnx cds cfv vi vj vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st
      cfv cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2
      cexp co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv
      c2nd cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul
      co vj cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv
      co cmpo cop cnx citv cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp
      co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc
      co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo cop ctp eqid cnx cbs cfv vx cv cr wcel
      vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a
      vx vy copab cop cnx cds cfv vi vj vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv
      vj cv c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi
      cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin
      co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd
      cfv cmul co caddc co cmin co cmul co cdiv co cmpo cop cnx citv cfv vi vj
      vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv
      cmul co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv
      vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab
      cmpo cop ctp cnx clng cfv vf vg vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab vf cv csn cdif vh cv vf cv vg cv vi vj vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo co wcel vf
      cv vh cv vg cv vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab crab cmpo co wcel vg cv vf cv vh cv vi vj vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv
      c2 cexp co caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co
      vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv
      c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv
      wceq wa wa vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo
      co wcel w3o vh vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2
      cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo cop csts co eqid
      vx vy vt vf vg vh vi vj vk vs ppkleing vy vx vt vi vj vx cv cr wcel vy
      cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx
      vy copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab c9 vi cv c1st cfv vj cv c1st cfv
      cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co c2 cexp
      co c9 vi cv c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd
      cfv cmul co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj
      cv c2nd cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co cdiv co cmpo
      vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co
      c9 clt wbr w3a vx vy copab vi vj vk vi vj vx cv cr wcel vy cv cr wcel vx
      cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv
      cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt
      wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv
      vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs
      cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo vs vq vp va vb vc vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab eqid vi vj vx cv cr wcel vy cv cr wcel vx cv c2 cexp co
      vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd
      cfv cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv
      cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv
      c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co
      caddc co cmin co cmul co cdiv co cmpo eqid vi vj vx cv cr wcel vy cv cr
      wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo eqid pp2kall
      pp2str $.
$}
