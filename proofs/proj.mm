$( Linearity of the Lorentz pairing in a homogeneous argument. $)

${
  ppprojmuli.1 $e |- ( ph -> C e. RR ) $.
  ppprojmuli.2 $e |- ( ph -> E e. RR ) $.
  ppprojmuli.3 $e |- ( ph -> W e. RR ) $.
  ppprojmuli.4 $e |- ( ph -> X e. RR ) $.
  ppprojmuli.5 $e |- ( ph -> Y e. RR ) $.
  ppprojmuli.6 $e |- ( ph -> Z e. RR ) $.
  ppprojmuli.7 $e |- ( ph -> T e. RR ) $.
  ppprojmuli.i $e |- ( ph -> ( W x. Z ) = ( ( C x. Y ) - ( E x. X ) ) ) $.
  ppprojmuli $p |- ( ph -> ( W x. ( Z x. T ) ) = ( ( C x. ( Y x. T ) ) - ( E
    x. ( X x. T ) ) ) ) $=
    wph cW cZ cT cmul co cmul co cC cY cmul co cT cmul co cE cX cmul co cT
      cmul co cmin co cC cY cT cmul co cmul co cE cX cT cmul co cmul co cmin
      co wph cW cZ cT cmul co cmul co cW cZ cmul co cT cmul co cC cY cmul co
      cE cX cmul co cmin co cT cmul co cC cY cmul co cT cmul co cE cX cmul co
      cT cmul co cmin co wph cW cZ cmul co cT cmul co cW cZ cT cmul co cmul
      co wph cW cZ cT wph cW ppprojmuli.3 recnd wph cZ ppprojmuli.6 recnd wph
      cT ppprojmuli.7 recnd mulassd eqcomd wph cW cZ cmul co cC cY cmul co cE
      cX cmul co cmin co cT cmul ppprojmuli.i oveq1d wph cC cY cmul co cE cX
      cmul co cT wph cC cY cmul co wph cC cY ppprojmuli.1 ppprojmuli.5
      remulcld recnd wph cE cX cmul co wph cE cX ppprojmuli.2 ppprojmuli.4
      remulcld recnd wph cT ppprojmuli.7 recnd subdird 3eqtrd wph cC cY cmul
      co cT cmul co cC cY cT cmul co cmul co cE cX cmul co cT cmul co cE cX
      cT cmul co cmul co cmin wph cC cY cT wph cC ppprojmuli.1 recnd wph cY
      ppprojmuli.5 recnd wph cT ppprojmuli.7 recnd mulassd wph cE cX cT wph
      cE ppprojmuli.2 recnd wph cX ppprojmuli.4 recnd wph cT ppprojmuli.7
      recnd mulassd oveq12d eqtrd $.
$}

${
  ppprojsum.1 $e |- ( ph -> C e. RR ) $.
  ppprojsum.2 $e |- ( ph -> E e. RR ) $.
  ppprojsum.3 $e |- ( ph -> W e. RR ) $.
  ppprojsum.4 $e |- ( ph -> A e. RR ) $.
  ppprojsum.5 $e |- ( ph -> B e. RR ) $.
  ppprojsum.6 $e |- ( ph -> U e. RR ) $.
  ppprojsum.7 $e |- ( ph -> V e. RR ) $.
  ppprojsum.8 $e |- ( ph -> X e. RR ) $.
  ppprojsum.9 $e |- ( ph -> Y e. RR ) $.
  ppprojsum.ia $e |- ( ph -> ( W x. A ) = ( ( C x. X ) - ( E x. U ) ) ) $.
  ppprojsum.ib $e |- ( ph -> ( W x. B ) = ( ( C x. Y ) - ( E x. V ) ) ) $.
  ppprojsum $p |- ( ph -> ( W x. ( A + B ) ) = ( ( C x. ( X + Y ) ) - ( E x.
    ( U + V ) ) ) ) $=
    wph cW cA cB caddc co cmul co cC cX cmul co cC cY cmul co caddc co cE cU
      cmul co cE cV cmul co caddc co cmin co cC cX cY caddc co cmul co cE cU
      cV caddc co cmul co cmin co wph cW cA cB caddc co cmul co cW cA cmul co
      cW cB cmul co caddc co cC cX cmul co cE cU cmul co cmin co cC cY cmul
      co cE cV cmul co cmin co caddc co cC cX cmul co cC cY cmul co caddc co
      cE cU cmul co cE cV cmul co caddc co cmin co wph cW cA cB wph cW
      ppprojsum.3 recnd wph cA ppprojsum.4 recnd wph cB ppprojsum.5 recnd
      adddid wph cW cA cmul co cC cX cmul co cE cU cmul co cmin co cW cB cmul
      co cC cY cmul co cE cV cmul co cmin co caddc ppprojsum.ia ppprojsum.ib
      oveq12d wph cC cX cmul co cC cY cmul co caddc co cE cU cmul co cE cV
      cmul co caddc co cmin co cC cX cmul co cE cU cmul co cmin co cC cY cmul
      co cE cV cmul co cmin co caddc co wph cC cX cmul co cC cY cmul co cE cU
      cmul co cE cV cmul co wph cC cX cmul co wph cC cX ppprojsum.1
      ppprojsum.8 remulcld recnd wph cC cY cmul co wph cC cY ppprojsum.1
      ppprojsum.9 remulcld recnd wph cE cU cmul co wph cE cU ppprojsum.2
      ppprojsum.6 remulcld recnd wph cE cV cmul co wph cE cV ppprojsum.2
      ppprojsum.7 remulcld recnd addsub4d eqcomd 3eqtrd wph cC cX cY caddc co
      cmul co cC cX cmul co cC cY cmul co caddc co cE cU cV caddc co cmul co
      cE cU cmul co cE cV cmul co caddc co cmin wph cC cX cY wph cC
      ppprojsum.1 recnd wph cX ppprojsum.8 recnd wph cY ppprojsum.9 recnd
      adddid wph cE cU cV wph cE ppprojsum.2 recnd wph cU ppprojsum.6 recnd
      wph cV ppprojsum.7 recnd adddid oveq12d eqtr4d $.
$}

${
  ppprojfn.1 $e |- ( ph -> C e. RR ) $.
  ppprojfn.2 $e |- ( ph -> E e. RR ) $.
  ppprojfn.3 $e |- ( ph -> W e. RR ) $.
  ppprojfn.4 $e |- ( ph -> X e. RR ) $.
  ppprojfn.5 $e |- ( ph -> Y e. RR ) $.
  ppprojfn.6 $e |- ( ph -> Z e. RR ) $.
  ppprojfn.w $e |- ( ph -> W = ( C - E ) ) $.
  ppprojfn.g $e |- ( ph -> ( W x. Z ) = ( ( C x. Y ) - ( E x. X ) ) ) $.
  ppprojfn $p |- ( ph -> ( W x. ( 9 - Z ) ) = ( ( C x. ( 9 - Y ) ) - ( E x. (
    9 - X ) ) ) ) $=
    wph cW c9 cZ cmin co cmul co cC c9 cmul co cC cY cmul co cmin co cE c9
      cmul co cE cX cmul co cmin co cmin co cC c9 cY cmin co cmul co cE c9 cX
      cmin co cmul co cmin co wph cW c9 cZ cmin co cmul co cW c9 cmul co cW
      cZ cmul co cmin co cC c9 cmul co cE c9 cmul co cmin co cC cY cmul co cE
      cX cmul co cmin co cmin co cC c9 cmul co cC cY cmul co cmin co cE c9
      cmul co cE cX cmul co cmin co cmin co wph cW c9 cZ wph cW ppprojfn.3
      recnd wph c9 c9 cr wcel wph 9re a1i recnd wph cZ ppprojfn.6 recnd
      subdid wph cW c9 cmul co cC c9 cmul co cE c9 cmul co cmin co cW cZ cmul
      co cC cY cmul co cE cX cmul co cmin co cmin wph cW c9 cmul co cC cE
      cmin co c9 cmul co cC c9 cmul co cE c9 cmul co cmin co wph cW cC cE
      cmin co c9 cmul ppprojfn.w oveq1d wph cC cE c9 wph cC ppprojfn.1 recnd
      wph cE ppprojfn.2 recnd wph c9 c9 cr wcel wph 9re a1i recnd subdird
      eqtrd ppprojfn.g oveq12d wph cC c9 cmul co cE c9 cmul co cC cY cmul co
      cE cX cmul co wph cC c9 cmul co wph cC c9 ppprojfn.1 c9 cr wcel wph 9re
      a1i remulcld recnd wph cE c9 cmul co wph cE c9 ppprojfn.2 c9 cr wcel
      wph 9re a1i remulcld recnd wph cC cY cmul co wph cC cY ppprojfn.1
      ppprojfn.5 remulcld recnd wph cE cX cmul co wph cE cX ppprojfn.2
      ppprojfn.4 remulcld recnd sub4d 3eqtrd wph cC c9 cY cmin co cmul co cC
      c9 cmul co cC cY cmul co cmin co cE c9 cX cmin co cmul co cE c9 cmul co
      cE cX cmul co cmin co cmin wph cC c9 cY wph cC ppprojfn.1 recnd wph c9
      c9 cr wcel wph 9re a1i recnd wph cY ppprojfn.5 recnd subdid wph cE c9
      cX wph cE ppprojfn.2 recnd wph c9 c9 cr wcel wph 9re a1i recnd wph cX
      ppprojfn.4 recnd subdid oveq12d eqtr4d $.
$}

${
  ppprojcan.1 $e |- ( ph -> A e. RR ) $.
  ppprojcan.2 $e |- ( ph -> B e. RR ) $.
  ppprojcan.3 $e |- ( ph -> C e. RR ) $.
  ppprojcan.4 $e |- ( ph -> E e. RR ) $.
  ppprojcan.5 $e |- ( ph -> H e. RR ) $.
  ppprojcan.6 $e |- ( ph -> K e. RR ) $.
  ppprojcan.7 $e |- ( ph -> R e. RR ) $.
  ppprojcan.h $e |- ( ph -> 0 < H ) $.
  ppprojcan.k $e |- ( ph -> 0 < K ) $.
  ppprojcan.c $e |- ( ph -> C = ( A / K ) ) $.
  ppprojcan.e $e |- ( ph -> E = ( B / H ) ) $.
  ppprojcan.s $e |- ( ph -> ( A - ( B x. R ) ) = S ) $.
  ppprojcan $p |- ( ph -> ( ( C x. ( K x. K ) ) - ( E x. ( ( H x. R ) x. K )
    ) ) = ( S x. K ) ) $=
    wph cC cK cK cmul co cmul co cE cH cR cmul co cK cmul co cmul co cmin co
      cA cK cmul co cB cR cmul co cK cmul co cmin co cS cK cmul co wph cC cK
      cK cmul co cmul co cA cK cmul co cE cH cR cmul co cK cmul co cmul co cB
      cR cmul co cK cmul co cmin wph cC cK cK cmul co cmul co cC cK cmul co
      cK cmul co cA cK cmul co wph cC cK cmul co cK cmul co cC cK cK cmul co
      cmul co wph cC cK cK wph cC ppprojcan.3 recnd wph cK ppprojcan.6 recnd
      wph cK ppprojcan.6 recnd mulassd eqcomd wph cC cK cmul co cA cK cmul
      wph cC cK cmul co cA cK cdiv co cK cmul co cA wph cC cA cK cdiv co cK
      cmul ppprojcan.c oveq1d wph cA cK wph cA ppprojcan.1 recnd wph cK
      ppprojcan.6 recnd wph cK ppprojcan.k gt0ne0d divcan1d eqtrd oveq1d
      eqtrd wph cE cH cR cmul co cK cmul co cmul co cE cH cR cmul co cmul co
      cK cmul co cB cR cmul co cK cmul co wph cE cH cR cmul co cmul co cK
      cmul co cE cH cR cmul co cK cmul co cmul co wph cE cH cR cmul co cK wph
      cE ppprojcan.4 recnd wph cH cR cmul co wph cH cR ppprojcan.5
      ppprojcan.7 remulcld recnd wph cK ppprojcan.6 recnd mulassd eqcomd wph
      cE cH cR cmul co cmul co cB cR cmul co cK cmul wph cE cH cR cmul co
      cmul co cE cH cmul co cR cmul co cB cR cmul co wph cE cH cmul co cR
      cmul co cE cH cR cmul co cmul co wph cE cH cR wph cE ppprojcan.4 recnd
      wph cH ppprojcan.5 recnd wph cR ppprojcan.7 recnd mulassd eqcomd wph cE
      cH cmul co cB cR cmul wph cE cH cmul co cB cH cdiv co cH cmul co cB wph
      cE cB cH cdiv co cH cmul ppprojcan.e oveq1d wph cB cH wph cB
      ppprojcan.2 recnd wph cH ppprojcan.5 recnd wph cH ppprojcan.h gt0ne0d
      divcan1d eqtrd oveq1d eqtrd oveq1d eqtrd oveq12d wph cA cB cR cmul co
      cmin co cK cmul co cA cK cmul co cB cR cmul co cK cmul co cmin co cS cK
      cmul co wph cA cB cR cmul co cK wph cA ppprojcan.1 recnd wph cB cR cmul
      co wph cB cR ppprojcan.2 ppprojcan.7 remulcld recnd wph cK ppprojcan.6
      recnd subdird wph cA cB cR cmul co cmin co cS cK cmul ppprojcan.s
      oveq1d eqtr3d eqtrd $.
$}

${
  ppprojrec.1 $e |- ( ph -> W e. RR ) $.
  ppprojrec.w $e |- ( ph -> 0 < W ) $.
  ppprojrec $p |- ( ph -> ( W x. ( sqrt ` ( 1 / ( W ^ 2 ) ) ) ) = 1 ) $=
    wph cW c1 cW c2 cexp co cdiv co csqrt cfv cmul co cW c1 cW cdiv co cmul
      co c1 wph c1 cW c2 cexp co cdiv co csqrt cfv c1 cW cdiv co cW cmul wph
      c1 cW c2 cexp co cdiv co csqrt cfv c1 csqrt cfv cW c2 cexp co csqrt cfv
      cdiv co c1 cW cdiv co wph c1 cW c2 cexp co c1 cr wcel wph 1re a1i cc0
      c1 cle wbr wph 0le1 a1i wph cW c2 cexp co wph cW ppprojrec.1 resqcld
      wph cW ppprojrec.1 wph cW ppprojrec.w gt0ne0d sqgt0d elrpd sqrtdivd wph
      c1 csqrt cfv c1 cW c2 cexp co csqrt cfv cW cdiv c1 csqrt cfv c1 wceq
      wph sqrt1 a1i wph cW ppprojrec.1 wph cc0 cW cc0 cr wcel wph 0re a1i
      ppprojrec.1 ppprojrec.w ltled sqrtsqd oveq12d eqtrd oveq2d wph c1 cW
      wph c1 c1 cr wcel wph 1re a1i recnd wph cW ppprojrec.1 recnd wph cW
      ppprojrec.w gt0ne0d divcan2d eqtrd $.
$}

${
  ppprojred.1 $e |- ( ph -> W e. RR ) $.
  ppprojred.2 $e |- ( ph -> H e. RR ) $.
  ppprojred.3 $e |- ( ph -> K e. RR ) $.
  ppprojred.4 $e |- ( ph -> R e. RR ) $.
  ppprojred.5 $e |- ( ph -> S e. RR ) $.
  ppprojred.k $e |- ( ph -> 0 < K ) $.
  ppprojred.h $e |- ( ph -> ( W x. H ) = 1 ) $.
  ppprojred.r $e |- ( ph -> ( W x. ( ( H x. R ) x. K ) ) = ( S x. K ) ) $.
  ppprojred $p |- ( ph -> R = S ) $=
    wph cR cS cK wph cR ppprojred.4 recnd wph cS ppprojred.5 recnd wph cK
      ppprojred.3 recnd wph cK ppprojred.k gt0ne0d wph cW cH cR cmul co cK
      cmul co cmul co cR cK cmul co cS cK cmul co wph cW cH cR cmul co cK
      cmul co cmul co cW cH cR cmul co cmul co cK cmul co cR cK cmul co wph
      cW cH cR cmul co cmul co cK cmul co cW cH cR cmul co cK cmul co cmul co
      wph cW cH cR cmul co cK wph cW ppprojred.1 recnd wph cH cR cmul co wph
      cH cR ppprojred.2 ppprojred.4 remulcld recnd wph cK ppprojred.3 recnd
      mulassd eqcomd wph cW cH cR cmul co cmul co cR cK cmul wph cW cH cR
      cmul co cmul co cW cH cmul co cR cmul co c1 cR cmul co cR wph cW cH
      cmul co cR cmul co cW cH cR cmul co cmul co wph cW cH cR wph cW
      ppprojred.1 recnd wph cH ppprojred.2 recnd wph cR ppprojred.4 recnd
      mulassd eqcomd wph cW cH cmul co c1 cR cmul ppprojred.h oveq1d wph cR
      wph cR ppprojred.4 recnd mullidd 3eqtrd oveq1d eqtrd ppprojred.r eqtr3d
      mulcan2ad $.
$}

${
  $d u v $.
  $d i j $.
  $d i P $.
  $d j P $.
  $d u X $.
  $d v X $.
  $d i X $.
  $d j X $.
  $d u Y $.
  $d v Y $.
  $d i Y $.
  $d j Y $.
  $d u Z $.
  $d v Z $.
  $d i Z $.
  $d j Z $.
  ppproj.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppproj.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
    ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st `
    i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
    1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
  ppproj.x $e |- ( ph -> X e. P ) $.
  ppproj.y $e |- ( ph -> Y e. P ) $.
  ppproj.1 $e |- ( ph -> A e. RR ) $.
  ppproj.2 $e |- ( ph -> B e. RR ) $.
  ppproj.3 $e |- ( ph -> C e. RR ) $.
  ppproj.4 $e |- ( ph -> E e. RR ) $.
  ppproj.5 $e |- ( ph -> L e. RR ) $.
  ppproj.6 $e |- ( ph -> M e. RR ) $.
  ppproj.7 $e |- ( ph -> W e. RR ) $.
  ppproj.8 $e |- ( ph -> S e. RR ) $.
  ppproj.s $e |- ( ph -> 0 < S ) $.
  ppproj.a $e |- ( ph -> ( A - ( B x. ( sqrt ` ( X D Y ) ) ) ) = S ) $.
  ppproj.c $e |- ( ph -> C = ( A / ( sqrt ` ( 9 - ( ( ( 1st ` Y ) x. ( 1st `
    Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) ) ) $.
  ppproj.e $e |- ( ph -> E = ( B / ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. ( 1st `
    X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) ) $.
  ppproj.w $e |- ( ph -> W = ( C - E ) ) $.
  ppproj.l $e |- ( ph -> L = ( ( C x. ( 1st ` Y ) ) - ( E x. ( 1st ` X ) ) )
    ) $.
  ppproj.m $e |- ( ph -> M = ( ( C x. ( 2nd ` Y ) ) - ( E x. ( 2nd ` X ) ) )
    ) $.
  ppproj.ne $e |- ( ph -> W =/= 0 ) $.
  ppproj.z $e |- ( ph -> Z = <. ( L / W ) , ( M / W ) >. ) $.
  ppproj.n $e |- ( ph -> ( 9 - ( ( ( L / W ) x. ( L / W ) ) + ( ( M / W ) x.
    ( M / W ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $.
$( Affine linearity of the unnormalized pairing after clearing W. $)
  ppprojlin $p |- ( ph -> ( W x. ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Y ) ) + ( (
    2nd ` Z ) x. ( 2nd ` Y ) ) ) ) ) = ( ( C x. ( 9 - ( ( ( 1st ` Y ) x. (
    1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) - ( E x. ( 9 - ( ( (
    1st ` X ) x. ( 1st ` Y ) ) + ( ( 2nd ` X ) x. ( 2nd ` Y ) ) ) ) ) ) ) $=
    wph cC cE cW cX c1st cfv cY c1st cfv cmul co cX c2nd cfv cY c2nd cfv cmul
      co caddc co cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
      cmul co caddc co cZ c1st cfv cY c1st cfv cmul co cZ c2nd cfv cY c2nd
      cfv cmul co caddc co ppproj.3 ppproj.4 ppproj.7 wph cX c1st cfv cY c1st
      cfv cmul co cX c2nd cfv cY c2nd cfv cmul co wph cX c1st cfv cY c1st cfv
      wph vu vv cX cP ppproj.p ppproj.x ppdisk1red wph vu vv cY cP ppproj.p
      ppproj.y ppdisk1red remulcld wph cX c2nd cfv cY c2nd cfv wph vu vv cX
      cP ppproj.p ppproj.x ppdisk2red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk2red remulcld readdcld wph cY c1st cfv cY c1st cfv cmul co cY
      c2nd cfv cY c2nd cfv cmul co wph cY c1st cfv cY c1st cfv wph vu vv cY
      cP ppproj.p ppproj.y ppdisk1red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk1red remulcld wph cY c2nd cfv cY c2nd cfv wph vu vv cY cP
      ppproj.p ppproj.y ppdisk2red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk2red remulcld readdcld wph cZ c1st cfv cY c1st cfv cmul co cZ
      c2nd cfv cY c2nd cfv cmul co wph cZ c1st cfv cY c1st cfv wph vu vv cZ
      cP ppproj.p wph vv vu cP cL cM cW cZ ppproj.p ppproj.5 ppproj.6
      ppproj.7 ppproj.ne ppproj.z ppproj.n ppprojmem ppdisk1red wph vu vv cY
      cP ppproj.p ppproj.y ppdisk1red remulcld wph cZ c2nd cfv cY c2nd cfv
      wph vu vv cZ cP ppproj.p wph vv vu cP cL cM cW cZ ppproj.p ppproj.5
      ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n ppprojmem ppdisk2red wph
      vu vv cY cP ppproj.p ppproj.y ppdisk2red remulcld readdcld ppproj.w wph
      cZ c1st cfv cY c1st cfv cmul co cZ c2nd cfv cY c2nd cfv cmul co cC cX
      c1st cfv cY c1st cfv cmul co cE cX c2nd cfv cY c2nd cfv cmul co cW cY
      c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co ppproj.3
      ppproj.4 ppproj.7 wph cZ c1st cfv cY c1st cfv wph vu vv cZ cP ppproj.p
      wph vv vu cP cL cM cW cZ ppproj.p ppproj.5 ppproj.6 ppproj.7 ppproj.ne
      ppproj.z ppproj.n ppprojmem ppdisk1red wph vu vv cY cP ppproj.p
      ppproj.y ppdisk1red remulcld wph cZ c2nd cfv cY c2nd cfv wph vu vv cZ
      cP ppproj.p wph vv vu cP cL cM cW cZ ppproj.p ppproj.5 ppproj.6
      ppproj.7 ppproj.ne ppproj.z ppproj.n ppprojmem ppdisk2red wph vu vv cY
      cP ppproj.p ppproj.y ppdisk2red remulcld wph cX c1st cfv cY c1st cfv
      wph vu vv cX cP ppproj.p ppproj.x ppdisk1red wph vu vv cY cP ppproj.p
      ppproj.y ppdisk1red remulcld wph cX c2nd cfv cY c2nd cfv wph vu vv cX
      cP ppproj.p ppproj.x ppdisk2red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk2red remulcld wph cY c1st cfv cY c1st cfv wph vu vv cY cP
      ppproj.p ppproj.y ppdisk1red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk1red remulcld wph cY c2nd cfv cY c2nd cfv wph vu vv cY cP
      ppproj.p ppproj.y ppdisk2red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk2red remulcld wph cC cY c1st cfv cE cW cX c1st cfv cY c1st cfv cZ
      c1st cfv ppproj.3 ppproj.4 ppproj.7 wph vu vv cX cP ppproj.p ppproj.x
      ppdisk1red wph vu vv cY cP ppproj.p ppproj.y ppdisk1red wph vu vv cZ cP
      ppproj.p wph vv vu cP cL cM cW cZ ppproj.p ppproj.5 ppproj.6 ppproj.7
      ppproj.ne ppproj.z ppproj.n ppprojmem ppdisk1red wph vu vv cY cP
      ppproj.p ppproj.y ppdisk1red wph cW cZ c1st cfv cmul co cW cL cW cdiv
      co cmul co cL cC cY c1st cfv cmul co cE cX c1st cfv cmul co cmin co wph
      cZ c1st cfv cL cW cdiv co cW cmul wph cL cM cW cZ ppproj.z ppproj1
      oveq2d wph cL cW wph cL ppproj.5 recnd wph cW ppproj.7 recnd ppproj.ne
      divcan2d ppproj.l 3eqtrd ppprojmuli wph cC cY c2nd cfv cE cW cX c2nd
      cfv cY c2nd cfv cZ c2nd cfv ppproj.3 ppproj.4 ppproj.7 wph vu vv cX cP
      ppproj.p ppproj.x ppdisk2red wph vu vv cY cP ppproj.p ppproj.y
      ppdisk2red wph vu vv cZ cP ppproj.p wph vv vu cP cL cM cW cZ ppproj.p
      ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n ppprojmem
      ppdisk2red wph vu vv cY cP ppproj.p ppproj.y ppdisk2red wph cW cZ c2nd
      cfv cmul co cW cM cW cdiv co cmul co cM cC cY c2nd cfv cmul co cE cX
      c2nd cfv cmul co cmin co wph cZ c2nd cfv cM cW cdiv co cW cmul wph cL
      cM cW cZ ppproj.z ppproj2 oveq2d wph cM cW wph cM ppproj.6 recnd wph cW
      ppproj.7 recnd ppproj.ne divcan2d ppproj.m 3eqtrd ppprojmuli ppprojsum
      ppprojfn $.
  ppprojsk $p |- ( ph -> ( W x. ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Y ) ) + ( (
    2nd ` Z ) x. ( 2nd ` Y ) ) ) ) ) = ( S x. ( sqrt ` ( 9 - ( ( ( 1st ` Y )
    x. ( 1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) ) ) $=
    wph cW c9 cZ c1st cfv cY c1st cfv cmul co cZ c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co cmul co cC c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
      cfv cY c2nd cfv cmul co caddc co cmin co cmul co cE c9 cX c1st cfv cY
      c1st cfv cmul co cX c2nd cfv cY c2nd cfv cmul co caddc co cmin co cmul
      co cmin co cC c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd
      cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul
      co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cmul co cE c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv
      cmul co caddc co cmin co csqrt cfv cX cY cD co csqrt cfv cmul co c9 cY
      c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co cmul co cmin co cS c9 cY c1st cfv cY c1st cfv
      cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co wph vv vu cA cB cC cD cP cS vi vj cE cL cM cW cX cY cZ ppproj.p
      ppproj.d ppproj.x ppproj.y ppproj.1 ppproj.2 ppproj.3 ppproj.4 ppproj.5
      ppproj.6 ppproj.7 ppproj.8 ppproj.s ppproj.a ppproj.c ppproj.e ppproj.w
      ppproj.l ppproj.m ppproj.ne ppproj.z ppproj.n ppprojlin wph cC c9 cY
      c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
      cmin co cmul co cC c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
      c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv
      cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co cmul co cE c9 cX c1st cfv cY c1st cfv cmul co cX c2nd cfv cY c2nd
      cfv cmul co caddc co cmin co cmul co cE c9 cX c1st cfv cX c1st cfv cmul
      co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cX cY cD
      co csqrt cfv cmul co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cmul co cmin wph c9
      cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc
      co cmin co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
      cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co
      cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cC
      cmul wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
      cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co
      cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co c9
      cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc
      co cmin co wph vv vu cY cP ppproj.p ppproj.y pplifthmul eqcomd oveq2d
      wph c9 cX c1st cfv cY c1st cfv cmul co cX c2nd cfv cY c2nd cfv cmul co
      caddc co cmin co c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd
      cfv cmul co caddc co cmin co csqrt cfv cX cY cD co csqrt cfv cmul co c9
      cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc
      co cmin co csqrt cfv cmul co cE cmul wph vv vu cX cY cD cP vi vj
      ppproj.p ppproj.d ppproj.x ppproj.y ppliftpair oveq2d oveq12d wph cA cB
      cC cX cY cD co csqrt cfv cS cE c9 cX c1st cfv cX c1st cfv cmul co cX
      c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv
      cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co
      csqrt cfv ppproj.1 ppproj.2 ppproj.3 ppproj.4 wph vv vu cX cP ppproj.p
      ppproj.x pplifthre wph vv vu cY cP ppproj.p ppproj.y pplifthre wph vv
      vu cX cY cD cP vi vj ppproj.p ppproj.d ppproj.x ppproj.y ppliftmre wph
      vv vu cX cP ppproj.p ppproj.x pplifthpos wph vv vu cY cP ppproj.p
      ppproj.y pplifthpos ppproj.c ppproj.e ppproj.a ppprojcan 3eqtrd $.
$( Two positive pairings force the time coordinate to be positive. $)
  ppprojpos $p |- ( ph -> 0 < W ) $=
    wph cc0 cW clt wbr cc0 cW c9 cZ c1st cfv cY c1st cfv cmul co cZ c2nd cfv
      cY c2nd cfv cmul co caddc co cmin co cmul co clt wbr wph cc0 cS c9 cY
      c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co cW c9 cZ c1st cfv cY c1st cfv cmul co cZ c2nd
      cfv cY c2nd cfv cmul co caddc co cmin co cmul co clt wph cS c9 cY c1st
      cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin
      co csqrt cfv ppproj.8 wph vv vu cY cP ppproj.p ppproj.y pplifthre
      ppproj.s wph vv vu cY cP ppproj.p ppproj.y pplifthpos mulgt0d wph vv vu
      cA cB cC cD cP cS vi vj cE cL cM cW cX cY cZ ppproj.p ppproj.d ppproj.x
      ppproj.y ppproj.1 ppproj.2 ppproj.3 ppproj.4 ppproj.5 ppproj.6 ppproj.7
      ppproj.8 ppproj.s ppproj.a ppproj.c ppproj.e ppproj.w ppproj.l ppproj.m
      ppproj.ne ppproj.z ppproj.n ppprojsk breqtrrd wph cW c9 cZ c1st cfv cY
      c1st cfv cmul co cZ c2nd cfv cY c2nd cfv cmul co caddc co cmin co
      ppproj.7 wph vv vu cZ cY cP ppproj.p wph vv vu cP cL cM cW cZ ppproj.p
      ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n ppprojmem
      ppproj.y ppdisknred wph vv vu cZ cY cP ppproj.p wph vv vu cP cL cM cW
      cZ ppproj.p ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n
      ppprojmem ppproj.y ppdiskmixpos ppmulgt0b2d mpbird $.
  ppprojwh $p |- ( ph -> ( W x. ( sqrt ` ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z )
    ) + ( ( 2nd ` Z ) x. ( 2nd ` Z ) ) ) ) ) ) = 1 ) $=
    wph cW c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co cW c1 cW c2 cexp co cdiv co csqrt
      cfv cmul co c1 wph c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ
      c2nd cfv cmul co caddc co cmin co csqrt cfv c1 cW c2 cexp co cdiv co
      csqrt cfv cW cmul wph c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ
      c2nd cfv cmul co caddc co cmin co c1 cW c2 cexp co cdiv co csqrt wph cL
      cM cW cZ ppproj.z ppproj.n ppprojmag fveq2d oveq2d wph cW ppproj.7 wph
      vv vu cA cB cC cD cP cS vi vj cE cL cM cW cX cY cZ ppproj.p ppproj.d
      ppproj.x ppproj.y ppproj.1 ppproj.2 ppproj.3 ppproj.4 ppproj.5 ppproj.6
      ppproj.7 ppproj.8 ppproj.s ppproj.a ppproj.c ppproj.e ppproj.w ppproj.l
      ppproj.m ppproj.ne ppproj.z ppproj.n ppprojpos ppprojrec eqtrd $.
$( The normalized pairing of the starting and projected points is precisely S. $)
  ppprojm $p |- ( ph -> ( sqrt ` ( Y D Z ) ) = S ) $=
    wph cY cZ cD co csqrt cfv cZ cY cD co csqrt cfv cS wph vv vu cY cZ cD cP
      vi vj ppproj.p ppproj.d ppproj.y wph vv vu cP cL cM cW cZ ppproj.p
      ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n ppprojmem
      ppliftmcom wph cZ cY cD co csqrt cfv cS c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cY
      c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
      cmin co csqrt cfv cW ppproj.7 wph vv vu cZ cP ppproj.p wph vv vu cP cL
      cM cW cZ ppproj.p ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z
      ppproj.n ppprojmem pplifthre wph vv vu cY cP ppproj.p ppproj.y
      pplifthre wph vv vu cZ cY cD cP vi vj ppproj.p ppproj.d wph vv vu cP cL
      cM cW cZ ppproj.p ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z
      ppproj.n ppprojmem ppproj.y ppliftmre ppproj.8 wph vv vu cY cP ppproj.p
      ppproj.y pplifthpos wph vv vu cA cB cC cD cP cS vi vj cE cL cM cW cX cY
      cZ ppproj.p ppproj.d ppproj.x ppproj.y ppproj.1 ppproj.2 ppproj.3
      ppproj.4 ppproj.5 ppproj.6 ppproj.7 ppproj.8 ppproj.s ppproj.a ppproj.c
      ppproj.e ppproj.w ppproj.l ppproj.m ppproj.ne ppproj.z ppproj.n
      ppprojwh wph cW c9 cZ c1st cfv cY c1st cfv cmul co cZ c2nd cfv cY c2nd
      cfv cmul co caddc co cmin co cmul co cW c9 cZ c1st cfv cZ c1st cfv cmul
      co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv cZ cY cD
      co csqrt cfv cmul co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cmul co cS c9 cY
      c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co wph c9 cZ c1st cfv cY c1st cfv cmul co cZ
      c2nd cfv cY c2nd cfv cmul co caddc co cmin co c9 cZ c1st cfv cZ c1st
      cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co cmin co csqrt cfv
      cZ cY cD co csqrt cfv cmul co c9 cY c1st cfv cY c1st cfv cmul co cY
      c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cW cmul
      wph vv vu cZ cY cD cP vi vj ppproj.p ppproj.d wph vv vu cP cL cM cW cZ
      ppproj.p ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n
      ppprojmem ppproj.y ppliftpair oveq2d wph vv vu cA cB cC cD cP cS vi vj
      cE cL cM cW cX cY cZ ppproj.p ppproj.d ppproj.x ppproj.y ppproj.1
      ppproj.2 ppproj.3 ppproj.4 ppproj.5 ppproj.6 ppproj.7 ppproj.8 ppproj.s
      ppproj.a ppproj.c ppproj.e ppproj.w ppproj.l ppproj.m ppproj.ne
      ppproj.z ppproj.n ppprojsk eqtr3d ppprojred eqtrd $.
$( The projected point realizes the prescribed squared distance. $)
  ppprojdist $p |- ( ph -> ( Y D Z ) = ( S ^ 2 ) ) $=
    wph cY cZ cD co csqrt cfv c2 cexp co cY cZ cD co cS c2 cexp co wph vv vu
      cY cZ cD cP vi vj ppproj.p ppproj.d ppproj.y wph vv vu cP cL cM cW cZ
      ppproj.p ppproj.5 ppproj.6 ppproj.7 ppproj.ne ppproj.z ppproj.n
      ppprojmem ppliftms wph cY cZ cD co csqrt cfv cS c2 cexp wph vv vu cA cB
      cC cD cP cS vi vj cE cL cM cW cX cY cZ ppproj.p ppproj.d ppproj.x
      ppproj.y ppproj.1 ppproj.2 ppproj.3 ppproj.4 ppproj.5 ppproj.6 ppproj.7
      ppproj.8 ppproj.s ppproj.a ppproj.c ppproj.e ppproj.w ppproj.l ppproj.m
      ppproj.ne ppproj.z ppproj.n ppprojm oveq1d eqtr3d $.
$}
