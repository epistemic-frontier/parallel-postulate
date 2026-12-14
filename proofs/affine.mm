${
  ppaffsub.r1 $e |- ( ph -> A e. RR ) $.
  ppaffsub.r2 $e |- ( ph -> B e. RR ) $.
  ppaffsub.r3 $e |- ( ph -> S e. RR ) $.
  ppaffsub.r4 $e |- ( ph -> T e. RR ) $.
  ppaffsub.st $e |- ( ph -> ( S + T ) = 1 ) $.
$( Affine combinations preserve the constant term in the polar form. $)
  ppaffsub $p |- ( ph -> ( 9 - ( ( S x. A ) + ( T x. B ) ) ) = ( ( S x. ( 9 -
    A ) ) + ( T x. ( 9 - B ) ) ) ) $=
    wph c9 cS cA cmul co cT cB cmul co caddc co cmin co cS c9 cmul co cS cA
      cmul co cmin co cT c9 cmul co cT cB cmul co cmin co caddc co cS c9 cA
      cmin co cmul co cT c9 cB cmin co cmul co caddc co wph c9 cS cA cmul co
      cT cB cmul co caddc co cmin co cS c9 cmul co cT c9 cmul co caddc co cS
      cA cmul co cT cB cmul co caddc co cmin co cS c9 cmul co cS cA cmul co
      cmin co cT c9 cmul co cT cB cmul co cmin co caddc co wph c9 cS c9 cmul
      co cT c9 cmul co caddc co cS cA cmul co cT cB cmul co caddc co cmin wph
      cS c9 cmul co cT c9 cmul co caddc co c9 wph c9 cS cT wph c9 c9 cr wcel
      wph 9re a1i recnd wph cS ppaffsub.r3 recnd wph cT ppaffsub.r4 recnd
      ppaffsub.st pprayconst eqcomd oveq1d wph cS c9 cmul co cT c9 cmul co cS
      cA cmul co cT cB cmul co wph cS c9 cmul co wph cS c9 ppaffsub.r3 c9 cr
      wcel wph 9re a1i remulcld recnd wph cT c9 cmul co wph cT c9 ppaffsub.r4
      c9 cr wcel wph 9re a1i remulcld recnd wph cS cA cmul co wph cS cA
      ppaffsub.r3 ppaffsub.r1 remulcld recnd wph cT cB cmul co wph cT cB
      ppaffsub.r4 ppaffsub.r2 remulcld recnd addsub4d eqtrd wph cS c9 cmul co
      cS cA cmul co cmin co cS c9 cA cmin co cmul co cT c9 cmul co cT cB cmul
      co cmin co cT c9 cB cmin co cmul co caddc wph cS c9 cA cmin co cmul co
      cS c9 cmul co cS cA cmul co cmin co wph cS c9 cA wph cS ppaffsub.r3
      recnd wph c9 c9 cr wcel wph 9re a1i recnd wph cA ppaffsub.r1 recnd
      subdid eqcomd wph cT c9 cB cmin co cmul co cT c9 cmul co cT cB cmul co
      cmin co wph cT c9 cB wph cT ppaffsub.r4 recnd wph c9 c9 cr wcel wph 9re
      a1i recnd wph cB ppaffsub.r2 recnd subdid eqcomd oveq12d eqtrd $.
$}

${
  ppaffpol.r1 $e |- ( ph -> A e. RR ) $.
  ppaffpol.r2 $e |- ( ph -> B e. RR ) $.
  ppaffpol.r3 $e |- ( ph -> G e. RR ) $.
  ppaffpol.r4 $e |- ( ph -> H e. RR ) $.
  ppaffpol.r5 $e |- ( ph -> U e. RR ) $.
  ppaffpol.r6 $e |- ( ph -> V e. RR ) $.
  ppaffpol.r7 $e |- ( ph -> S e. RR ) $.
  ppaffpol.r8 $e |- ( ph -> T e. RR ) $.
  ppaffpol.st $e |- ( ph -> ( S + T ) = 1 ) $.
$( The numerator 9 minus the dot product is affine in its first point. $)
  ppaffpol $p |- ( ph -> ( 9 - ( ( ( ( S x. A ) + ( T x. G ) ) x. U ) + ( ( (
    S x. B ) + ( T x. H ) ) x. V ) ) ) = ( ( S x. ( 9 - ( ( A x. U ) + ( B x.
    V ) ) ) ) + ( T x. ( 9 - ( ( G x. U ) + ( H x. V ) ) ) ) ) ) $=
    wph c9 cS cA cmul co cT cG cmul co caddc co cU cmul co cS cB cmul co cT
      cH cmul co caddc co cV cmul co caddc co cmin co c9 cS cA cU cmul co cB
      cV cmul co caddc co cmul co cT cG cU cmul co cH cV cmul co caddc co
      cmul co caddc co cmin co cS c9 cA cU cmul co cB cV cmul co caddc co
      cmin co cmul co cT c9 cG cU cmul co cH cV cmul co caddc co cmin co cmul
      co caddc co wph cS cA cmul co cT cG cmul co caddc co cU cmul co cS cB
      cmul co cT cH cmul co caddc co cV cmul co caddc co cS cA cU cmul co cB
      cV cmul co caddc co cmul co cT cG cU cmul co cH cV cmul co caddc co
      cmul co caddc co c9 cmin wph cS cA cmul co cT cG cmul co caddc co cU
      cmul co cS cB cmul co cT cH cmul co caddc co cV cmul co caddc co cS cA
      cU cmul co cmul co cT cG cU cmul co cmul co caddc co cS cB cV cmul co
      cmul co cT cH cV cmul co cmul co caddc co caddc co cS cA cU cmul co cB
      cV cmul co caddc co cmul co cT cG cU cmul co cH cV cmul co caddc co
      cmul co caddc co wph cS cA cmul co cT cG cmul co caddc co cU cmul co cS
      cA cU cmul co cmul co cT cG cU cmul co cmul co caddc co cS cB cmul co
      cT cH cmul co caddc co cV cmul co cS cB cV cmul co cmul co cT cH cV
      cmul co cmul co caddc co caddc wph cA cG cU cS cT ppaffpol.r1
      ppaffpol.r3 ppaffpol.r5 ppaffpol.r7 ppaffpol.r8 ppcvxmul wph cB cH cV
      cS cT ppaffpol.r2 ppaffpol.r4 ppaffpol.r6 ppaffpol.r7 ppaffpol.r8
      ppcvxmul oveq12d wph cS cA cU cmul co cB cV cmul co caddc co cmul co cT
      cG cU cmul co cH cV cmul co caddc co cmul co caddc co cS cA cU cmul co
      cmul co cT cG cU cmul co cmul co caddc co cS cB cV cmul co cmul co cT
      cH cV cmul co cmul co caddc co caddc co wph cA cU cmul co cB cV cmul co
      cG cU cmul co cH cV cmul co cS cT wph cA cU ppaffpol.r1 ppaffpol.r5
      remulcld wph cB cV ppaffpol.r2 ppaffpol.r6 remulcld wph cG cU
      ppaffpol.r3 ppaffpol.r5 remulcld wph cH cV ppaffpol.r4 ppaffpol.r6
      remulcld ppaffpol.r7 ppaffpol.r8 ppcvxadd eqcomd eqtrd oveq2d wph cA cU
      cmul co cB cV cmul co caddc co cG cU cmul co cH cV cmul co caddc co cS
      cT wph cA cU cmul co cB cV cmul co wph cA cU ppaffpol.r1 ppaffpol.r5
      remulcld wph cB cV ppaffpol.r2 ppaffpol.r6 remulcld readdcld wph cG cU
      cmul co cH cV cmul co wph cG cU ppaffpol.r3 ppaffpol.r5 remulcld wph cH
      cV ppaffpol.r4 ppaffpol.r6 remulcld readdcld ppaffpol.r7 ppaffpol.r8
      ppaffpol.st ppaffsub eqtrd $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  $d u v i j U $.
  ppaffdisk.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppaffdisk.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppaffdisk.m1 $e |- ( ph -> X e. P ) $.
  ppaffdisk.m2 $e |- ( ph -> Y e. P ) $.
  ppaffdisk.m3 $e |- ( ph -> Z e. P ) $.
  ppaffdisk.m4 $e |- ( ph -> U e. P ) $.
  ppaffdisk.r1 $e |- ( ph -> S e. RR ) $.
  ppaffdisk.r2 $e |- ( ph -> T e. RR ) $.
  ppaffdisk.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( (
    ( S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( Evaluate the affine form on a point between two others. $)
  ppaffdisk $p |- ( ph -> ( 9 - ( ( ( 1st ` Y ) x. ( 1st ` U ) ) + ( ( 2nd `
    Y ) x. ( 2nd ` U ) ) ) ) = ( ( S x. ( 9 - ( ( ( 1st ` X ) x. ( 1st ` U )
    ) + ( ( 2nd ` X ) x. ( 2nd ` U ) ) ) ) ) + ( T x. ( 9 - ( ( ( 1st ` Z )
    x. ( 1st ` U ) ) + ( ( 2nd ` Z ) x. ( 2nd ` U ) ) ) ) ) ) ) $=
    wph c9 cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cU c1st cfv
      cmul co cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cU c2nd
      cfv cmul co caddc co cmin co c9 cY c1st cfv cU c1st cfv cmul co cY c2nd
      cfv cU c2nd cfv cmul co caddc co cmin co cS c9 cX c1st cfv cU c1st cfv
      cmul co cX c2nd cfv cU c2nd cfv cmul co caddc co cmin co cmul co cT c9
      cZ c1st cfv cU c1st cfv cmul co cZ c2nd cfv cU c2nd cfv cmul co caddc
      co cmin co cmul co caddc co wph cS cX c1st cfv cmul co cT cZ c1st cfv
      cmul co caddc co cU c1st cfv cmul co cS cX c2nd cfv cmul co cT cZ c2nd
      cfv cmul co caddc co cU c2nd cfv cmul co caddc co cY c1st cfv cU c1st
      cfv cmul co cY c2nd cfv cU c2nd cfv cmul co caddc co c9 cmin wph cS cX
      c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cU c1st cfv cmul co cY
      c1st cfv cU c1st cfv cmul co cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul
      co caddc co cU c2nd cfv cmul co cY c2nd cfv cU c2nd cfv cmul co caddc
      wph cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cY c1st cfv
      cU c1st cfv cmul wph cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cY c2nd cfv wceq wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc
      co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co
      cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co
      cY c2nd cfv wceq wa ppaffdisk.aff simprd simpld oveq1d wph cS cX c2nd
      cfv cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd cfv cU c2nd cfv
      cmul wph cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cY c1st
      cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd
      cfv wceq wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a
      cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cY c1st cfv wceq
      cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq
      wa ppaffdisk.aff simprd simprd oveq1d oveq12d oveq2d wph cX c1st cfv cX
      c2nd cfv cS cT cU c1st cfv cZ c1st cfv cZ c2nd cfv cU c2nd cfv wph vu
      vv cX cP ppaffdisk.p ppaffdisk.m1 ppdisk1red wph vu vv cX cP
      ppaffdisk.p ppaffdisk.m1 ppdisk2red wph vu vv cZ cP ppaffdisk.p
      ppaffdisk.m3 ppdisk1red wph vu vv cZ cP ppaffdisk.p ppaffdisk.m3
      ppdisk2red wph vu vv cU cP ppaffdisk.p ppaffdisk.m4 ppdisk1red wph vu
      vv cU cP ppaffdisk.p ppaffdisk.m4 ppdisk2red ppaffdisk.r1 ppaffdisk.r2
      wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle
      wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT
      cZ c1st cfv cmul co caddc co cY c1st cfv wceq cS cX c2nd cfv cmul co cT
      cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wa ppaffdisk.aff simpld
      simp3d ppaffpol eqtr3d $.
$}
