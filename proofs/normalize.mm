${
  ppzeroend.r1 $e |- ( ph -> A e. RR ) $.
  ppzeroend.r2 $e |- ( ph -> B e. RR ) $.
  ppzeroend.r3 $e |- ( ph -> S e. RR ) $.
  ppzeroend.r4 $e |- ( ph -> T e. RR ) $.
  ppzeroend.st $e |- ( ph -> ( S + T ) = 1 ) $.
$( At zero second weight the affine expression equals its first argument. $)
  ppzeroend $p |- ( ( ph /\ T = 0 ) -> ( ( S x. A ) + ( T x. B ) ) = A ) $=
    wph cT cc0 wceq wa cS cA cmul co cT cB cmul co caddc co cS cA cmul co cT
      cA cmul co caddc co cA wph cT cc0 wceq wa cT cB cmul co cT cA cmul co
      cS cA cmul co caddc wph cT cc0 wceq wa cT cB cmul co cc0 cT cA cmul co
      wph cT cc0 wceq wa cT cB cmul co cc0 cB cmul co cc0 wph cT cc0 wceq wa
      cT cc0 cB cmul wph cT cc0 wceq simpr oveq1d wph cc0 cB cmul co cc0 wceq
      cT cc0 wceq wph cB wph cB ppzeroend.r2 recnd mul02d adantr eqtrd wph cT
      cc0 wceq wa cT cA cmul co cc0 cA cmul co cc0 wph cT cc0 wceq wa cT cc0
      cA cmul wph cT cc0 wceq simpr oveq1d wph cc0 cA cmul co cc0 wceq cT cc0
      wceq wph cA wph cA ppzeroend.r1 recnd mul02d adantr eqtrd eqtr4d oveq2d
      wph cS cA cmul co cT cA cmul co caddc co cA wceq cT cc0 wceq wph cA cS
      cT wph cA ppzeroend.r1 recnd wph cS ppzeroend.r3 recnd wph cT
      ppzeroend.r4 recnd ppzeroend.st pprayconst adantr eqtrd $.
$}

${
  $d u v i j $.
  $d i j P $.
  $d u v i j X $.
  $d u v i j Y $.
  $d u v i j Z $.
  ppweightpos.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 )
    + ( v ^ 2 ) ) < 9 ) } $.
  ppweightpos.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x.
    ( 1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppweightpos.m1 $e |- ( ph -> X e. P ) $.
  ppweightpos.m2 $e |- ( ph -> Y e. P ) $.
  ppweightpos.m3 $e |- ( ph -> Z e. P ) $.
  ppweightpos.ne $e |- ( ph -> X =/= Y ) $.
  ppweightpos.r1 $e |- ( ph -> S e. RR ) $.
  ppweightpos.r2 $e |- ( ph -> T e. RR ) $.
  ppweightpos.aff $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ (
    ( ( S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` Y ) /\ ( ( S x.
    ( 2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` Y ) ) ) ) $.
$( Distinct first and middle points force a positive second weight. $)
  ppweightpos $p |- ( ph -> 0 < T ) $=
    wph cc0 cT cc0 cr wcel wph 0re a1i ppweightpos.r2 wph cc0 cS cle wbr cc0
      cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0 cT cle wbr cS
      cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cY c2nd cfv wceq wa ppweightpos.aff simpld simp2d wph cX cY
      wne cT cc0 wne ppweightpos.ne wph cT cc0 cX cY wph cT cc0 wceq cX cY
      wceq wph cT cc0 wceq wa vu vv cX cY cP ppweightpos.p wph cX cP wcel cT
      cc0 wceq ppweightpos.m1 adantr wph cY cP wcel cT cc0 wceq
      ppweightpos.m2 adantr wph cT cc0 wceq wa cS cX c1st cfv cmul co cT cZ
      c1st cfv cmul co caddc co cX c1st cfv cY c1st cfv wph cX c1st cfv cZ
      c1st cfv cS cT wph vu vv cX cP ppweightpos.p ppweightpos.m1 ppdisk1red
      wph vu vv cZ cP ppweightpos.p ppweightpos.m3 ppdisk1red ppweightpos.r1
      ppweightpos.r2 wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq
      wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st
      cfv cmul co cT cZ c1st cfv cmul co caddc co cY c1st cfv wceq cS cX c2nd
      cfv cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wa
      ppweightpos.aff simpld simp3d ppzeroend wph cS cX c1st cfv cmul co cT
      cZ c1st cfv cmul co caddc co cY c1st cfv wceq cT cc0 wceq wph cS cX
      c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cY c1st cfv wceq cS cX
      c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wph
      cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv
      cmul co cT cZ c1st cfv cmul co caddc co cY c1st cfv wceq cS cX c2nd cfv
      cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd cfv wceq wa
      ppweightpos.aff simprd simpld adantr eqtr3d wph cT cc0 wceq wa cS cX
      c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cX c2nd cfv cY c2nd
      cfv wph cX c2nd cfv cZ c2nd cfv cS cT wph vu vv cX cP ppweightpos.p
      ppweightpos.m1 ppdisk2red wph vu vv cZ cP ppweightpos.p ppweightpos.m3
      ppdisk2red ppweightpos.r1 ppweightpos.r2 wph cc0 cS cle wbr cc0 cT cle
      wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0 cT cle wbr cS cT
      caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cY c2nd cfv wceq wa ppweightpos.aff simpld simp3d ppzeroend
      wph cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cY c2nd cfv
      wceq cT cc0 wceq wph cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cY c2nd cfv wceq wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc
      co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co
      cY c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co
      cY c2nd cfv wceq wa ppweightpos.aff simprd simprd adantr eqtr3d
      ppdiskeqd ex necon3d mpd leneltd $.
$}

${
  ppiso.r1 $e |- ( ph -> A e. RR ) $.
  ppiso.r2 $e |- ( ph -> B e. RR ) $.
  ppiso.r3 $e |- ( ph -> H e. RR ) $.
  ppiso.r4 $e |- ( ph -> K e. RR ) $.
  ppiso.nz $e |- ( ph -> H =/= 0 ) $.
  ppiso.ab $e |- ( ph -> ( B + ( H x. K ) ) = A ) $.
$( Solve for the second summand after division by a nonzero scalar. $)
  ppiso $p |- ( ph -> K = ( ( A / H ) - ( B / H ) ) ) $=
    wph cA cB cmin co cH cdiv co cK cA cH cdiv co cB cH cdiv co cmin co wph
      cA cB cmin co cH cdiv co cK wceq cA cB cmin co cH cK cmul co wceq wph
      cA cB cmin co cH cK cmul co wceq cB cH cK cmul co caddc co cA wceq
      ppiso.ab wph cA cB cH cK cmul co wph cA ppiso.r1 recnd wph cB ppiso.r2
      recnd wph cH cK cmul co wph cH cK ppiso.r3 ppiso.r4 remulcld recnd
      subaddd mpbird wph cA cB cmin co cK cH wph cA cB cmin co wph cA cB
      ppiso.r1 ppiso.r2 resubcld recnd wph cK ppiso.r4 recnd wph cH ppiso.r3
      recnd ppiso.nz divmul2d mpbird wph cA cB cH wph cA ppiso.r1 recnd wph
      cB ppiso.r2 recnd wph cH ppiso.r3 recnd ppiso.nz divsubdird eqtr3d $.
$}

${
  ppafquot.r1 $e |- ( ph -> A e. RR ) $.
  ppafquot.r2 $e |- ( ph -> B e. RR ) $.
  ppafquot.r3 $e |- ( ph -> H e. RR ) $.
  ppafquot.nz $e |- ( ph -> H =/= 0 ) $.
$( Move the divisor to the first factor. $)
  ppafquot $p |- ( ph -> ( ( A x. B ) / H ) = ( ( A / H ) x. B ) ) $=
    wph cA cB cmul co cH cdiv co cA cB cH cdiv co cmul co cA cH cdiv co cB
      cmul co wph cA cB cH wph cA ppafquot.r1 recnd wph cB ppafquot.r2 recnd
      wph cH ppafquot.r3 recnd ppafquot.nz divassd wph cA cH cB wph cA
      ppafquot.r1 recnd wph cH ppafquot.r3 recnd wph cB ppafquot.r2 recnd
      ppafquot.nz div32d eqtr4d $.
$}

${
  ppafsolve.r1 $e |- ( ph -> A e. RR ) $.
  ppafsolve.r2 $e |- ( ph -> B e. RR ) $.
  ppafsolve.r3 $e |- ( ph -> H e. RR ) $.
  ppafsolve.r4 $e |- ( ph -> X e. RR ) $.
  ppafsolve.r5 $e |- ( ph -> Y e. RR ) $.
  ppafsolve.r6 $e |- ( ph -> Z e. RR ) $.
  ppafsolve.nz $e |- ( ph -> H =/= 0 ) $.
  ppafsolve.val $e |- ( ph -> ( A x. Y ) = ( ( B x. X ) + ( H x. Z ) ) ) $.
$( Normalize the two coefficients in a linear relation. $)
  ppafsolve $p |- ( ph -> Z = ( ( ( A / H ) x. Y ) - ( ( B / H ) x. X ) ) )
    $=
    wph cZ cA cY cmul co cH cdiv co cB cX cmul co cH cdiv co cmin co cA cH
      cdiv co cY cmul co cB cH cdiv co cX cmul co cmin co wph cA cY cmul co
      cB cX cmul co cH cZ wph cA cY ppafsolve.r1 ppafsolve.r5 remulcld wph cB
      cX ppafsolve.r2 ppafsolve.r4 remulcld ppafsolve.r3 ppafsolve.r6
      ppafsolve.nz wph cA cY cmul co cB cX cmul co cH cZ cmul co caddc co
      ppafsolve.val eqcomd ppiso wph cA cY cmul co cH cdiv co cA cH cdiv co
      cY cmul co cB cX cmul co cH cdiv co cB cH cdiv co cX cmul co cmin wph
      cA cY cH ppafsolve.r1 ppafsolve.r5 ppafsolve.r3 ppafsolve.nz ppafquot
      wph cB cX cH ppafsolve.r2 ppafsolve.r4 ppafsolve.r3 ppafsolve.nz
      ppafquot oveq12d eqtrd $.
$}

${
  ppafcancel.r1 $e |- ( ph -> A e. RR ) $.
  ppafcancel.r2 $e |- ( ph -> B e. RR ) $.
  ppafcancel.r3 $e |- ( ph -> H e. RR ) $.
  ppafcancel.r4 $e |- ( ph -> K e. RR ) $.
  ppafcancel.r5 $e |- ( ph -> X e. RR ) $.
  ppafcancel.r6 $e |- ( ph -> Y e. RR ) $.
  ppafcancel.r7 $e |- ( ph -> Z e. RR ) $.
  ppafcancel.r8 $e |- ( ph -> S e. RR ) $.
  ppafcancel.r9 $e |- ( ph -> T e. RR ) $.
  ppafcancel.nz $e |- ( ph -> K =/= 0 ) $.
  ppafcancel.val $e |- ( ph -> ( ( A x. Y ) x. K ) = ( ( S x. ( ( B x. X ) x.
    K ) ) + ( T x. ( ( H x. Z ) x. K ) ) ) ) $.
$( Cancel the common height and regroup the lifted terms. $)
  ppafcancel $p |- ( ph -> ( A x. Y ) = ( ( ( S x. B ) x. X ) + ( ( T x. H )
    x. Z ) ) ) $=
    wph cA cY cmul co cS cB cX cmul co cmul co cT cH cZ cmul co cmul co caddc
      co cS cB cmul co cX cmul co cT cH cmul co cZ cmul co caddc co wph cA cY
      cmul co cK cmul co cS cB cX cmul co cmul co cT cH cZ cmul co cmul co
      caddc co cK cmul co wceq cA cY cmul co cS cB cX cmul co cmul co cT cH
      cZ cmul co cmul co caddc co wceq wph cA cY cmul co cK cmul co cS cB cX
      cmul co cK cmul co cmul co cT cH cZ cmul co cK cmul co cmul co caddc co
      cS cB cX cmul co cmul co cT cH cZ cmul co cmul co caddc co cK cmul co
      ppafcancel.val wph cB cX cmul co cH cZ cmul co cK cS cT wph cB cX
      ppafcancel.r2 ppafcancel.r5 remulcld wph cH cZ ppafcancel.r3
      ppafcancel.r7 remulcld ppafcancel.r4 ppafcancel.r8 ppafcancel.r9
      ppcvxmul eqtr4d wph cA cY cmul co cS cB cX cmul co cmul co cT cH cZ
      cmul co cmul co caddc co cK wph cA cY cmul co wph cA cY ppafcancel.r1
      ppafcancel.r6 remulcld recnd wph cS cB cX cmul co cmul co cT cH cZ cmul
      co cmul co caddc co wph cS cB cX cmul co cmul co cT cH cZ cmul co cmul
      co wph cS cB cX cmul co ppafcancel.r8 wph cB cX ppafcancel.r2
      ppafcancel.r5 remulcld remulcld wph cT cH cZ cmul co ppafcancel.r9 wph
      cH cZ ppafcancel.r3 ppafcancel.r7 remulcld remulcld readdcld recnd wph
      cK ppafcancel.r4 recnd ppafcancel.nz mulcan2d mpbid wph cS cB cmul co
      cX cmul co cS cB cX cmul co cmul co cT cH cmul co cZ cmul co cT cH cZ
      cmul co cmul co caddc wph cS cB cX wph cS ppafcancel.r8 recnd wph cB
      ppafcancel.r2 recnd wph cX ppafcancel.r5 recnd mulassd wph cT cH cZ wph
      cT ppafcancel.r9 recnd wph cH ppafcancel.r3 recnd wph cZ ppafcancel.r7
      recnd mulassd oveq12d eqtr4d $.
$}
