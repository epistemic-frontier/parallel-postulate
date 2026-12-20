${
  ppoveqtr.1 $e |- ( ph -> A = ( B D C ) ) $.
  ppoveqtr.2 $e |- ( ph -> B = P ) $.
  ppoveqtr.3 $e |- ( ph -> C = Q ) $.
  $( Substitute both arguments on the right of an operation identity. $)
  ppoveqtr $p |- ( ph -> A = ( P D Q ) ) $=
    wph cA cB cC cD co cP cQ cD co ppoveqtr.1 wph cB cP cC cQ cD ppoveqtr.2
      ppoveqtr.3 oveq12d eqtrd $.
$}

${
  ppliftgram.1 $e |- ( ph -> F e. RR ) $.
  ppliftgram.2 $e |- ( ph -> G e. RR ) $.
  ppliftgram.3 $e |- ( ph -> H e. RR ) $.
  ppliftgram.4 $e |- ( ph -> 0 < F ) $.
  ppliftgram.5 $e |- ( ph -> 0 < G ) $.
  ppliftgram.6 $e |- ( ph -> 0 < H ) $.
$( Remove the square from the Lorentz numerator on the positive sheet. $)
  ppliftgram $p |- ( ph -> ( sqrt ` ( ( H ^ 2 ) / ( F x. G ) ) ) = ( H / ( (
    sqrt ` F ) x. ( sqrt ` G ) ) ) ) $=
    wph cH c2 cexp co cF cG cmul co cdiv co csqrt cfv cH c2 cexp co csqrt cfv
      cF cG cmul co csqrt cfv cdiv cH cF csqrt cfv cG csqrt cfv cmul co wph cH
      c2 cexp co cF cG cmul co wph cH ppliftgram.3 resqcld wph cH ppliftgram.3
      sqge0d wph cF cG cmul co wph cF cG ppliftgram.1 ppliftgram.2 remulcld
      wph cF cG ppliftgram.1 ppliftgram.2 ppliftgram.4 ppliftgram.5 mulgt0d
      elrpd sqrtdivd wph cH ppliftgram.3 wph cc0 cH cc0 cr wcel wph 0re a1i
      ppliftgram.3 ppliftgram.6 ltled sqrtsqd wph cF cG ppliftgram.1 wph cc0
      cF cc0 cr wcel wph 0re a1i ppliftgram.1 ppliftgram.4 ltled ppliftgram.2
      wph cc0 cG cc0 cr wcel wph 0re a1i ppliftgram.2 ppliftgram.5 ltled
      sqrtmuld ppoveqtr $.
$}

${
  $d u v $.
  $d u A $.
  $d v A $.
  pplift.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  pplift.a $e |- ( ph -> A e. P ) $.
  pplifthre $p |- ( ph -> ( sqrt ` ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) + (
    ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) e. RR ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co wph vv vu cA cP pplift.p pplift.a ppdisknd wph cc0 c9
      cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cmin co cc0 cr wcel wph 0re a1i wph vv vu cA cP pplift.p pplift.a
      ppdisknd wph vv vu cA cP pplift.p pplift.a ppdisknposd ltled resqrtcld
      $.
  pplifthpos $p |- ( ph -> 0 < ( sqrt ` ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A )
    ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA
      c2nd cfv cmul co caddc co cmin co wph vv vu cA cP pplift.p pplift.a
      ppdisknd wph vv vu cA cP pplift.p pplift.a ppdisknposd elrpd sqrtgt0d
      $.
  pplifths $p |- ( ph -> ( ( sqrt ` ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) +
    ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) ^ 2 ) = ( 9 - ( ( ( 1st ` A ) x. (
    1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co cr wcel cc0 c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co cle wbr c9 cA c1st cfv cA c1st
      cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv
      c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv
      cmul co caddc co cmin co wceq wph vv vu cA cP pplift.p pplift.a
      ppdisknd wph cc0 c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
      cfv cmul co caddc co cmin co cc0 cr wcel wph 0re a1i wph vv vu cA cP
      pplift.p pplift.a ppdisknd wph vv vu cA cP pplift.p pplift.a
      ppdisknposd ltled c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA
      c2nd cfv cmul co caddc co cmin co resqrtth syl2anc $.
  pplifthmul $p |- ( ph -> ( ( sqrt ` ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) )
    + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) x. ( sqrt ` ( 9 - ( ( ( 1st ` A )
    x. ( 1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) ) = ( 9 - ( ( (
    1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co csqrt cfv c2 cexp co c9 cA c1st cfv cA c1st cfv cmul
      co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cA
      c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co wph c9 cA c1st cfv cA c1st cfv
      cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv wph
      c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co csqrt cfv wph vv vu cA cP pplift.p pplift.a pplifthre
      recnd sqvald wph vv vu cA cP pplift.p pplift.a pplifths eqtr3d $.
$}

${
  $d u v $.
  $d u A $.
  $d v A $.
  $d i j $.
  $d i P $.
  $d j P $.
  $d i A $.
  $d j A $.
  pplift.dp $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  pplift.dd $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  pplift.da $e |- ( ph -> A e. P ) $.
  ppliftd1 $p |- ( ph -> ( A D A ) = 1 ) $=
    wph cA cA cD co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
      cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul
      co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cA c1st cfv cA
      c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co cmul
      co cdiv co c1 wph vv vu cA cA cD cP vi vj pplift.dp pplift.dd pplift.da
      pplift.da ppdiskdval wph vv vu cA cP pplift.dp pplift.da ppdiskdiag
      eqtrd $.
  ppliftm1 $p |- ( ph -> ( sqrt ` ( A D A ) ) = 1 ) $=
    wph cA cA cD co csqrt cfv c1 csqrt cfv c1 wph cA cA cD co c1 csqrt wph vv
      vu cA cD cP vi vj pplift.dp pplift.dd pplift.da ppliftd1 fveq2d c1
      csqrt cfv c1 wceq wph sqrt1 a1i eqtrd $.
${
  $d u B $.
  $d v B $.
  $d i B $.
  $d j B $.
  pplift.db $e |- ( ph -> B e. P ) $.
  ppliftdge0 $p |- ( ph -> 0 <_ ( A D B ) ) $=
    wph cc0 c1 cA cB cD co cc0 cr wcel wph 0re a1i c1 cr wcel wph 1re a1i wph
      vv vu cA cB cD cP vi vj pplift.dp pplift.dd pplift.da pplift.db
      ppdiskdre cc0 c1 cle wbr wph 0le1 a1i wph vv vu cA cB cD cP vi vj
      pplift.dp pplift.dd pplift.da pplift.db ppdiskdge letrd $.
  ppliftmre $p |- ( ph -> ( sqrt ` ( A D B ) ) e. RR ) $=
    wph cA cB cD co wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd pplift.da
      pplift.db ppdiskdre wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd
      pplift.da pplift.db ppliftdge0 resqrtcld $.
$( The square of the normalized pairing is the distance component. $)
  ppliftms $p |- ( ph -> ( ( sqrt ` ( A D B ) ) ^ 2 ) = ( A D B ) ) $=
    wph cA cB cD co cr wcel cc0 cA cB cD co cle wbr cA cB cD co csqrt cfv c2
      cexp co cA cB cD co wceq wph vv vu cA cB cD cP vi vj pplift.dp
      pplift.dd pplift.da pplift.db ppdiskdre wph vv vu cA cB cD cP vi vj
      pplift.dp pplift.dd pplift.da pplift.db ppliftdge0 cA cB cD co resqrtth
      syl2anc $.
  ppliftmge $p |- ( ph -> 1 <_ ( sqrt ` ( A D B ) ) ) $=
    wph c1 csqrt cfv c1 cA cB cD co csqrt cfv cle c1 csqrt cfv c1 wceq wph
      sqrt1 a1i wph c1 cA cB cD co cle wbr c1 csqrt cfv cA cB cD co csqrt cfv
      cle wbr wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd pplift.da
      pplift.db ppdiskdge wph c1 cA cB cD co c1 cr wcel wph 1re a1i cc0 c1
      cle wbr wph 0le1 a1i wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd
      pplift.da pplift.db ppdiskdre wph vv vu cA cB cD cP vi vj pplift.dp
      pplift.dd pplift.da pplift.db ppliftdge0 sqrtled mpbid eqbrtrrd $.
$( The square root of the distance is the normalized Lorentz pairing. $)
  ppliftquot $p |- ( ph -> ( sqrt ` ( A D B ) ) = ( ( 9 - ( ( ( 1st ` A ) x.
    ( 1st ` B ) ) + ( ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) / ( ( sqrt ` ( 9 - ( (
    ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) x. (
    sqrt ` ( 9 - ( ( ( 1st ` B ) x. ( 1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd `
    B ) ) ) ) ) ) ) ) $=
    wph cA cB cD co csqrt cfv c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv
      cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st
      cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st
      cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin
      co cmul co cdiv co csqrt cfv c9 cA c1st cfv cB c1st cfv cmul co cA c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co c9 cA c1st cfv cA c1st cfv
      cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9
      cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc
      co cmin co csqrt cfv cmul co cdiv co wph cA cB cD co c9 cA c1st cfv cB
      c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2
      cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul
      co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co cmul co cdiv co csqrt wph vv vu cA cB
      cD cP vi vj pplift.dp pplift.dd pplift.da pplift.db ppdiskdval fveq2d
      wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd
      cfv cmul co caddc co cmin co c9 cA c1st cfv cB c1st cfv cmul co cA c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co wph vv vu cA cP pplift.dp
      pplift.da ppdisknd wph vv vu cB cP pplift.dp pplift.db ppdisknd wph vv
      vu cA cB cP pplift.dp pplift.da pplift.db ppdisknred wph vv vu cA cP
      pplift.dp pplift.da ppdisknposd wph vv vu cB cP pplift.dp pplift.db
      ppdisknposd wph vv vu cA cB cP pplift.dp pplift.da pplift.db
      ppdiskmixpos ppliftgram eqtrd $.
  ppliftmcom $p |- ( ph -> ( sqrt ` ( A D B ) ) = ( sqrt ` ( B D A ) ) ) $=
    wph c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
      cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul
      co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cdiv co c9 cB c1st cfv cA c1st cfv cmul co cB c2nd cfv cA c2nd cfv cmul
      co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cA c1st cfv cA c1st cfv
      cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv cmul
      co cdiv co cA cB cD co csqrt cfv cB cA cD co csqrt cfv wph c9 cA c1st
      cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin
      co c9 cB c1st cfv cA c1st cfv cmul co cB c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
      cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul
      co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co csqrt cfv c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv wph cA
      cB wph cP cr cr cxp cA vu vv cP pplift.dp ppdiskss pplift.da sselid wph
      cP cr cr cxp cB vu vv cP pplift.dp ppdiskss pplift.db sselid ppmnormcom
      wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul co cB c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co csqrt cfv wph c9 cA c1st cfv
      cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co
      csqrt cfv wph vv vu cA cP pplift.dp pplift.da pplifthre recnd wph c9 cB
      c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co
      cmin co csqrt cfv wph vv vu cB cP pplift.dp pplift.db pplifthre recnd
      mulcomd oveq12d wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd
      pplift.da pplift.db ppliftquot wph vv vu cB cA cD cP vi vj pplift.dp
      pplift.dd pplift.db pplift.da ppliftquot 3eqtr4d $.
$( Recover the unnormalized pairing by the two positive radial factors. $)
  ppliftpair $p |- ( ph -> ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd `
    A ) x. ( 2nd ` B ) ) ) ) = ( ( ( sqrt ` ( 9 - ( ( ( 1st ` A ) x. ( 1st `
    A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) x. ( sqrt ` ( A D B ) ) ) x.
    ( sqrt ` ( 9 - ( ( ( 1st ` B ) x. ( 1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd
    ` B ) ) ) ) ) ) ) $=
    wph c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
      cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul
      co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cA cB cD co csqrt cfv cmul co c9 cA c1st cfv cA c1st cfv cmul co cA
      c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv cA cB cD co
      csqrt cfv cmul co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co wph c9 cA c1st cfv
      cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c9
      cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co cdiv co cA cB cD co
      csqrt cfv wceq c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd
      cfv cmul co caddc co cmin co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st cfv cB
      c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co csqrt
      cfv cmul co cA cB cD co csqrt cfv cmul co wceq wph cA cB cD co csqrt
      cfv c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
      cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul
      co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co
      cdiv co wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd pplift.da
      pplift.db ppliftquot eqcomd wph c9 cA c1st cfv cB c1st cfv cmul co cA
      c2nd cfv cB c2nd cfv cmul co caddc co cmin co cA cB cD co csqrt cfv c9
      cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cmin co csqrt cfv c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co csqrt cfv cmul co wph c9 cA c1st cfv
      cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co
      wph vv vu cA cB cP pplift.dp pplift.da pplift.db ppdisknred recnd wph
      cA cB cD co csqrt cfv wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd
      pplift.da pplift.db ppliftmre recnd wph c9 cA c1st cfv cA c1st cfv cmul
      co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cB
      c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co
      cmin co csqrt cfv cmul co wph c9 cA c1st cfv cA c1st cfv cmul co cA
      c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st cfv
      cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co
      csqrt cfv wph vv vu cA cP pplift.dp pplift.da pplifthre wph vv vu cB cP
      pplift.dp pplift.db pplifthre remulcld recnd wph c9 cA c1st cfv cA c1st
      cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv
      c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co csqrt cfv cmul co wph c9 cA c1st cfv cA c1st cfv cmul
      co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cB
      c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co
      cmin co csqrt cfv wph vv vu cA cP pplift.dp pplift.da pplifthre wph vv
      vu cB cP pplift.dp pplift.db pplifthre wph vv vu cA cP pplift.dp
      pplift.da pplifthpos wph vv vu cB cP pplift.dp pplift.db pplifthpos
      mulgt0d gt0ne0d divmul2d mpbid wph c9 cA c1st cfv cA c1st cfv cmul co
      cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cB c1st
      cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin
      co csqrt cfv cA cB cD co csqrt cfv wph c9 cA c1st cfv cA c1st cfv cmul
      co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co csqrt cfv wph vv vu
      cA cP pplift.dp pplift.da pplifthre recnd wph c9 cB c1st cfv cB c1st
      cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co csqrt cfv
      wph vv vu cB cP pplift.dp pplift.db pplifthre recnd wph cA cB cD co
      csqrt cfv wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd pplift.da
      pplift.db ppliftmre recnd mul32d eqtrd $.
  pplift.ne $e |- ( ph -> A =/= B ) $.
  ppliftmgt $p |- ( ph -> 1 < ( sqrt ` ( A D B ) ) ) $=
    wph c1 csqrt cfv c1 cA cB cD co csqrt cfv clt c1 csqrt cfv c1 wceq wph
      sqrt1 a1i wph c1 cA cB cD co clt wbr c1 csqrt cfv cA cB cD co csqrt cfv
      clt wbr wph vv vu cA cB cD cP vi vj pplift.dp pplift.dd pplift.da
      pplift.db pplift.ne ppdiskdgt wph c1 cA cB cD co c1 cr wcel wph 1re a1i
      cc0 c1 cle wbr wph 0le1 a1i wph vv vu cA cB cD cP vi vj pplift.dp
      pplift.dd pplift.da pplift.db ppdiskdre wph vv vu cA cB cD cP vi vj
      pplift.dp pplift.dd pplift.da pplift.db ppliftdge0 sqrtltd mpbid
      eqbrtrrd $.
$}

$}
