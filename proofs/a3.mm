${
  $d u v $.
  $d u A $.
  $d v A $.
  ppma3.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + ( v
    ^ 2 ) ) < 9 ) } $.
  ppma3.a $e |- ( ph -> A e. P ) $.
$( Disk inequality in the multiplication notation of the Lorentz quotient. $)
  ppdiskradmd $p |- ( ph -> ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd ` A )
    x. ( 2nd ` A ) ) ) < 9 ) $=
    wph cA c1st cfv c2 cexp co cA c2nd cfv c2 cexp co caddc co cA c1st cfv cA
      c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co c9 clt wph cA
      c1st cfv c2 cexp co cA c1st cfv cA c1st cfv cmul co cA c2nd cfv c2 cexp
      co cA c2nd cfv cA c2nd cfv cmul co caddc wph cA c1st cfv wph cA c1st
      cfv wph vu vv cA cP ppma3.p ppma3.a ppdisk1red recnd sqvald wph cA c2nd
      cfv wph cA c2nd cfv wph vu vv cA cP ppma3.p ppma3.a ppdisk2red recnd
      sqvald oveq12d wph vu vv cA cP ppma3.p ppma3.a ppdiskrad2d eqbrtrrd $.
  ppdisknd $p |- ( ph -> ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd ` A
    ) x. ( 2nd ` A ) ) ) ) e. RR ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co c9 cr wcel wph 9re a1i wph cA c1st cfv cA c1st cfv cmul co cA
      c2nd cfv cA c2nd cfv cmul co wph cA c1st cfv cA c1st cfv wph vu vv cA
      cP ppma3.p ppma3.a ppdisk1red wph vu vv cA cP ppma3.p ppma3.a
      ppdisk1red remulcld wph cA c2nd cfv cA c2nd cfv wph vu vv cA cP ppma3.p
      ppma3.a ppdisk2red wph vu vv cA cP ppma3.p ppma3.a ppdisk2red remulcld
      readdcld resubcld $.
$( The diagonal Gram factor is strictly positive. $)
  ppdisknposd $p |- ( ph -> 0 < ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( (
    2nd ` A ) x. ( 2nd ` A ) ) ) ) ) $=
    wph cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co c9 clt wbr cc0 c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA
      c2nd cfv cmul co caddc co cmin co clt wbr wph vv vu cA cP ppma3.p
      ppma3.a ppdiskradmd wph cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA
      c2nd cfv cmul co caddc co c9 wph cA c1st cfv cA c1st cfv cmul co cA
      c2nd cfv cA c2nd cfv cmul co wph cA c1st cfv cA c1st cfv wph vu vv cA
      cP ppma3.p ppma3.a ppdisk1red wph vu vv cA cP ppma3.p ppma3.a
      ppdisk1red remulcld wph cA c2nd cfv cA c2nd cfv wph vu vv cA cP ppma3.p
      ppma3.a ppdisk2red wph vu vv cA cP ppma3.p ppma3.a ppdisk2red remulcld
      readdcld c9 cr wcel wph 9re a1i posdifd mpbid $.
  ppdiskdiag $p |- ( ph -> ( ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( (
    2nd ` A ) x. ( 2nd ` A ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` A ) x. ( 1st `
    A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. ( 9 - ( ( ( 1st ` A ) x. (
    1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) ) ) = 1 ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co wph vv vu cA cP ppma3.p ppma3.a ppdisknd wph vv vu cA
      cP ppma3.p ppma3.a ppdisknposd ppgramdiag $.
${
  $d u B $.
  $d v B $.
  ppma3.b $e |- ( ph -> B e. P ) $.
  ppdiskdotred $p |- ( ph -> ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd ` A )
    x. ( 2nd ` B ) ) ) e. RR ) $=
    wph cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co wph
      cA c1st cfv cB c1st cfv wph vu vv cA cP ppma3.p ppma3.a ppdisk1red wph
      vu vv cB cP ppma3.p ppma3.b ppdisk1red remulcld wph cA c2nd cfv cB c2nd
      cfv wph vu vv cA cP ppma3.p ppma3.a ppdisk2red wph vu vv cB cP ppma3.p
      ppma3.b ppdisk2red remulcld readdcld $.
  ppdisknred $p |- ( ph -> ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd `
    A ) x. ( 2nd ` B ) ) ) ) e. RR ) $=
    wph c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co c9 cr wcel wph 9re a1i wph cA c1st cfv cB c1st cfv cmul co cA
      c2nd cfv cB c2nd cfv cmul co wph cA c1st cfv cB c1st cfv wph vu vv cA
      cP ppma3.p ppma3.a ppdisk1red wph vu vv cB cP ppma3.p ppma3.b
      ppdisk1red remulcld wph cA c2nd cfv cB c2nd cfv wph vu vv cA cP ppma3.p
      ppma3.a ppdisk2red wph vu vv cB cP ppma3.p ppma3.b ppdisk2red remulcld
      readdcld resubcld $.
${
  ppma3.e $e |- ( ph -> ( ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd
    ` A ) x. ( 2nd ` B ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A )
    ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. ( 9 - ( ( ( 1st ` B ) x. ( 1st
    ` B ) ) + ( ( 2nd ` B ) x. ( 2nd ` B ) ) ) ) ) ) = 1 ) $.
$( A quotient of one implies the reverse polarization inequality. $)
  ppdiskreverse $p |- ( ph -> ( ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd `
    A ) x. ( 2nd ` A ) ) ) + ( ( ( 1st ` B ) x. ( 1st ` B ) ) + ( ( 2nd ` B )
    x. ( 2nd ` B ) ) ) ) <_ ( ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd ` A
    ) x. ( 2nd ` B ) ) ) + ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd ` A )
    x. ( 2nd ` B ) ) ) ) ) $=
    wph cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co
      caddc co cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul
      co caddc co wph cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv
      cmul co wph cA c1st cfv cA c1st cfv wph vu vv cA cP ppma3.p ppma3.a
      ppdisk1red wph vu vv cA cP ppma3.p ppma3.a ppdisk1red remulcld wph cA
      c2nd cfv cA c2nd cfv wph vu vv cA cP ppma3.p ppma3.a ppdisk2red wph vu
      vv cA cP ppma3.p ppma3.a ppdisk2red remulcld readdcld wph cB c1st cfv
      cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co wph cB c1st cfv cB
      c1st cfv wph vu vv cB cP ppma3.p ppma3.b ppdisk1red wph vu vv cB cP
      ppma3.p ppma3.b ppdisk1red remulcld wph cB c2nd cfv cB c2nd cfv wph vu
      vv cB cP ppma3.p ppma3.b ppdisk2red wph vu vv cB cP ppma3.p ppma3.b
      ppdisk2red remulcld readdcld wph cA c1st cfv cB c1st cfv cmul co cA
      c2nd cfv cB c2nd cfv cmul co wph cA c1st cfv cB c1st cfv wph vu vv cA
      cP ppma3.p ppma3.a ppdisk1red wph vu vv cB cP ppma3.p ppma3.b
      ppdisk1red remulcld wph cA c2nd cfv cB c2nd cfv wph vu vv cA cP ppma3.p
      ppma3.a ppdisk2red wph vu vv cB cP ppma3.p ppma3.b ppdisk2red remulcld
      readdcld wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv
      cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv
      cB c2nd cfv cmul co caddc co cmin co c9 cA c1st cfv cB c1st cfv cmul co
      cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co wph vv vu cA cP
      ppma3.p ppma3.a ppdisknd wph vv vu cB cP ppma3.p ppma3.b ppdisknd wph
      vv vu cA cB cP ppma3.p ppma3.a ppma3.b ppdisknred wph vv vu cA cP
      ppma3.p ppma3.a ppdisknposd wph vv vu cB cP ppma3.p ppma3.b ppdisknposd
      ppma3.e ppgramle ppdiskdual $.
$( The quotient separates coincident from distinct points. $)
  ppdisksame $p |- ( ph -> A = B ) $=
    wph vu vv cA cB cP ppma3.p ppma3.a ppma3.b wph cA c1st cfv cA c2nd cfv cB
      c1st cfv cB c2nd cfv wph vu vv cA cP ppma3.p ppma3.a ppdisk1red wph vu
      vv cA cP ppma3.p ppma3.a ppdisk2red wph vu vv cB cP ppma3.p ppma3.b
      ppdisk1red wph vu vv cB cP ppma3.p ppma3.b ppdisk2red wph vv vu cA cB
      cP ppma3.p ppma3.a ppma3.b ppma3.e ppdiskreverse ppdiskpol1 wph cA c1st
      cfv cA c2nd cfv cB c1st cfv cB c2nd cfv wph vu vv cA cP ppma3.p ppma3.a
      ppdisk1red wph vu vv cA cP ppma3.p ppma3.a ppdisk2red wph vu vv cB cP
      ppma3.p ppma3.b ppdisk1red wph vu vv cB cP ppma3.p ppma3.b ppdisk2red
      wph vv vu cA cB cP ppma3.p ppma3.a ppma3.b ppma3.e ppdiskreverse
      ppdiskpol2 ppdiskeqd $.
$}

$}

$}

${
  $d u v $.
  $d i j $.
  $d i P $.
  $d j P $.
  $d i A $.
  $d j A $.
  $d i B $.
  $d j B $.
  $d u A $.
  $d v A $.
  $d u B $.
  $d v B $.
  ppma3.P $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + ( v
    ^ 2 ) ) < 9 ) } $.
  ppma3.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
    ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st `
    i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
    1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
  ppma3.A $e |- ( ph -> A e. P ) $.
  ppma3.B $e |- ( ph -> B e. P ) $.
  ppdiskdval $p |- ( ph -> ( A D B ) = ( ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B
    ) ) + ( ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` A )
    x. ( 1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. ( 9 - ( ( ( 1st
    ` B ) x. ( 1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd ` B ) ) ) ) ) ) ) $=
    wph cA cP wcel cB cP wcel cA cB cD co c9 cA c1st cfv cB c1st cfv cmul co
      cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st
      cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin
      co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co cmul co cdiv co wceq ppma3.A ppma3.B cA cB cD cP vi vj
      ppma3.d ppmdval syl2anc $.
${
  $d u C $.
  $d v C $.
  $d i C $.
  $d j C $.
  ppma3.C $e |- ( ph -> C e. P ) $.
  ppma3.eq $e |- ( ph -> ( A D B ) = ( C D C ) ) $.
  ppdiska3d $p |- ( ph -> A = B ) $=
    wph vv vu cA cB cP ppma3.P ppma3.A ppma3.B wph cA cB cD co c9 cA c1st cfv
      cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2
      cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul
      co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co cmul co cdiv co c1 wph vv vu cA cB cD
      cP vi vj ppma3.P ppma3.d ppma3.A ppma3.B ppdiskdval wph cA cB cD co cC
      cC cD co c1 ppma3.eq wph cC cC cD co c9 cC c1st cfv cC c1st cfv cmul co
      cC c2nd cfv cC c2nd cfv cmul co caddc co cmin co c2 cexp co c9 cC c1st
      cfv cC c1st cfv cmul co cC c2nd cfv cC c2nd cfv cmul co caddc co cmin
      co c9 cC c1st cfv cC c1st cfv cmul co cC c2nd cfv cC c2nd cfv cmul co
      caddc co cmin co cmul co cdiv co c1 wph vv vu cC cC cD cP vi vj ppma3.P
      ppma3.d ppma3.C ppma3.C ppdiskdval wph vv vu cC cP ppma3.P ppma3.C
      ppdiskdiag eqtrd eqtrd eqtr3d ppdisksame $.
$}

$}

${
  $d u v $.
  $d i j $.
  $d i P $.
  $d j P $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d x y z $.
  $d x P $.
  $d y P $.
  $d z P $.
  ppma3.pw $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppma3.dw $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
    ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st `
    i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
    1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
$( A3 for the scaled Klein disk with the squared Lorentz quotient. $)
  ppma3 $p |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x = y
    ) $=
    vx cv vy cv cD co vz cv vz cv cD co wceq vx cv vy cv wceq wi vx vy vz cP
      cP cP vx cv cP wcel vy cv cP wcel vz cv cP wcel w3a vx cv vy cv cD co
      vz cv vz cv cD co wceq vx cv vy cv wceq vx cv cP wcel vy cv cP wcel vz
      cv cP wcel w3a vx cv vy cv cD co vz cv vz cv cD co wceq wa vv vu vx cv
      vy cv vz cv cD cP vi vj ppma3.pw ppma3.dw vx cv cP wcel vy cv cP wcel
      vz cv cP wcel w3a vx cv cP wcel vx cv vy cv cD co vz cv vz cv cD co
      wceq vx cv cP wcel vy cv cP wcel vz cv cP wcel simp1 adantr vx cv cP
      wcel vy cv cP wcel vz cv cP wcel w3a vy cv cP wcel vx cv vy cv cD co vz
      cv vz cv cD co wceq vx cv cP wcel vy cv cP wcel vz cv cP wcel simp2
      adantr vx cv cP wcel vy cv cP wcel vz cv cP wcel w3a vz cv cP wcel vx
      cv vy cv cD co vz cv vz cv cD co wceq vx cv cP wcel vy cv cP wcel vz cv
      cP wcel simp3 adantr vx cv cP wcel vy cv cP wcel vz cv cP wcel w3a vx
      cv vy cv cD co vz cv vz cv cD co wceq simpr ppdiska3d ex rgen3 $.
$}
