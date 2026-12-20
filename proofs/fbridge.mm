$( Real coordinate projections give a function on the index set of the Euclidean plane. $)
  ppfcode $p |- ( ( ( 1st ` A ) e. RR /\ ( 2nd ` A ) e. RR ) -> { <. 1 , (
    1st ` A ) >. , <. 2 , ( 2nd ` A ) >. } e. ( EE ` 2 ) ) $=
    cA c1st cfv cr wcel cA c2nd cfv cr wcel wa c1 c2 cfz co cr c1 cA c1st cfv
      cop c2 cA c2nd cfv cop cpr wf c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr
      c2 cee cfv wcel cA c1st cfv cr wcel cA c2nd cfv cr wcel wa cA c1st cfv
      cA c2nd cfv cpr cr wss c1 c2 cfz co cr c1 cA c1st cfv cop c2 cA c2nd
      cfv cop cpr wf cA c1st cfv cA c2nd cfv cr cA c1st fvex cA c2nd fvex
      prss c1 c2 cfz co cA c1st cfv cA c2nd cfv cpr c1 cA c1st cfv cop c2 cA
      c2nd cfv cop cpr wf cA c1st cfv cA c2nd cfv cpr cr wss c1 c2 cfz co cr
      c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr wf c1 c2 cfz co cA c1st cfv
      cA c2nd cfv cpr c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr wf c1 c2 cpr
      cA c1st cfv cA c2nd cfv cpr c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr
      wf c1 c2 wne c1 c2 cpr cA c1st cfv cA c2nd cfv cpr c1 cA c1st cfv cop
      c2 cA c2nd cfv cop cpr wf 1ne2 c1 c2 cA c1st cfv cA c2nd cfv 1ex 2ex cA
      c1st fvex cA c2nd fvex fpr ax-mp c1 c2 cfz co c1 c2 cpr cA c1st cfv cA
      c2nd cfv cpr c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr fz12pr feq2i
      mpbir c1 c2 cfz co cA c1st cfv cA c2nd cfv cpr cr c1 cA c1st cfv cop c2
      cA c2nd cfv cop cpr fss mpan sylbi c2 cn wcel c1 cA c1st cfv cop c2 cA
      c2nd cfv cop cpr c2 cee cfv wcel c1 c2 cfz co cr c1 cA c1st cfv cop c2
      cA c2nd cfv cop cpr wf wb 2nn c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr
      c2 elee ax-mp sylibr $.
  ppfcode1 $p |- ( { <. 1 , ( 1st ` A ) >. , <. 2 , ( 2nd ` A ) >. } ` 1 ) =
    ( 1st ` A ) $=
    cA c1st cfv cvv wcel c1 c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr cfv cA
      c1st cfv wceq cA c1st fvex cA c1st cfv cA c2nd cfv cvv ppfv1prop ax-mp $.
  ppfcode2 $p |- ( { <. 1 , ( 1st ` A ) >. , <. 2 , ( 2nd ` A ) >. } ` 2 ) =
    ( 2nd ` A ) $=
    cA c2nd cfv cvv wcel c2 c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr cfv cA
      c2nd cfv wceq cA c2nd fvex cA c1st cfv cA c2nd cfv cvv ppfv2prop ax-mp $.
${
  $d w P $.
  $d w A $.
  ppfval.f $e |- F = ( w e. P |-> { <. 1 , ( 1st ` w ) >. , <. 2 , ( 2nd ` w
    ) >. } ) $.
  ppfval.a $e |- ( ph -> A e. P ) $.
$( Value of the explicit coordinate map on a point in the disk. $)
  ppfval $p |- ( ph -> ( F ` A ) = { <. 1 , ( 1st ` A ) >. , <. 2 , ( 2nd ` A
    ) >. } ) $=
    wph cA cP wcel cA cF cfv c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr wceq
      ppfval.a vw cA c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 cA
      c1st cfv cop c2 cA c2nd cfv cop cpr cP cF vw cv cA wceq c1 vw cv c1st
      cfv cop c1 cA c1st cfv cop c2 vw cv c2nd cfv cop c2 cA c2nd cfv cop vw
      cv cA wceq vw cv c1st cfv cA c1st cfv c1 vw cv cA c1st fveq2 opeq2d vw
      cv cA wceq vw cv c2nd cfv cA c2nd cfv c2 vw cv cA c2nd fveq2 opeq2d
      preq12d ppfval.f c1 cA c1st cfv cop c2 cA c2nd cfv cop prex fvmpt syl
      $.
  ppfcoord1 $p |- ( ph -> ( ( F ` A ) ` 1 ) = ( 1st ` A ) ) $=
    wph c1 cA cF cfv cfv c1 c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr cfv cA
      c1st cfv wph c1 cA cF cfv c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr wph
      vw cA cP cF ppfval.f ppfval.a ppfval fveq1d cA ppfcode1 eqtrdi $.
  ppfcoord2 $p |- ( ph -> ( ( F ` A ) ` 2 ) = ( 2nd ` A ) ) $=
    wph c2 cA cF cfv cfv c2 c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr cfv cA
      c2nd cfv wph c2 cA cF cfv c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr wph
      vw cA cP cF ppfval.f ppfval.a ppfval fveq1d cA ppfcode2 eqtrdi $.
${
  $d x y $.
  $d x A $.
  $d y A $.
  ppfcl.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y
    ^ 2 ) ) < 9 ) } $.
$( The coordinate map takes values in the standard Euclidean plane. $)
  ppfcl $p |- ( ph -> ( F ` A ) e. ( EE ` 2 ) ) $=
    wph cA cF cfv c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr c2 cee cfv wph vw
      cA cP cF ppfval.f ppfval.a ppfval wph cA c1st cfv cr wcel cA c2nd cfv
      cr wcel c1 cA c1st cfv cop c2 cA c2nd cfv cop cpr c2 cee cfv wcel wph
      vx vy cA cP ppfcl.p ppfval.a ppdisk1red wph vx vy cA cP ppfcl.p
      ppfval.a ppdisk2red cA ppfcode syl2anc eqeltrd $.
$}

$}

${
  $d x y w v $.
  $d w P $.
  $d v P $.
  $d v F $.
  ppf1.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y
    ^ 2 ) ) < 9 ) } $.
  ppf1.f $e |- F = ( w e. P |-> { <. 1 , ( 1st ` w ) >. , <. 2 , ( 2nd ` w )
    >. } ) $.
$( An ordered pair embeds injectively in EE at dimension 2 by listing its two real coordinates. $)
  ppf1 $p |- F : P -1-1-> ( EE ` 2 ) $=
    cP c2 cee cfv cF wf1 c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c2
      cee cfv wcel vw cP wral c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr
      c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq vw cv vv cv wceq
      wi vv cP wral vw cP wral wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop
      cpr c2 cee cfv wcel vw cP wral c1 vw cv c1st cfv cop c2 vw cv c2nd cfv
      cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq vw cv vv
      cv wceq wi vv cP wral vw cP wral c1 vw cv c1st cfv cop c2 vw cv c2nd
      cfv cop cpr c2 cee cfv wcel vw cP vw cv cP wcel vw cv c1st cfv cr wcel
      vw cv c2nd cfv cr wcel c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr
      c2 cee cfv wcel vw cv cP wcel vx vy vw cv cP ppf1.p vw cv cP wcel id
      ppdisk1red vw cv cP wcel vx vy vw cv cP ppf1.p vw cv cP wcel id
      ppdisk2red vw cv ppfcode syl2anc rgen c1 vw cv c1st cfv cop c2 vw cv
      c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq
      vw cv vv cv wceq wi vw vv cP cP vw cv cP wcel vv cv cP wcel wa c1 vw cv
      c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv
      c2nd cfv cop cpr wceq vw cv vv cv wceq vw cv cP wcel vv cv cP wcel wa
      c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop
      c2 vv cv c2nd cfv cop cpr wceq wa vx vy vw cv vv cv cP ppf1.p vw cv cP
      wcel vv cv cP wcel c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1
      vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq simpll vw cv cP wcel
      vv cv cP wcel c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv
      c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq simplr vw cv cP wcel vv cv
      cP wcel wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv
      c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq wa c1 c1 vw cv c1st cfv cop
      c2 vw cv c2nd cfv cop cpr cfv c1 c1 vv cv c1st cfv cop c2 vv cv c2nd
      cfv cop cpr cfv vw cv c1st cfv vv cv c1st cfv vw cv cP wcel vv cv cP
      wcel wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv c1st
      cfv cop c2 vv cv c2nd cfv cop cpr wceq wa c1 c1 vw cv c1st cfv cop c2
      vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr
      vw cv cP wcel vv cv cP wcel wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv
      cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq simpr
      fveq1d c1 c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr cfv vw cv
      c1st cfv wceq vw cv cP wcel vv cv cP wcel wa c1 vw cv c1st cfv cop c2
      vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr
      wceq wa vw cv ppfcode1 a1i c1 c1 vv cv c1st cfv cop c2 vv cv c2nd cfv
      cop cpr cfv vv cv c1st cfv wceq vw cv cP wcel vv cv cP wcel wa c1 vw cv
      c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv
      c2nd cfv cop cpr wceq wa vv cv ppfcode1 a1i 3eqtr3d vw cv cP wcel vv cv
      cP wcel wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv
      c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq wa c2 c1 vw cv c1st cfv cop
      c2 vw cv c2nd cfv cop cpr cfv c2 c1 vv cv c1st cfv cop c2 vv cv c2nd
      cfv cop cpr cfv vw cv c2nd cfv vv cv c2nd cfv vw cv cP wcel vv cv cP
      wcel wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv c1st
      cfv cop c2 vv cv c2nd cfv cop cpr wceq wa c2 c1 vw cv c1st cfv cop c2
      vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr
      vw cv cP wcel vv cv cP wcel wa c1 vw cv c1st cfv cop c2 vw cv c2nd cfv
      cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr wceq simpr
      fveq1d c2 c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr cfv vw cv
      c2nd cfv wceq vw cv cP wcel vv cv cP wcel wa c1 vw cv c1st cfv cop c2
      vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr
      wceq wa vw cv ppfcode2 a1i c2 c1 vv cv c1st cfv cop c2 vv cv c2nd cfv
      cop cpr cfv vv cv c2nd cfv wceq vw cv cP wcel vv cv cP wcel wa c1 vw cv
      c1st cfv cop c2 vw cv c2nd cfv cop cpr c1 vv cv c1st cfv cop c2 vv cv
      c2nd cfv cop cpr wceq wa vv cv ppfcode2 a1i 3eqtr3d ppdiskeqd ex rgen2
      pm3.2i vw vv cP c2 cee cfv c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop
      cpr c1 vv cv c1st cfv cop c2 vv cv c2nd cfv cop cpr cF ppf1.f vw cv vv
      cv wceq c1 vw cv c1st cfv cop c1 vv cv c1st cfv cop c2 vw cv c2nd cfv
      cop c2 vv cv c2nd cfv cop vw cv vv cv wceq vw cv c1st cfv vv cv c1st
      cfv c1 vw cv vv cv c1st fveq2 opeq2d vw cv vv cv wceq vw cv c2nd cfv vv
      cv c2nd cfv c2 vw cv vv cv c2nd fveq2 opeq2d preq12d f1mpt mpbir $.
$}
