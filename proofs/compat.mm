${
  ppf1fd.1 $e |- ( ph -> F : A -1-1-> B ) $.
  $( Deduction form of ~ f1f .  Main-library proof of the mathbox theorem
    f1fd.  (Original mathbox credit to BTernaryTau, 5-Dec-2026.) $)
  ppf1fd $p |- ( ph -> F : A --> B ) $=
    wph cA cB cF wf1 cA cB cF wf ppf1fd.1 cA cB cF f1f syl $.
$}

${
  $( Read coordinate 1 of a two-entry function.  Main-library proof of the
    mathbox theorem fv1prop.  (Original mathbox credit to Alexander van der Vekens,
    4-Feb-2023.) $)
  ppfv1prop $p |- ( A e. V -> ( { <. 1 , A >. , <. 2 , B >. } ` 1 ) = A ) $=
    c1 cvv wcel cA cV wcel c1 c2 wne c1 c1 cA cop c2 cB cop cpr cfv cA wceq
      1ex 1ne2 c1 c2 cA cB cvv cV fvpr1g mp3an13 $.
$}

${
  $( Read coordinate 2 of a two-entry function.  Main-library proof of the
    mathbox theorem fv2prop.  (Original mathbox credit to Alexander van der Vekens,
    4-Feb-2023.) $)
  ppfv2prop $p |- ( B e. V -> ( { <. 1 , A >. , <. 2 , B >. } ` 2 ) = B ) $=
    c2 cvv wcel cB cV wcel c1 c2 wne c2 c1 cA cop c2 cB cop cpr cfv cB wceq
      2ex 1ne2 c1 c2 cA cB cvv cV fvpr2g mp3an13 $.
$}

${
  ppmax1d.1 $e |- ( ph -> A e. RR ) $.
  ppmax1d.2 $e |- ( ph -> B e. RR ) $.
  $( Bound the first argument by the maximum.  Main-library proof of the
    mathbox theorem max1d.  (Original mathbox credit to Glauco Siliprandi, 2-Jan-2022.)
    $)
  ppmax1d $p |- ( ph -> A <_ if ( A <_ B , B , A ) ) $=
    wph cA cr wcel cB cr wcel cA cA cB cle wbr cB cA cif cle wbr ppmax1d.1
      ppmax1d.2 cA cB max1 syl2anc $.
$}

${
  ppmax2d.1 $e |- ( ph -> A e. RR ) $.
  ppmax2d.2 $e |- ( ph -> B e. RR ) $.
  $( Bound the second argument by the maximum.  Main-library proof of the
    mathbox theorem max2d.  (Original mathbox credit to Glauco Siliprandi, 2-Jan-2022.)
    $)
  ppmax2d $p |- ( ph -> B <_ if ( A <_ B , B , A ) ) $=
    wph cA cr wcel cB cr wcel cB cA cB cle wbr cB cA cif cle wbr ppmax2d.1
      ppmax2d.2 cA cB max2 syl2anc $.
$}

${
  ppmulgt0b2d.a $e |- ( ph -> A e. RR ) $.
  ppmulgt0b2d.b $e |- ( ph -> B e. RR ) $.
  ppmulgt0b2d.1 $e |- ( ph -> 0 < B ) $.
  $( Positivity under multiplication by a positive right factor.  The
    statement is mulgt0b2d from the mathbox.  This proof uses ~ ltmul2d and
    commutativity.  (Original mathbox credit to Steven Nguyen, 24-Nov-2025.) $)
  ppmulgt0b2d $p |- ( ph -> ( 0 < A <-> 0 < ( A x. B ) ) ) $=
    wph cc0 cA clt wbr cB cc0 cmul co cB cA cmul co clt wbr cc0 cA cB cmul co
      clt wbr wph cc0 cA cB wph 0red ppmulgt0b2d.a wph cB ppmulgt0b2d.b
      ppmulgt0b2d.1 elrpd ltmul2d wph cB cc0 cmul co cc0 cB cA cmul co cA cB
      cmul co clt wph cB wph cB ppmulgt0b2d.b recnd mul01d wph cB cA wph cB
      ppmulgt0b2d.b recnd wph cA ppmulgt0b2d.a recnd mulcomd breq12d bitrd $.
$}

${
  $d x y z w A $.
  $d x y z w B $.
  $d x y z w C $.
  $d x y z w D $.
  $d z w E $.
  $d x y F $.
  ppcbvmpovw2.1 $e |- ( ( x = z /\ y = w ) -> E = F ) $.
  ppcbvmpovw2.2 $e |- ( ( x = z /\ y = w ) -> C = D ) $.
  ppcbvmpovw2.3 $e |- ( ( x = z /\ y = w ) -> A = B ) $.
  $( A restricted version of the mathbox theorem cbvmpovw2.  All four domains
    are independent of both pairs of bound variables.  This proof uses ~
    cbvmpo and ~ mpoeq123i .  (Original mathbox credit to Gino Giotto, 14-Aug-2025.) $)
  ppcbvmpovw2 $p |- ( x e. A , y e. C |-> E ) = ( z e. B , w e. D |-> F ) $=
    vx vy cA cC cE cmpo vz vw cA cC cF cmpo vz vw cB cD cF cmpo vx vy vz vw
      cA cC cE cF vz cE nfcv vw cE nfcv vx cF nfcv vy cF nfcv ppcbvmpovw2.1
      cbvmpo vz vw cA cC cF cB cD cF vy vw weq vy wex cA cB wceq vy vw ax6ev
      vy vw weq cA cB wceq vy vx vz weq vx wex vy vw weq cA cB wceq wi vx vz
      ax6ev vx vz weq vy vw weq cA cB wceq wi vx vx vz weq vy vw weq cA cB
      wceq ppcbvmpovw2.3 ex exlimiv ax-mp exlimiv ax-mp vy vw weq vy wex cC
      cD wceq vy vw ax6ev vy vw weq cC cD wceq vy vx vz weq vx wex vy vw weq
      cC cD wceq wi vx vz ax6ev vx vz weq vy vw weq cC cD wceq wi vx vx vz
      weq vy vw weq cC cD wceq ppcbvmpovw2.2 ex exlimiv ax-mp exlimiv ax-mp
      cF eqid mpoeq123i eqtri $.
$}
