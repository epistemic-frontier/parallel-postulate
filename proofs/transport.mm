$( An injection detects membership at any point C in its domain. Intersect K
  with the domain first, so no assumption on K is needed. $)
ppctim $p |- ( ( F : D -1-1-> P /\ C e. D ) -> ( ( F ` C ) e. ( F " K ) <-> C
  e. K ) ) $=
  cD cP cF wf1 cC cD wcel wa cC cF cfv cF cK cima wcel cC cK cD cin wcel cC cK
    wcel cD cP cF wf1 cC cD wcel wa cC cF cfv cF cK cima wcel cC cF cfv cF cK
    cD cin cima wcel cC cK cD cin wcel cD cP cF wf1 cC cD wcel wa cF cK cima
    cF cK cD cin cima cC cF cfv cD cP cF wf1 cC cD wcel wa cF cK cima cF cK cF
    cdm cin cima cF cK cD cin cima cK cF imaindm cD cP cF wf1 cC cD wcel wa cK
    cF cdm cin cK cD cin cF cD cP cF wf1 cC cD wcel wa cF cdm cD cK cD cP cF
    wf1 cC cD wcel wa cF cD wfn cF cdm cD wceq cD cP cF wf1 cC cD wcel wa cD
    cP cF wf1 cF cD wfn cD cP cF wf1 cC cD wcel simpl cD cP cF f1fn syl cD cF
    fndm syl ineq2d imaeq2d eqtrid eleq2d cD cP cF wf1 cC cD wcel wa cD cP cF
    wf1 cC cD wcel cK cD cin cD wss cC cF cfv cF cK cD cin cima wcel cC cK cD
    cin wcel wb cD cP cF wf1 cC cD wcel simpl cD cP cF wf1 cC cD wcel simpr cK
    cD cin cD wss cD cP cF wf1 cC cD wcel wa cK cD inss2 a1i cD cP cF cC cK cD
    cin f1elima syl3anc bitrd cD cP cF wf1 cC cD wcel wa cC cK cD cin wcel cC
    cK wcel cC cD wcel wa cC cK wcel cC cK cD cin wcel cC cK wcel cC cD wcel
    wa wb cD cP cF wf1 cC cD wcel wa cC cK cD elin a1i cD cP cF wf1 cC cD wcel
    wa cC cD wcel cC cK wcel cD cP cF wf1 cC cD wcel simpr biantrud bitr4d
    bitrd $.

${
  $d A p $.  $d A q $.
  $d B q $.
  $d D p $.  $d D q $.
  $d F p $.  $d F q $.
  $d I p $.  $d I q $.
  $d J p $.  $d J q $.
  $d p q $.
  ppctat.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F ` p )
    J ( F ` q ) ) ) $.
  ppctat.a $e |- ( ph -> A e. D ) $.
  ppctat.b $e |- ( ph -> B e. D ) $.
  $( Specialize the segment image assumption to two chosen points. $)
  ppctat $p |- ( ph -> ( F " ( A I B ) ) = ( ( F ` A ) J ( F ` B ) ) ) $=
    wph cF vp cv vq cv cI co cima vp cv cF cfv vq cv cF cfv cJ co wceq cF cA
      cB cI co cima cA cF cfv cB cF cfv cJ co wceq cF cA vq cv cI co cima cA
      cF cfv vq cv cF cfv cJ co wceq vp vq cA cB cD cD vp cv cA wceq cF vp cv
      vq cv cI co cima cF cA vq cv cI co cima vp cv cF cfv vq cv cF cfv cJ co
      cA cF cfv vq cv cF cfv cJ co vp cv cA wceq vp cv vq cv cI co cA vq cv cI
      co cF vp cv cA vq cv cI oveq1 imaeq2d vp cv cA wceq vp cv cF cfv cA cF
      cfv vq cv cF cfv cJ vp cv cA cF fveq2 oveq1d eqeq12d vq cv cB wceq cF cA
      vq cv cI co cima cF cA cB cI co cima cA cF cfv vq cv cF cfv cJ co cA cF
      cfv cB cF cfv cJ co vq cv cB wceq cA vq cv cI co cA cB cI co cF vq cv cB
      cA cI oveq2 imaeq2d vq cv cB wceq vq cv cF cfv cB cF cfv cA cF cfv cJ vq
      cv cB cF fveq2 oveq2d eqeq12d ppctat.seg ppctat.a ppctat.b rspc2dv $.
$}

${
  $d A p $.  $d A q $.
  $d B q $.
  $d D p $.  $d D q $.
  $d F p $.  $d F q $.
  $d I p $.  $d I q $.
  $d J p $.  $d J q $.
  $d p q $.
  ppctbt.inj $e |- ( ph -> F : D -1-1-> P ) $.
  ppctbt.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F ` p )
    J ( F ` q ) ) ) $.
  ppctbt.a $e |- ( ph -> A e. D ) $.
  ppctbt.b $e |- ( ph -> B e. D ) $.
  ppctbt.c $e |- ( ph -> C e. D ) $.
  $( Transfer betweenness in both directions along an injective segment map.
    $)
  ppctbt $p |- ( ph -> ( ( F ` C ) e. ( ( F ` A ) J ( F ` B ) ) <-> C e. ( A I
    B ) ) ) $=
    wph cC cF cfv cF cA cB cI co cima wcel cC cF cfv cA cF cfv cB cF cfv cJ co
      wcel cC cA cB cI co wcel wph cF cA cB cI co cima cA cF cfv cB cF cfv cJ
      co cC cF cfv wph cA cB cD cF cI cJ vq vp ppctbt.seg ppctbt.a ppctbt.b
      ppctat eleq2d wph cD cP cF wf1 cC cD wcel cC cF cfv cF cA cB cI co cima
      wcel cC cA cB cI co wcel wb ppctbt.inj ppctbt.c cC cD cP cF cA cB cI co
      ppctim syl2anc bitr3d $.
$}

${
  $d F u $.  $d F v $.  $d F x $.  $d F y $.
  $d J u $.  $d J v $.  $d J x $.  $d J y $.
  $d S u $.  $d S x $.
  $d T u $.  $d T v $.  $d T x $.  $d T y $.
  $d ph x $.
  $d u v $.  $d u x $.
  $d v x $.  $d v y $.
  $d x y $.
  ppctimcl.fn $e |- ( ph -> F Fn D ) $.
  ppctimcl.s $e |- ( ph -> S C_ D ) $.
  ppctimcl.t $e |- ( ph -> T C_ D ) $.
  $( Move both endpoint quantifiers from image sets to source sets. $)
  ppctimcl $p |- ( ph -> ( A. u e. ( F " S ) A. v e. ( F " T ) ( u J v ) C_
    ran F <-> A. x e. S A. y e. T ( ( F ` x ) J ( F ` y ) ) C_ ran F ) ) $=
    wph vu cv vv cv cJ co cF crn wss vv cF cT cima wral vu cF cS cima wral vx
      cv cF cfv vv cv cJ co cF crn wss vv cF cT cima wral vx cS wral vx cv cF
      cfv vy cv cF cfv cJ co cF crn wss vy cT wral vx cS wral wph cF cD wfn cS
      cD wss vu cv vv cv cJ co cF crn wss vv cF cT cima wral vu cF cS cima
      wral vx cv cF cfv vv cv cJ co cF crn wss vv cF cT cima wral vx cS wral
      wb ppctimcl.fn ppctimcl.s vu cv vv cv cJ co cF crn wss vv cF cT cima
      wral vx cv cF cfv vv cv cJ co cF crn wss vv cF cT cima wral vu vx cD cS
      cF vu cv vx cv cF cfv wceq vu cv vv cv cJ co cF crn wss vx cv cF cfv vv
      cv cJ co cF crn wss vv cF cT cima vu cv vx cv cF cfv wceq vu cv vv cv cJ
      co vx cv cF cfv vv cv cJ co cF crn vu cv vx cv cF cfv vv cv cJ oveq1
      sseq1d ralbidv ralima syl2anc wph vx cv cF cfv vv cv cJ co cF crn wss vv
      cF cT cima wral vx cv cF cfv vy cv cF cfv cJ co cF crn wss vy cT wral vx
      cS wph cF cD wfn cT cD wss vx cv cF cfv vv cv cJ co cF crn wss vv cF cT
      cima wral vx cv cF cfv vy cv cF cfv cJ co cF crn wss vy cT wral wb
      ppctimcl.fn ppctimcl.t vx cv cF cfv vv cv cJ co cF crn wss vx cv cF cfv
      vy cv cF cfv cJ co cF crn wss vv vy cD cT cF vv cv vy cv cF cfv wceq vx
      cv cF cfv vv cv cJ co vx cv cF cfv vy cv cF cfv cJ co cF crn vv cv vy cv
      cF cfv vx cv cF cfv cJ oveq2 sseq1d ralima syl2anc ralbidv bitrd $.
$}

${
  $d A u $.  $d A v $.  $d A x $.  $d A y $.
  $d F u $.  $d F v $.  $d F x $.  $d F y $.
  $d J u $.  $d J v $.  $d J x $.  $d J y $.
  $d S u $.  $d S x $.
  $d T u $.  $d T v $.  $d T x $.  $d T y $.
  $d ph x $.
  $d u v $.  $d u x $.
  $d v x $.  $d v y $.
  $d x y $.
  ppctimpr.fn $e |- ( ph -> F Fn D ) $.
  ppctimpr.s $e |- ( ph -> S C_ D ) $.
  ppctimpr.t $e |- ( ph -> T C_ D ) $.
  $( Move both endpoint quantifiers from image sets to source sets. $)
  ppctimpr $p |- ( ph -> ( A. u e. ( F " S ) A. v e. ( F " T ) u e. ( A J v )
    <-> A. x e. S A. y e. T ( F ` x ) e. ( A J ( F ` y ) ) ) ) $=
    wph vu cv cA vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vx cv
      cF cfv cA vv cv cJ co wcel vv cF cT cima wral vx cS wral vx cv cF cfv cA
      vy cv cF cfv cJ co wcel vy cT wral vx cS wral wph cF cD wfn cS cD wss vu
      cv cA vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vx cv cF
      cfv cA vv cv cJ co wcel vv cF cT cima wral vx cS wral wb ppctimpr.fn
      ppctimpr.s vu cv cA vv cv cJ co wcel vv cF cT cima wral vx cv cF cfv cA
      vv cv cJ co wcel vv cF cT cima wral vu vx cD cS cF vu cv vx cv cF cfv
      wceq vu cv cA vv cv cJ co wcel vx cv cF cfv cA vv cv cJ co wcel vv cF cT
      cima vu cv vx cv cF cfv cA vv cv cJ co eleq1 ralbidv ralima syl2anc wph
      vx cv cF cfv cA vv cv cJ co wcel vv cF cT cima wral vx cv cF cfv cA vy
      cv cF cfv cJ co wcel vy cT wral vx cS wph cF cD wfn cT cD wss vx cv cF
      cfv cA vv cv cJ co wcel vv cF cT cima wral vx cv cF cfv cA vy cv cF cfv
      cJ co wcel vy cT wral wb ppctimpr.fn ppctimpr.t vx cv cF cfv cA vv cv cJ
      co wcel vx cv cF cfv cA vy cv cF cfv cJ co wcel vv vy cD cT cF vv cv vy
      cv cF cfv wceq cA vv cv cJ co cA vy cv cF cfv cJ co vx cv cF cfv vv cv
      vy cv cF cfv cA cJ oveq2 eleq2d ralima syl2anc ralbidv bitrd $.
$}

${
  $d A u $.  $d A v $.  $d A x $.  $d A y $.
  $d F u $.  $d F v $.  $d F x $.  $d F y $.
  $d J u $.  $d J v $.  $d J x $.  $d J y $.
  $d S u $.  $d S x $.
  $d T u $.  $d T v $.  $d T x $.  $d T y $.
  $d ph x $.
  $d u v $.  $d u x $.
  $d v x $.  $d v y $.
  $d x y $.
  ppctimpo.fn $e |- ( ph -> F Fn D ) $.
  ppctimpo.s $e |- ( ph -> S C_ D ) $.
  ppctimpo.t $e |- ( ph -> T C_ D ) $.
  $( Move both endpoint quantifiers from image sets to source sets. $)
  ppctimpo $p |- ( ph -> ( A. u e. ( F " S ) A. v e. ( F " T ) A e. ( u J v )
    <-> A. x e. S A. y e. T A e. ( ( F ` x ) J ( F ` y ) ) ) ) $=
    wph cA vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral cA vx
      cv cF cfv vv cv cJ co wcel vv cF cT cima wral vx cS wral cA vx cv cF cfv
      vy cv cF cfv cJ co wcel vy cT wral vx cS wral wph cF cD wfn cS cD wss cA
      vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral cA vx cv cF
      cfv vv cv cJ co wcel vv cF cT cima wral vx cS wral wb ppctimpo.fn
      ppctimpo.s cA vu cv vv cv cJ co wcel vv cF cT cima wral cA vx cv cF cfv
      vv cv cJ co wcel vv cF cT cima wral vu vx cD cS cF vu cv vx cv cF cfv
      wceq cA vu cv vv cv cJ co wcel cA vx cv cF cfv vv cv cJ co wcel vv cF cT
      cima vu cv vx cv cF cfv wceq vu cv vv cv cJ co vx cv cF cfv vv cv cJ co
      cA vu cv vx cv cF cfv vv cv cJ oveq1 eleq2d ralbidv ralima syl2anc wph
      cA vx cv cF cfv vv cv cJ co wcel vv cF cT cima wral cA vx cv cF cfv vy
      cv cF cfv cJ co wcel vy cT wral vx cS wph cF cD wfn cT cD wss cA vx cv
      cF cfv vv cv cJ co wcel vv cF cT cima wral cA vx cv cF cfv vy cv cF cfv
      cJ co wcel vy cT wral wb ppctimpo.fn ppctimpo.t cA vx cv cF cfv vv cv cJ
      co wcel cA vx cv cF cfv vy cv cF cfv cJ co wcel vv vy cD cT cF vv cv vy
      cv cF cfv wceq vx cv cF cfv vv cv cJ co vx cv cF cfv vy cv cF cfv cJ co
      cA vv cv vy cv cF cfv vx cv cF cfv cJ oveq2 eleq2d ralima syl2anc
      ralbidv bitrd $.
$}

${
  $d D p $.  $d D q $.
  $d F p $.  $d F q $.  $d F u $.  $d F v $.  $d F x $.  $d F y $.
  $d I p $.  $d I q $.
  $d J p $.  $d J q $.  $d J u $.  $d J v $.  $d J x $.  $d J y $.
  $d S u $.  $d S x $.  $d S y $.
  $d T u $.  $d T v $.  $d T x $.  $d T y $.
  $d p q $.  $d p x $.
  $d ph x $.  $d ph y $.
  $d q x $.  $d q y $.
  $d u v $.  $d u x $.
  $d v x $.  $d v y $.
  $d x y $.
  ppctclosed.inj $e |- ( ph -> F : D -1-1-> P ) $.
  ppctclosed.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F `
    p ) J ( F ` q ) ) ) $.
  ppctclosed.s $e |- ( ph -> S C_ D ) $.
  ppctclosed.t $e |- ( ph -> T C_ D ) $.
  $( Every ambient segment joining the two image sets lies in the range of F.
    $)
  ppctclosed $p |- ( ( ph /\ ( u e. ( F " S ) /\ v e. ( F " T ) ) ) -> ( u J v
    ) C_ ran F ) $=
    wph vu cv cF cS cima wcel vv cv cF cT cima wcel wa vu cv vv cv cJ co cF
      crn wss wph vu cv vv cv cJ co cF crn wss vv cF cT cima wral vu cF cS
      cima wral vu cv cF cS cima wcel vv cv cF cT cima wcel wa vu cv vv cv cJ
      co cF crn wss wi wph vu cv vv cv cJ co cF crn wss vv cF cT cima wral vu
      cF cS cima wral vx cv cF cfv vy cv cF cfv cJ co cF crn wss vy cT wral vx
      cS wral wph vx cv cF cfv vy cv cF cfv cJ co cF crn wss vx vy cS cT wph
      vx cv cS wcel vy cv cT wcel wa wa vx cv cF cfv vy cv cF cfv cJ co cF vx
      cv vy cv cI co cima cF crn wph vx cv cS wcel vy cv cT wcel wa wa vx cv
      vy cv cD cF cI cJ vq vp wph cF vp cv vq cv cI co cima vp cv cF cfv vq cv
      cF cfv cJ co wceq vq cD wral vp cD wral vx cv cS wcel vy cv cT wcel wa
      ppctclosed.seg adantr wph vx cv cS wcel vy cv cT wcel wa wa cS cD vx cv
      wph cS cD wss vx cv cS wcel vy cv cT wcel wa ppctclosed.s adantr wph vx
      cv cS wcel vy cv cT wcel simprl sseldd wph vx cv cS wcel vy cv cT wcel
      wa wa cT cD vy cv wph cT cD wss vx cv cS wcel vy cv cT wcel wa
      ppctclosed.t adantr wph vx cv cS wcel vy cv cT wcel simprr sseldd ppctat
      cF vx cv vy cv cI co imassrn eqsstrrdi ralrimivva wph vx vy vv vu cD cS
      cT cF cJ wph cD cP cF wf1 cF cD wfn ppctclosed.inj cD cP cF f1fn syl
      ppctclosed.s ppctclosed.t ppctimcl mpbird vu cv vv cv cJ co cF crn wss
      vu vv cF cS cima cF cT cima rsp2 syl imp $.
$}

${
  $d D a $.  $d D p $.  $d D q $.  $d D w $.  $d D x $.  $d D y $.
  $d F a $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.  $d F w $.  $d F x $.  $d F y $.
  $d I p $.  $d I q $.
  $d J a $.  $d J p $.  $d J q $.  $d J u $.  $d J v $.  $d J w $.  $d J x $.  $d J y $.
  $d S a $.  $d S u $.  $d S w $.  $d S x $.  $d S y $.
  $d T a $.  $d T u $.  $d T v $.  $d T w $.  $d T x $.  $d T y $.
  $d a p $.  $d a ph $.  $d a q $.  $d a u $.  $d a v $.  $d a w $.  $d a x $.  $d a y $.
  $d p q $.
  $d ph x $.  $d ph y $.
  $d q y $.
  $d u v $.  $d u w $.  $d u x $.
  $d v w $.  $d v x $.  $d v y $.
  $d x y $.
  ppctpre.inj $e |- ( ph -> F : D -1-1-> P ) $.
  ppctpre.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F ` p
    ) J ( F ` q ) ) ) $.
  ppctpre.s $e |- ( ph -> S C_ D ) $.
  ppctpre.t $e |- ( ph -> T C_ D ) $.
  $( The antecedent of continuity on the range, rewritten in source
    coordinates. $)
  ppctpre $p |- ( ph -> ( E. w e. ran F A. u e. ( F " S ) A. v e. ( F " T ) u
    e. ( w J v ) <-> E. a e. D A. x e. S A. y e. T x e. ( a I y ) ) ) $=
    wph vu cv vw cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vw
      cF crn wrex vx cv cF cfv va cv cF cfv vy cv cF cfv cJ co wcel vy cT wral
      vx cS wral va cD wrex vx cv va cv vy cv cI co wcel vy cT wral vx cS wral
      va cD wrex wph vu cv vw cv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral vw cF crn wrex vu cv va cv cF cfv vv cv cJ co wcel vv cF cT
      cima wral vu cF cS cima wral va cD wrex vx cv cF cfv va cv cF cfv vy cv
      cF cfv cJ co wcel vy cT wral vx cS wral va cD wrex wph cF cD wfn vu cv
      vw cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vw cF crn
      wrex vu cv va cv cF cfv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral va cD wrex wb wph cD cP cF wf1 cF cD wfn ppctpre.inj cD cP cF
      f1fn syl vu cv vw cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima
      wral vu cv va cv cF cfv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral vw va cD cF vw cv va cv cF cfv wceq vu cv vw cv vv cv cJ co
      wcel vu cv va cv cF cfv vv cv cJ co wcel vu vv cF cS cima cF cT cima vw
      cv va cv cF cfv wceq vw cv vv cv cJ co va cv cF cfv vv cv cJ co vu cv vw
      cv va cv cF cfv vv cv cJ oveq1 eleq2d 2ralbidv rexrn syl wph vu cv va cv
      cF cfv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vx cv cF
      cfv va cv cF cfv vy cv cF cfv cJ co wcel vy cT wral vx cS wral va cD wph
      vx vy vv vu va cv cF cfv cD cS cT cF cJ wph cD cP cF wf1 cF cD wfn
      ppctpre.inj cD cP cF f1fn syl ppctpre.s ppctpre.t ppctimpr rexbidv bitrd
      wph vx cv cF cfv va cv cF cfv vy cv cF cfv cJ co wcel vy cT wral vx cS
      wral vx cv va cv vy cv cI co wcel vy cT wral vx cS wral va cD wph va cv
      cD wcel wa vx cv cF cfv va cv cF cfv vy cv cF cfv cJ co wcel vx cv va cv
      vy cv cI co wcel vx vy cS cT wph va cv cD wcel wa vx cv cS wcel vy cv cT
      wcel wa wa va cv vy cv vx cv cD cP cF cI cJ vq vp wph va cv cD wcel wa
      cD cP cF wf1 vx cv cS wcel vy cv cT wcel wa wph cD cP cF wf1 va cv cD
      wcel ppctpre.inj adantr adantr wph va cv cD wcel wa cF vp cv vq cv cI co
      cima vp cv cF cfv vq cv cF cfv cJ co wceq vq cD wral vp cD wral vx cv cS
      wcel vy cv cT wcel wa wph cF vp cv vq cv cI co cima vp cv cF cfv vq cv
      cF cfv cJ co wceq vq cD wral vp cD wral va cv cD wcel ppctpre.seg adantr
      adantr wph va cv cD wcel vx cv cS wcel vy cv cT wcel wa simplr wph va cv
      cD wcel wa vx cv cS wcel vy cv cT wcel wa wa cT cD vy cv wph va cv cD
      wcel wa cT cD wss vx cv cS wcel vy cv cT wcel wa wph cT cD wss va cv cD
      wcel ppctpre.t adantr adantr wph va cv cD wcel wa vx cv cS wcel vy cv cT
      wcel simprr sseldd wph va cv cD wcel wa vx cv cS wcel vy cv cT wcel wa
      wa cS cD vx cv wph va cv cD wcel wa cS cD wss vx cv cS wcel vy cv cT
      wcel wa wph cS cD wss va cv cD wcel ppctpre.s adantr adantr wph va cv cD
      wcel wa vx cv cS wcel vy cv cT wcel simprl sseldd ppctbt 2ralbidva
      rexbidva bitrd $.
$}

${
  $d D b $.  $d D p $.  $d D q $.  $d D x $.  $d D y $.  $d D z $.
  $d F b $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.  $d F x $.  $d F y $.  $d F z $.
  $d I p $.  $d I q $.
  $d J b $.  $d J p $.  $d J q $.  $d J u $.  $d J v $.  $d J x $.  $d J y $.  $d J z $.
  $d S b $.  $d S u $.  $d S x $.  $d S y $.  $d S z $.
  $d T b $.  $d T u $.  $d T v $.  $d T x $.  $d T y $.  $d T z $.
  $d b ph $.  $d b u $.  $d b v $.  $d b x $.  $d b y $.  $d b z $.
  $d p q $.  $d p x $.
  $d ph x $.  $d ph y $.
  $d q x $.  $d q y $.
  $d u v $.  $d u x $.  $d u z $.
  $d v x $.  $d v y $.  $d v z $.
  $d x y $.
  ppctpost.inj $e |- ( ph -> F : D -1-1-> P ) $.
  ppctpost.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F ` p
    ) J ( F ` q ) ) ) $.
  ppctpost.s $e |- ( ph -> S C_ D ) $.
  ppctpost.t $e |- ( ph -> T C_ D ) $.
  $( The consequent of continuity on the range, rewritten in source
    coordinates. $)
  ppctpost $p |- ( ph -> ( E. z e. ran F A. u e. ( F " S ) A. v e. ( F " T ) z
    e. ( u J v ) <-> E. b e. D A. x e. S A. y e. T b e. ( x I y ) ) ) $=
    wph vz cv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vz
      cF crn wrex vb cv cF cfv vx cv cF cfv vy cv cF cfv cJ co wcel vy cT wral
      vx cS wral vb cD wrex vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral
      vb cD wrex wph vz cv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral vz cF crn wrex vb cv cF cfv vu cv vv cv cJ co wcel vv cF cT
      cima wral vu cF cS cima wral vb cD wrex vb cv cF cfv vx cv cF cfv vy cv
      cF cfv cJ co wcel vy cT wral vx cS wral vb cD wrex wph cF cD wfn vz cv
      vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vz cF crn
      wrex vb cv cF cfv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral vb cD wrex wb wph cD cP cF wf1 cF cD wfn ppctpost.inj cD cP cF
      f1fn syl vz cv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima
      wral vb cv cF cfv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral vz vb cD cF vz cv vb cv cF cfv wceq vz cv vu cv vv cv cJ co
      wcel vb cv cF cfv vu cv vv cv cJ co wcel vu vv cF cS cima cF cT cima vz
      cv vb cv cF cfv vu cv vv cv cJ co eleq1 2ralbidv rexrn syl wph vb cv cF
      cfv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vb cv
      cF cfv vx cv cF cfv vy cv cF cfv cJ co wcel vy cT wral vx cS wral vb cD
      wph vx vy vv vu vb cv cF cfv cD cS cT cF cJ wph cD cP cF wf1 cF cD wfn
      ppctpost.inj cD cP cF f1fn syl ppctpost.s ppctpost.t ppctimpo rexbidv
      bitrd wph vb cv cF cfv vx cv cF cfv vy cv cF cfv cJ co wcel vy cT wral
      vx cS wral vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD wph
      vb cv cD wcel wa vb cv cF cfv vx cv cF cfv vy cv cF cfv cJ co wcel vb cv
      vx cv vy cv cI co wcel vx vy cS cT wph vb cv cD wcel wa vx cv cS wcel vy
      cv cT wcel wa wa vx cv vy cv vb cv cD cP cF cI cJ vq vp wph vb cv cD
      wcel wa cD cP cF wf1 vx cv cS wcel vy cv cT wcel wa wph cD cP cF wf1 vb
      cv cD wcel ppctpost.inj adantr adantr wph vb cv cD wcel wa cF vp cv vq
      cv cI co cima vp cv cF cfv vq cv cF cfv cJ co wceq vq cD wral vp cD wral
      vx cv cS wcel vy cv cT wcel wa wph cF vp cv vq cv cI co cima vp cv cF
      cfv vq cv cF cfv cJ co wceq vq cD wral vp cD wral vb cv cD wcel
      ppctpost.seg adantr adantr wph vb cv cD wcel wa vx cv cS wcel vy cv cT
      wcel wa wa cS cD vx cv wph vb cv cD wcel wa cS cD wss vx cv cS wcel vy
      cv cT wcel wa wph cS cD wss vb cv cD wcel ppctpost.s adantr adantr wph
      vb cv cD wcel wa vx cv cS wcel vy cv cT wcel simprl sseldd wph vb cv cD
      wcel wa vx cv cS wcel vy cv cT wcel wa wa cT cD vy cv wph vb cv cD wcel
      wa cT cD wss vx cv cS wcel vy cv cT wcel wa wph cT cD wss vb cv cD wcel
      ppctpost.t adantr adantr wph vb cv cD wcel wa vx cv cS wcel vy cv cT
      wcel simprr sseldd wph vb cv cD wcel vx cv cS wcel vy cv cT wcel wa
      simplr ppctbt 2ralbidva rexbidva bitrd $.
$}

${
  $d D a $.  $d D b $.  $d D p $.  $d D q $.  $d D w $.  $d D x $.  $d D y $.  $d D z $.
  $d F a $.  $d F b $.  $d F c $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.
  $d G c $.  $d G u $.  $d G v $.  $d G w $.
  $d I p $.  $d I q $.
  $d J a $.  $d J b $.  $d J c $.  $d J p $.  $d J q $.  $d J u $.  $d J v $.  $d J w $.  $d J x $.  $d J y $.  $d J z $.
  $d P c $.  $d P u $.  $d P v $.  $d P w $.
  $d S a $.  $d S b $.  $d S c $.  $d S u $.  $d S v $.  $d S w $.  $d S x $.  $d S y $.  $d S z $.
  $d T a $.  $d T b $.  $d T c $.  $d T u $.  $d T v $.  $d T w $.  $d T x $.  $d T y $.  $d T z $.
  $d a p $.  $d a ph $.  $d a q $.  $d a u $.  $d a v $.  $d a w $.  $d a x $.  $d a y $.
  $d b ph $.  $d b u $.  $d b v $.  $d b x $.  $d b y $.  $d b z $.
  $d c ph $.  $d c u $.  $d c v $.  $d c w $.  $d c z $.
  $d p q $.  $d p x $.
  $d ph u $.  $d ph v $.  $d ph w $.  $d ph x $.  $d ph y $.
  $d q x $.  $d q y $.
  $d u v $.  $d u w $.  $d u x $.  $d u z $.
  $d v w $.  $d v x $.  $d v y $.  $d v z $.
  $d w z $.
  $d x y $.
  ppctinst.p $e |- P = ( Base ` G ) $.
  ppctinst.j $e |- J = ( Itv ` G ) $.
  ppctinst.g $e |- ( ph -> G e. TarskiG ) $.
  ppctinst.inj $e |- ( ph -> F : D -1-1-> P ) $.
  ppctinst.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F ` p
    ) J ( F ` q ) ) ) $.
  ppctinst.s $e |- ( ph -> S C_ D ) $.
  ppctinst.t $e |- ( ph -> T C_ D ) $.
  $( Transfer one instance of A11 to D via the range of F. $)
  ppctinst $p |- ( ph -> ( E. a e. D A. x e. S A. y e. T x e. ( a I y ) -> E.
    b e. D A. x e. S A. y e. T b e. ( x I y ) ) ) $=
    wph vu cv vw cv vv cv cJ co wcel vv cF cT cima wral vu cF cS cima wral vw
      cF crn wrex vz cv vu cv vv cv cJ co wcel vv cF cT cima wral vu cF cS
      cima wral vz cF crn wrex vx cv va cv vy cv cI co wcel vy cT wral vx cS
      wral va cD wrex vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD
      wrex wph vu vv cF crn cP cF cS cima cF cT cima cJ vw vz vc wph cD cP cF
      wph cD cP cF ppctinst.inj ppf1fd frnd wph vv vu cD cP cS cT cF cI cJ vq vp
      ppctinst.inj ppctinst.seg ppctinst.s ppctinst.t ppctclosed wph vu vv cP
      cF cS cima cF cT cima cG cJ cG cds cfv vw vc ppctinst.p cG cds cfv eqid
      ppctinst.j ppctinst.g wph cD cP cF cS wph cD cP cF ppctinst.inj ppf1fd
      fimassd wph cD cP cF cT wph cD cP cF ppctinst.inj ppf1fd fimassd axtgcont1
      ppctran wph vx vy vw vv vu cD cP cS cT cF cI cJ vq vp va ppctinst.inj
      ppctinst.seg ppctinst.s ppctinst.t ppctpre wph vx vy vz vv vu cD cP cS
      cT cF cI cJ vq vp vb ppctinst.inj ppctinst.seg ppctinst.s ppctinst.t
      ppctpost 3imtr3d $.
$}

${
  $d D a $.  $d D b $.  $d D p $.  $d D q $.  $d D t $.  $d D x $.  $d D y $.
  $d F a $.  $d F b $.  $d F p $.  $d F q $.  $d F x $.  $d F y $.
  $d I p $.  $d I q $.
  $d J a $.  $d J b $.  $d J p $.  $d J q $.  $d J x $.  $d J y $.
  $d a p $.  $d a ph $.  $d a q $.  $d a s $.  $d a t $.  $d a x $.  $d a y $.
  $d b ph $.  $d b s $.  $d b t $.  $d b x $.  $d b y $.
  $d p q $.  $d p x $.
  $d ph s $.  $d ph t $.  $d ph x $.  $d ph y $.
  $d q x $.  $d q y $.
  $d s t $.  $d s x $.  $d s y $.
  $d t x $.  $d t y $.
  $d x y $.
  ppctmap.p $e |- P = ( Base ` G ) $.
  ppctmap.j $e |- J = ( Itv ` G ) $.
  ppctmap.g $e |- ( ph -> G e. TarskiG ) $.
  ppctmap.inj $e |- ( ph -> F : D -1-1-> P ) $.
  ppctmap.seg $e |- ( ph -> A. p e. D A. q e. D ( F " ( p I q ) ) = ( ( F ` p
    ) J ( F ` q ) ) ) $.
  $( An injective map carrying every source interval onto the full ambient
    interval pulls back A11. The source and target may use different point
    representations. $)
  ppctmap $p |- ( ph -> A. s e. ~P D A. t e. ~P D ( E. a e. D A. x e. s A. y
    e. t x e. ( a I y ) -> E. b e. D A. x e. s A. y e. t b e. ( x I y ) ) ) $=
    wph vx cv va cv vy cv cI co wcel vy vt cv wral vx vs cv wral va cD wrex vb
      cv vx cv vy cv cI co wcel vy vt cv wral vx vs cv wral vb cD wrex wi vs
      vt cD cpw cD cpw wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vx vy cD
      cP vs cv vt cv cF cG cI cJ vq vp va vb ppctmap.p ppctmap.j wph cG cstrkg
      wcel vs cv cD cpw wcel vt cv cD cpw wcel wa ppctmap.g adantr wph cD cP
      cF wf1 vs cv cD cpw wcel vt cv cD cpw wcel wa ppctmap.inj adantr wph cF
      vp cv vq cv cI co cima vp cv cF cfv vq cv cF cfv cJ co wceq vq cD wral
      vp cD wral vs cv cD cpw wcel vt cv cD cpw wcel wa ppctmap.seg adantr wph
      vs cv cD cpw wcel vt cv cD cpw wcel wa wa vs cv cD wph vs cv cD cpw wcel
      vt cv cD cpw wcel simprl elpwid wph vs cv cD cpw wcel vt cv cD cpw wcel
      wa wa vt cv cD wph vs cv cD cpw wcel vt cv cD cpw wcel simprr elpwid
      ppctinst ralrimivva $.
$}
