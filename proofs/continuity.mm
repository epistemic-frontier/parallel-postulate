$( If C belongs to a subset K of D, the fallback to A is immaterial. $)
ppctclip $p |- ( K C_ D -> ( C e. K -> if ( C e. D , C , A ) e. K ) ) $=
  cK cD wss cC cK wcel cC cD wcel cC cA cif cK wcel cK cD wss cC cK wcel wa cC
    cD wcel cC cA cif cC cK cK cD wss cC cK wcel wa cC cD wcel cC cA cK cD wss
    cC cK wcel cC cD wcel cK cD cC ssel imp iftrued cK cD wss cC cK wcel simpr
    eqeltrd ex $.

${
  $d D b $.  $d D c $.  $d D x $.  $d D y $.
  $d I b $.  $d I c $.
  $d S b $.  $d S c $.  $d S y $.
  $d T b $.  $d T c $.
  $d a b $.  $d a c $.  $d a x $.  $d a y $.
  $d b c $.  $d b x $.  $d b y $.
  $d c ph $.  $d c x $.  $d c y $.
  $d ph x $.  $d ph y $.
  $d x y $.
  ppctcut.cl $e |- ( ( ph /\ ( x e. S /\ y e. T ) ) -> ( x I y ) C_ D ) $.
  $( A separator in P yields one in D when an anchor a in D is available. Use
    if ( c e. D , c , a ). This also handles empty S or T. $)
  ppctcut $p |- ( ph -> ( a e. D -> ( E. c e. P A. x e. S A. y e. T c e. ( x I
    y ) -> E. b e. D A. x e. S A. y e. T b e. ( x I y ) ) ) ) $=
    wph va cv cD wcel vc cv vx cv vy cv cI co wcel vy cT wral vx cS wral vc cP
      wrex vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD wrex wi
      wph va cv cD wcel wa vc cv vx cv vy cv cI co wcel vy cT wral vx cS wral
      vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD wrex vc cP wph
      va cv cD wcel wa vc cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb
      cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD wrex wi vc cv cP
      wcel wph va cv cD wcel wa vc cv vx cv vy cv cI co wcel vy cT wral vx cS
      wral vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD wrex wph
      va cv cD wcel wa vc cv vx cv vy cv cI co wcel vy cT wral vx cS wral wa
      vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vc cv cD wcel vc cv
      va cv cif vx cv vy cv cI co wcel vy cT wral vx cS wral vb vc cv cD wcel
      vc cv va cv cif cD vb cv vc cv cD wcel vc cv va cv cif wceq vb cv vx cv
      vy cv cI co wcel vc cv cD wcel vc cv va cv cif vx cv vy cv cI co wcel vx
      vy cS cT vb cv vc cv cD wcel vc cv va cv cif vx cv vy cv cI co eleq1
      2ralbidv wph va cv cD wcel wa vc cv vx cv vy cv cI co wcel vy cT wral vx
      cS wral wa vc cv cD wcel vc cv va cv cD wph va cv cD wcel wa vc cv vx cv
      vy cv cI co wcel vy cT wral vx cS wral wa vc cv cD wcel simpr wph va cv
      cD wcel wa vc cv vx cv vy cv cI co wcel vy cT wral vx cS wral wa va cv
      cD wcel vc cv cD wcel wn wph va cv cD wcel vc cv vx cv vy cv cI co wcel
      vy cT wral vx cS wral simplr adantr ifclda wph va cv cD wcel wa vc cv vx
      cv vy cv cI co wcel vy cT wral vx cS wral vc cv cD wcel vc cv va cv cif
      vx cv vy cv cI co wcel vy cT wral vx cS wral wph va cv cD wcel wa vc cv
      vx cv vy cv cI co wcel vc cv cD wcel vc cv va cv cif vx cv vy cv cI co
      wcel vx vy cS cT wph va cv cD wcel wa vx cv cS wcel vy cv cT wcel wa wa
      vx cv vy cv cI co cD wss vc cv vx cv vy cv cI co wcel vc cv cD wcel vc
      cv va cv cif vx cv vy cv cI co wcel wi wph vx cv cS wcel vy cv cT wcel
      wa vx cv vy cv cI co cD wss va cv cD wcel ppctcut.cl adantlr va cv vc cv
      cD vx cv vy cv cI co ppctclip syl ralimdvva imp rspcedvdw ex a1d
      rexlimdv ex $.
$}

${
  $d D a $.  $d D b $.  $d D c $.  $d D x $.  $d D y $.
  $d I a $.  $d I b $.  $d I c $.
  $d P a $.
  $d S a $.  $d S b $.  $d S c $.  $d S y $.
  $d T a $.  $d T b $.  $d T c $.
  $d a b $.  $d a c $.  $d a ph $.  $d a x $.  $d a y $.
  $d b c $.  $d b x $.  $d b y $.
  $d c ph $.  $d c x $.  $d c y $.
  $d ph x $.  $d ph y $.
  $d x y $.
  ppctran.sub $e |- ( ph -> D C_ P ) $.
  ppctran.cl $e |- ( ( ph /\ ( x e. S /\ y e. T ) ) -> ( x I y ) C_ D ) $.
  ppctran.cont $e |- ( ph -> ( E. a e. P A. x e. S A. y e. T x e. ( a I y ) ->
    E. c e. P A. x e. S A. y e. T c e. ( x I y ) ) ) $.
  $( Transfer one continuity instance. The antecedent provides the fallback
    point, so D need not be assumed nonempty. $)
  ppctran $p |- ( ph -> ( E. a e. D A. x e. S A. y e. T x e. ( a I y ) -> E. b
    e. D A. x e. S A. y e. T b e. ( x I y ) ) ) $=
    wph vx cv va cv vy cv cI co wcel vy cT wral vx cS wral va cD wrex vc cv vx
      cv vy cv cI co wcel vy cT wral vx cS wral vc cP wrex vb cv vx cv vy cv
      cI co wcel vy cT wral vx cS wral vb cD wrex wph vx cv va cv vy cv cI co
      wcel vy cT wral vx cS wral va cD wrex vx cv va cv vy cv cI co wcel vy cT
      wral vx cS wral va cP wrex vc cv vx cv vy cv cI co wcel vy cT wral vx cS
      wral vc cP wrex wph cD cP wss vx cv va cv vy cv cI co wcel vy cT wral vx
      cS wral va cD wrex vx cv va cv vy cv cI co wcel vy cT wral vx cS wral va
      cP wrex wi ppctran.sub vx cv va cv vy cv cI co wcel vy cT wral vx cS
      wral va cD cP ssrexv syl ppctran.cont syld wph vx cv va cv vy cv cI co
      wcel vy cT wral vx cS wral vc cv vx cv vy cv cI co wcel vy cT wral vx cS
      wral vc cP wrex vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral vb cD
      wrex wi va cD wph va cv cD wcel vc cv vx cv vy cv cI co wcel vy cT wral
      vx cS wral vc cP wrex vb cv vx cv vy cv cI co wcel vy cT wral vx cS wral
      vb cD wrex wi vx cv va cv vy cv cI co wcel vy cT wral vx cS wral wph vx
      vy cD cP cS cT cI va vb vc ppctran.cl ppctcut a1dd rexlimdv mpdd $.
$}

${
  $d D a $.  $d D b $.  $d D c $.  $d D t $.  $d D x $.  $d D y $.
  $d G a $.  $d G c $.  $d G x $.  $d G y $.
  $d I a $.  $d I b $.  $d I c $.  $d I x $.  $d I y $.
  $d P a $.  $d P c $.  $d P x $.  $d P y $.
  $d a b $.  $d a c $.  $d a ph $.  $d a s $.  $d a t $.  $d a x $.  $d a y $.
  $d b c $.  $d b s $.  $d b t $.  $d b x $.  $d b y $.
  $d c ph $.  $d c s $.  $d c t $.  $d c x $.  $d c y $.
  $d ph s $.  $d ph t $.  $d ph x $.  $d ph y $.
  $d s t $.  $d s x $.  $d s y $.
  $d t x $.  $d t y $.
  $d x y $.
  ppcontinuity.p $e |- P = ( Base ` G ) $.
  ppcontinuity.i $e |- I = ( Itv ` G ) $.
  ppcontinuity.g $e |- ( ph -> G e. TarskiG ) $.
  ppcontinuity.sub $e |- ( ph -> D C_ P ) $.
  ppcontinuity.conv $e |- ( ( ph /\ ( x e. D /\ y e. D ) ) -> ( x I y ) C_ D )
    $.
  $( A11 for the inherited interval operation on any segment-closed subdomain
    D of a Tarski geometry. The quantifiers range over both full power sets.
    $)
  ppcontinuity $p |- ( ph -> A. s e. ~P D A. t e. ~P D ( E. a e. D A. x e. s
    A. y e. t x e. ( a I y ) -> E. b e. D A. x e. s A. y e. t b e. ( x I y ) )
    ) $=
    wph vx cv va cv vy cv cI co wcel vy vt cv wral vx vs cv wral va cD wrex vb
      cv vx cv vy cv cI co wcel vy vt cv wral vx vs cv wral vb cD wrex wi vs
      vt cD cpw cD cpw wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vx vy cD
      cP vs cv vt cv cI va vb vc wph cD cP wss vs cv cD cpw wcel vt cv cD cpw
      wcel wa ppcontinuity.sub adantr wph vs cv cD cpw wcel vt cv cD cpw wcel
      wa wa vx cv vs cv wcel vy cv vt cv wcel wa wa wph vx cv cD wcel vy cv cD
      wcel wa vx cv vy cv cI co cD wss wph vs cv cD cpw wcel vt cv cD cpw wcel
      wa vx cv vs cv wcel vy cv vt cv wcel wa simpll wph vs cv cD cpw wcel vt
      cv cD cpw wcel wa wa vx cv vs cv wcel vy cv vt cv wcel wa wa vx cv cD
      wcel vy cv cD wcel wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vx cv
      vs cv wcel vy cv vt cv wcel wa wa vs cv cD vx cv wph vs cv cD cpw wcel
      vt cv cD cpw wcel wa wa vs cv cD wss vx cv vs cv wcel vy cv vt cv wcel
      wa wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vs cv cD wph vs cv cD
      cpw wcel vt cv cD cpw wcel simprl elpwid adantr wph vs cv cD cpw wcel vt
      cv cD cpw wcel wa wa vx cv vs cv wcel vy cv vt cv wcel simprl sseldd wph
      vs cv cD cpw wcel vt cv cD cpw wcel wa wa vx cv vs cv wcel vy cv vt cv
      wcel wa wa vt cv cD vy cv wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa
      vt cv cD wss vx cv vs cv wcel vy cv vt cv wcel wa wph vs cv cD cpw wcel
      vt cv cD cpw wcel wa wa vt cv cD wph vs cv cD cpw wcel vt cv cD cpw wcel
      simprr elpwid adantr wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vx cv
      vs cv wcel vy cv vt cv wcel simprr sseldd jca ppcontinuity.conv syl2anc
      wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vx vy cP vs cv vt cv cG cI
      cG cds cfv va vc ppcontinuity.p cG cds cfv eqid ppcontinuity.i wph cG
      cstrkg wcel vs cv cD cpw wcel vt cv cD cpw wcel wa ppcontinuity.g adantr
      wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vs cv cD cP wph vs cv cD
      cpw wcel vt cv cD cpw wcel wa wa vs cv cD wph vs cv cD cpw wcel vt cv cD
      cpw wcel simprl elpwid wph cD cP wss vs cv cD cpw wcel vt cv cD cpw wcel
      wa ppcontinuity.sub adantr sstrd wph vs cv cD cpw wcel vt cv cD cpw wcel
      wa wa vt cv cD cP wph vs cv cD cpw wcel vt cv cD cpw wcel wa wa vt cv cD
      wph vs cv cD cpw wcel vt cv cD cpw wcel simprr elpwid wph cD cP wss vs
      cv cD cpw wcel vt cv cD cpw wcel wa ppcontinuity.sub adantr sstrd
      axtgcont1 ppctran ralrimivva $.
$}
