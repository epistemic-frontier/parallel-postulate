${
  pprayconst.a $e |- ( ph -> A e. CC ) $.
  pprayconst.s $e |- ( ph -> S e. CC ) $.
  pprayconst.t $e |- ( ph -> T e. CC ) $.
  pprayconst.sum $e |- ( ph -> ( S + T ) = 1 ) $.
  $( An affine combination of two copies of a complex number is that number.
     $)
  pprayconst $p |- ( ph -> ( ( S x. A ) + ( T x. A ) ) = A ) $=
    wph cS cT caddc co cA cmul co cS cA cmul co cT cA cmul co caddc co cA wph
    cS cT cA pprayconst.s pprayconst.t pprayconst.a adddird wph cS cT caddc
    co cA cmul co c1 cA cmul co cA wph cS cT caddc co c1 cA cmul
    pprayconst.sum oveq1d wph cA pprayconst.a mullidd eqtrd eqtr3d $.
$}

${
  ppraywt.b $e |- ( ph -> B e. RR ) $.
  ppraywt.s $e |- ( ph -> S e. RR ) $.
  ppraywt.t $e |- ( ph -> T e. RR ) $.
  ppraywt.sum $e |- ( ph -> ( S + T ) = 1 ) $.
  ppraywt.x $e |- ( ph -> ( ( S x. -u 2 ) + ( T x. B ) ) = 2 ) $.
  $( The first coordinate changes from -u 2 to 2 , so the affine weight of
     the far endpoint is nonzero. $)
  ppraywt $p |- ( ph -> T =/= 0 ) $=
    wph cT cB c2 cneg cmin co wph cT ppraywt.t recnd wph cB c2 cneg wph cB
    ppraywt.b recnd wph c2 wph 2cnd negcld subcld wph cT cB c2 cneg cmin co
    cmul co cT cB cmul co cT c2 cneg cmul co cmin co cc0 wph cT cB c2 cneg
    wph cT ppraywt.t recnd wph cB ppraywt.b recnd wph c2 wph 2cnd negcld
    subdid wph cT cB cmul co cT c2 cneg cmul co wph cT cB wph cT ppraywt.t
    recnd wph cB ppraywt.b recnd mulcld wph cT c2 cneg wph cT ppraywt.t recnd
    wph c2 wph 2cnd negcld mulcld wph cS c2 cneg cmul co cT cB cmul co caddc
    co cS c2 cneg cmul co cT c2 cneg cmul co caddc co wne cT cB cmul co cT c2
    cneg cmul co wne wph cS c2 cneg cmul co cT cB cmul co caddc co c2 cneg cS
    c2 cneg cmul co cT c2 cneg cmul co caddc co wph cS c2 cneg cmul co cT cB
    cmul co caddc co c2 c2 cneg ppraywt.x c2 c2 cneg wne wph c2 cn wcel c2 c2
    cneg wne 2nn c2 nnneneg ax-mp a1i eqnetrd wph c2 cneg cS cT wph c2 wph
    2cnd negcld wph cS ppraywt.s recnd wph cT ppraywt.t recnd ppraywt.sum
    pprayconst neeqtrrd cT cB cmul co cT c2 cneg cmul co cS c2 cneg cmul co
    cT cB cmul co caddc co cS c2 cneg cmul co cT c2 cneg cmul co caddc co cT
    cB cmul co cT c2 cneg cmul co cS c2 cneg cmul co caddc oveq2 necon3i syl
    subne0d eqnetrd mulne0bad $.
$}

${
  ppray.b $e |- ( ph -> B e. RR ) $.
  ppray.d $e |- ( ph -> D e. RR ) $.
  ppray.s $e |- ( ph -> S e. RR ) $.
  ppray.t $e |- ( ph -> T e. RR ) $.
  ppray.sum $e |- ( ph -> ( S + T ) = 1 ) $.
  ppray.x $e |- ( ph -> ( ( S x. -u 2 ) + ( T x. B ) ) = 2 ) $.
  ppray.y $e |- ( ph -> ( ( S x. -u 2 ) + ( T x. D ) ) = -u 2 ) $.
  $( In the square scaled by 3 , the ray from ( -2 , -2 ) through ( 2 , -2 )
     has constant second coordinate. Interchanging coordinates gives the
     other ray. No sign assumptions on the two weights are needed. $)
  ppray $p |- ( ph -> D = -u 2 ) $=
    wph cD c2 cneg cT wph cD ppray.d recnd wph c2 wph 2cnd negcld wph cT
    ppray.t recnd wph cB cS cT ppray.b ppray.s ppray.t ppray.sum ppray.x
    ppraywt wph cS c2 cneg cmul co cT cD cmul co cT c2 cneg cmul co wph cS c2
    cneg wph cS ppray.s recnd wph c2 wph 2cnd negcld mulcld wph cT cD wph cT
    ppray.t recnd wph cD ppray.d recnd mulcld wph cT c2 cneg wph cT ppray.t
    recnd wph c2 wph 2cnd negcld mulcld wph cS c2 cneg cmul co cT cD cmul co
    caddc co c2 cneg cS c2 cneg cmul co cT c2 cneg cmul co caddc co ppray.y
    wph c2 cneg cS cT wph c2 wph 2cnd negcld wph cS ppray.s recnd wph cT
    ppray.t recnd ppray.sum pprayconst eqtr4d addcanad mulcanad $.
$}

${
  $d s t ph $.  $d s t B $.  $d s t D $.
  pprayimp.b $e |- ( ph -> B e. RR ) $.
  pprayimp.d $e |- ( ph -> D e. RR ) $.
  $( Eliminate the two witnesses of the affine betweenness relation for the
     horizontal ray. $)
  pprayimp $p |- ( ph -> ( E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s
      + t ) = 1 ) /\ ( ( ( s x. -u 2 ) + ( t x. B ) ) = 2 /\ ( ( s x. -u 2 )
      + ( t x. D ) ) = -u 2 ) ) -> D = -u 2 ) ) $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg
    cmul co vt cv cD cmul co caddc co c2 cneg wceq wa wa cD c2 cneg wceq vs
    vt cr cr wph vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle
    wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cB cmul
    co caddc co c2 wceq vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2
    cneg wceq wa wa cD c2 cneg wceq wi wph vs cv cr wcel wa vt cv cr wcel wa
    cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
    cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg cmul
    co vt cv cD cmul co caddc co c2 cneg wceq wa wa cD c2 cneg wceq wph vs cv
    cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
    cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cB cmul co caddc co
    c2 wceq vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq wa
    wa wa cB cD vs cv vt cv wph cB cr wcel vs cv cr wcel vt cv cr wcel cc0 vs
    cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2
    cneg cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg cmul co vt
    cv cD cmul co caddc co c2 cneg wceq wa wa pprayimp.b ad3antrrr wph cD cr
    wcel vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs
    cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cB cmul co
    caddc co c2 wceq vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg
    wceq wa wa pprayimp.d ad3antrrr wph vs cv cr wcel vt cv cr wcel cc0 vs cv
    cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg
    cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg cmul co vt cv cD
    cmul co caddc co c2 cneg wceq wa wa simpllr wph vs cv cr wcel wa vt cv cr
    wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg
    cmul co vt cv cD cmul co caddc co c2 cneg wceq wa wa simplr cc0 vs cv cle
    wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq vs cv c2 cneg cmul co
    vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg cmul co vt cv cD cmul co
    caddc co c2 cneg wceq wa wph vs cv cr wcel wa vt cv cr wcel wa simprl3
    wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr
    vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cB cmul co
    caddc co c2 wceq vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg
    wceq simprrl wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0
    vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt
    cv cB cmul co caddc co c2 wceq vs cv c2 cneg cmul co vt cv cD cmul co
    caddc co c2 cneg wceq simprrr ppray ex anasss rexlimdvva $.
$}

${
  $d s t ph $.  $d s t B $.  $d s t D $.
  pprayex.b $e |- ( ph -> B e. RR ) $.
  pprayex.d $e |- ( ph -> D e. RR ) $.
  pprayex.e $e |- ( ph -> E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
      t ) = 1 ) /\ ( ( ( s x. -u 2 ) + ( t x. B ) ) = 2 /\ ( ( s x. -u 2 ) +
      ( t x. D ) ) = -u 2 ) ) ) $.
  $( Apply the coordinate test to the given segment witnesses. $)
  pprayex $p |- ( ph -> D = -u 2 ) $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg
    cmul co vt cv cD cmul co caddc co c2 cneg wceq wa wa vt cr wrex vs cr
    wrex cD c2 cneg wceq pprayex.e wph vt cB cD vs pprayex.b pprayex.d
    pprayimp mpd $.
$}

${
  $d s t ph $.  $d s t B $.  $d s t D $.
  pprayimp2.b $e |- ( ph -> B e. RR ) $.
  pprayimp2.d $e |- ( ph -> D e. RR ) $.
  $( The same coordinate test with the axes interchanged. $)
  pprayimp2 $p |- ( ph -> ( E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s
      + t ) = 1 ) /\ ( ( ( s x. -u 2 ) + ( t x. D ) ) = -u 2 /\ ( ( s x. -u 2
      ) + ( t x. B ) ) = 2 ) ) -> D = -u 2 ) ) $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2
    cneg cmul co vt cv cB cmul co caddc co c2 wceq wa wa cD c2 cneg wceq vs
    vt cr cr wph vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle
    wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cD cmul
    co caddc co c2 cneg wceq vs cv c2 cneg cmul co vt cv cB cmul co caddc co
    c2 wceq wa wa cD c2 cneg wceq wi wph vs cv cr wcel wa vt cv cr wcel wa
    cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
    cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2 cneg
    cmul co vt cv cB cmul co caddc co c2 wceq wa wa cD c2 cneg wceq wph vs cv
    cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
    cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cD cmul co caddc co
    c2 cneg wceq vs cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq wa
    wa wa cB cD vs cv vt cv wph cB cr wcel vs cv cr wcel vt cv cr wcel cc0 vs
    cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2
    cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2 cneg cmul co
    vt cv cB cmul co caddc co c2 wceq wa wa pprayimp2.b ad3antrrr wph cD cr
    wcel vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs
    cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cD cmul co
    caddc co c2 cneg wceq vs cv c2 cneg cmul co vt cv cB cmul co caddc co c2
    wceq wa wa pprayimp2.d ad3antrrr wph vs cv cr wcel vt cv cr wcel cc0 vs
    cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2
    cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2 cneg cmul co
    vt cv cB cmul co caddc co c2 wceq wa wa simpllr wph vs cv cr wcel wa vt
    cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
    wceq w3a vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq vs
    cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq wa wa simplr cc0 vs
    cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq vs cv c2 cneg
    cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2 cneg cmul co vt
    cv cB cmul co caddc co c2 wceq wa wph vs cv cr wcel wa vt cv cr wcel wa
    simprl3 wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv
    cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv cD
    cmul co caddc co c2 cneg wceq vs cv c2 cneg cmul co vt cv cB cmul co
    caddc co c2 wceq simprrr wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv
    cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg
    cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2 cneg cmul co vt
    cv cB cmul co caddc co c2 wceq simprrl ppray ex anasss rexlimdvva $.
$}

${
  $d s t ph $.  $d s t B $.  $d s t D $.
  pprayex2.b $e |- ( ph -> B e. RR ) $.
  pprayex2.d $e |- ( ph -> D e. RR ) $.
  pprayex2.e $e |- ( ph -> E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s
      + t ) = 1 ) /\ ( ( ( s x. -u 2 ) + ( t x. D ) ) = -u 2 /\ ( ( s x. -u 2
      ) + ( t x. B ) ) = 2 ) ) ) $.
  $( Apply the coordinate test to the given segment witnesses. $)
  pprayex2 $p |- ( ph -> D = -u 2 ) $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cD cmul co caddc co c2 cneg wceq vs cv c2
    cneg cmul co vt cv cB cmul co caddc co c2 wceq wa wa vt cr wrex vs cr
    wrex cD c2 cneg wceq pprayex2.e wph vt cB cD vs pprayex2.b pprayex2.d
    pprayimp2 mpd $.
$}
