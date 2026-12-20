${
  pprightpair.1 $e |- ( ph -> B = C ) $.
  pprightpair.2 $e |- ( ph -> P = Q ) $.
  $( Transport both right factors before applying the outer operation. $)
  pprightpair $p |- ( ph -> ( ( A x. B ) R ( D x. P ) ) = ( ( A x. C ) R ( D
    x. Q ) ) ) $=
    wph cA cB cmul co cA cC cmul co cD cP cmul co cD cQ cmul co cR wph cB cC
      cA cmul pprightpair.1 oveq2d wph cP cQ cD cmul pprightpair.2 oveq2d
      oveq12d $.
$}

${
  $d x y ph $.
  $d y A $.
  ppwdual.1 $e |- ( ph -> ( ps <-> ch ) ) $.
  $( Transport a pair of existential witnesses in each direction separately.
     Each implication uses the pointwise test once. Neither coordinate nor the
     order of the two quantifiers is changed. $)
  ppwdual $p |- ( ph -> ( E. x e. A E. y e. A ps <-> E. x e. A E. y e. A ch )
    ) $=
    wph wps vy cA wrex vx cA wrex wch vy cA wrex vx cA wrex wph wps vy cA wrex
    wch vy cA wrex vx cA wph wps wch vy cA wph wps wch ppwdual.1 biimpd reximdv
    reximdv wph wch vy cA wrex wps vy cA wrex vx cA wph wch wps vy cA wph wps
    wch ppwdual.1 biimprd reximdv reximdv impbid $.
$}

${
  $d s t ph $.
  ppcoeq.1 $e |- ( ph -> A = J ) $.
  ppcoeq.2 $e |- ( ph -> B = K ) $.
  ppcoeq.3 $e |- ( ph -> C = L ) $.
  ppcoeq.4 $e |- ( ph -> D = M ) $.
  ppcoeq.5 $e |- ( ph -> E = N ) $.
  ppcoeq.6 $e |- ( ph -> F = O ) $.
  $( Replace all six scalar coordinates in an affine segment test. $)
  ppcoeq $p |- ( ph -> ( E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. A ) + ( t x. B ) ) = C /\ ( ( s x. D ) + ( t x. E
    ) ) = F ) ) <-> E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) =
    1 ) /\ ( ( ( s x. J ) + ( t x. K ) ) = L /\ ( ( s x. M ) + ( t x. N ) ) =
    O ) ) ) ) $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
    cv cA cmul co vt cv cB cmul co caddc co cC wceq vs cv cD cmul co vt cv cE
    cmul co caddc co cF wceq wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
    cv caddc co c1 wceq w3a vs cv cJ cmul co vt cv cK cmul co caddc co cL wceq
    vs cv cM cmul co vt cv cN cmul co caddc co cO wceq wa wa vs vt cr wph vs cv
    cA cmul co vt cv cB cmul co caddc co cC wceq vs cv cD cmul co vt cv cE cmul
    co caddc co cF wceq wa vs cv cJ cmul co vt cv cK cmul co caddc co cL wceq
    vs cv cM cmul co vt cv cN cmul co caddc co cO wceq wa cc0 vs cv cle wbr cc0
    vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a wph vs cv cA cmul co vt cv
    cB cmul co caddc co cC wceq vs cv cJ cmul co vt cv cK cmul co caddc co cL
    wceq vs cv cD cmul co vt cv cE cmul co caddc co cF wceq vs cv cM cmul co vt
    cv cN cmul co caddc co cO wceq wph vs cv cA cmul co vt cv cB cmul co caddc
    co vs cv cJ cmul co vt cv cK cmul co caddc co cC cL wph vs cv cA cJ vt cv
    cB cK caddc ppcoeq.1 ppcoeq.2 pprightpair ppcoeq.3 eqeq12d wph vs cv cD
    cmul co vt cv cE cmul co caddc co vs cv cM cmul co vt cv cN cmul co caddc
    co cF cO wph vs cv cD cM vt cv cE cN caddc ppcoeq.4 ppcoeq.5 pprightpair
    ppcoeq.6 eqeq12d anbi12d anbi2d ppwdual $.
$}

  ${
    $d s t ph $.
    $d s t B $.
    $d s t C $.
    $d s t D $.
    $d s t E $.
    ppsepx.1 $e |- ( ph -> B e. RR ) $.
    ppsepx.2 $e |- ( ph -> C e. RR ) $.
    ppsepx.3 $e |- ( ph -> B < 3 ) $.
    ppsepx.4 $e |- ( ph -> C < 3 ) $.
    $( Pull the failed test back along the coordinate equalities of the rays. $)
    ppsepx $p |- ( ph -> ( ( D = -u 2 /\ E = -u 2 ) -> -. E. s e. RR E. t e.
      RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. B ) + ( t x. E
      ) ) = 2 /\ ( ( s x. D ) + ( t x. C ) ) = 2 ) ) ) ) $=
      wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      vs cv cB cmul co vt cv c2 cneg cmul co caddc co c2 wceq vs cv c2 cneg
      cmul co vt cv cC cmul co caddc co c2 wceq wa wa vt cr wrex vs cr wrex wn
      cD c2 cneg wceq cE c2 cneg wceq wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs
      cv vt cv caddc co c1 wceq w3a vs cv cB cmul co vt cv cE cmul co caddc co
      c2 wceq vs cv cD cmul co vt cv cC cmul co caddc co c2 wceq wa wa vt cr
      wrex vs cr wrex wn wph vt cB cC vs ppsepx.1 ppsepx.2 ppsepx.3 ppsepx.4
      ppsepno cD c2 cneg wceq cE c2 cneg wceq wa cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cB cmul co vt cv cE cmul
      co caddc co c2 wceq vs cv cD cmul co vt cv cC cmul co caddc co c2 wceq wa
      wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cB cmul co vt cv c2 cneg cmul co caddc co c2
      wceq vs cv c2 cneg cmul co vt cv cC cmul co caddc co c2 wceq wa wa vt cr
      wrex vs cr wrex cD c2 cneg wceq cE c2 cneg wceq wa cc0 vs cv cle wbr cc0
      vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cB cmul co vt cv cE
      cmul co caddc co c2 wceq vs cv cD cmul co vt cv cC cmul co caddc co c2
      wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs
      cv vt cv caddc co c1 wceq w3a vs cv cB cmul co vt cv c2 cneg cmul co
      caddc co c2 wceq vs cv c2 cneg cmul co vt cv cC cmul co caddc co c2 wceq
      wa wa vt cr wrex vs cr wrex cD c2 cneg wceq cE c2 cneg wceq wa vt cB cE
      c2 cD cC c2 cB c2 cneg c2 c2 cneg cC c2 vs cD c2 cneg wceq cE c2 cneg
      wceq wa cB eqidd cD c2 cneg wceq cE c2 cneg wceq simpr cD c2 cneg wceq cE
      c2 cneg wceq wa c2 eqidd cD c2 cneg wceq cE c2 cneg wceq simpl cD c2 cneg
      wceq cE c2 cneg wceq wa cC eqidd cD c2 cneg wceq cE c2 cneg wceq wa c2
      eqidd ppcoeq biimpd con3d syl5com $.
  $}
