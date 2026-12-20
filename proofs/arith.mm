  ${
    ppseple.1 $e |- ( ph -> B e. RR ) $.
    ppseple.2 $e |- ( ph -> S e. RR ) $.
    ppseple.3 $e |- ( ph -> T e. RR ) $.
    ppseple.4 $e |- ( ph -> B < 3 ) $.
    ppseple.5 $e |- ( ph -> 0 <_ S ) $.
    ppseple.6 $e |- ( ph -> 0 <_ T ) $.
    $( Bound one affine coordinate. The second summand is nonpositive even at
       a zero weight. $)
    ppseple $p |- ( ph -> ( ( S x. B ) + ( T x. -u 2 ) ) <_ ( S x. 3 ) ) $=
      wph cS cB cmul co cT c2 cneg cmul co caddc co cS c3 cmul co cc0 caddc co
      cS c3 cmul co cle wph cS cB cmul co cT c2 cneg cmul co cS c3 cmul co cc0
      wph cS cB ppseple.2 ppseple.1 remulcld wph cT c2 cneg ppseple.3 wph c2
      c2 cr wcel wph 2re a1i renegcld remulcld wph cS c3 ppseple.2 c3 cr wcel
      wph 3re a1i remulcld wph 0red wph cB c3 cS ppseple.1 c3 cr wcel wph 3re
      a1i ppseple.2 ppseple.5 wph cB c3 ppseple.1 c3 cr wcel wph 3re a1i
      ppseple.4 ltled lemul2ad wph cT c2 cneg cmul co cT cc0 cmul co cc0 cle
      wph c2 cneg cc0 cT wph c2 c2 cr wcel wph 2re a1i renegcld wph 0red
      ppseple.3 ppseple.6 wph cc0 c2 cle wbr c2 cneg cc0 cle wbr wph cc0 c2
      wph 0red c2 cr wcel wph 2re a1i cc0 c2 clt wbr wph 2pos a1i ltled wph c2
      c2 cr wcel wph 2re a1i le0neg2d mpbid lemul2ad wph cT wph cT ppseple.3
      recnd mul01d breqtrd le2addd wph cS c3 cmul co wph cS c3 cmul co wph cS
      c3 ppseple.2 c3 cr wcel wph 3re a1i remulcld recnd addridd breqtrd $.
  $}

  ${
    ppaddswap.1 $e |- ( ph -> A e. CC ) $.
    ppaddswap.2 $e |- ( ph -> B e. CC ) $.
    $( Apply the commutative law to the joint domain test. Each domain proof
       occurs once when the inference is unfolded. $)
    ppaddswap $p |- ( ph -> ( A + B ) = ( B + A ) ) $=
      wph cA cc wcel cB cc wcel cA cB caddc co cB cA caddc co wceq ppaddswap.1
      ppaddswap.2 cA cB addcom syl2anc $.
  $}

  ${
    ppsepsum.1 $e |- ( ph -> B e. RR ) $.
    ppsepsum.2 $e |- ( ph -> C e. RR ) $.
    ppsepsum.3 $e |- ( ph -> S e. RR ) $.
    ppsepsum.4 $e |- ( ph -> T e. RR ) $.
    ppsepsum.5 $e |- ( ph -> B < 3 ) $.
    ppsepsum.6 $e |- ( ph -> C < 3 ) $.
    ppsepsum.7 $e |- ( ph -> 0 <_ S ) $.
    ppsepsum.8 $e |- ( ph -> 0 <_ T ) $.
    ppsepsum.9 $e |- ( ph -> ( S + T ) = 1 ) $.
    $( The normal ( 1 , 1 ) supports a strict separator. For any convex
       weights, the sum of the two coordinates is at most 3. $)
    ppsepsum $p |- ( ph -> ( ( ( S x. B ) + ( T x. -u 2 ) ) + ( ( S x. -u 2 )
      + ( T x. C ) ) ) <_ 3 ) $=
      wph cS cB cmul co cT c2 cneg cmul co caddc co cS c2 cneg cmul co cT cC
      cmul co caddc co caddc co cS c3 cmul co cT c3 cmul co caddc co c3 cle
      wph cS cB cmul co cT c2 cneg cmul co caddc co cS c2 cneg cmul co cT cC
      cmul co caddc co cS c3 cmul co cT c3 cmul co wph cS cB cmul co cT c2
      cneg cmul co wph cS cB ppsepsum.3 ppsepsum.1 remulcld wph cT c2 cneg
      ppsepsum.4 wph c2 c2 cr wcel wph 2re a1i renegcld remulcld readdcld wph
      cS c2 cneg cmul co cT cC cmul co wph cS c2 cneg ppsepsum.3 wph c2 c2 cr
      wcel wph 2re a1i renegcld remulcld wph cT cC ppsepsum.4 ppsepsum.2
      remulcld readdcld wph cS c3 ppsepsum.3 c3 cr wcel wph 3re a1i remulcld
      wph cT c3 ppsepsum.4 c3 cr wcel wph 3re a1i remulcld wph cB cS cT
      ppsepsum.1 ppsepsum.3 ppsepsum.4 ppsepsum.5 ppsepsum.7 ppsepsum.8
      ppseple wph cS c2 cneg cmul co cT cC cmul co caddc co cT cC cmul co cS
      c2 cneg cmul co caddc co cT c3 cmul co cle wph cS c2 cneg cmul co cT cC
      cmul co wph cS c2 cneg cmul co wph cS c2 cneg ppsepsum.3 wph c2 c2 cr
      wcel wph 2re a1i renegcld remulcld recnd wph cT cC cmul co wph cT cC
      ppsepsum.4 ppsepsum.2 remulcld recnd ppaddswap wph cC cT cS ppsepsum.2
      ppsepsum.4 ppsepsum.3 ppsepsum.6 ppsepsum.8 ppsepsum.7 ppseple eqbrtrd
      le2addd wph cS cT caddc co c3 cmul co cS c3 cmul co cT c3 cmul co caddc
      co c3 wph cS cT c3 wph cS ppsepsum.3 recnd wph cT ppsepsum.4 recnd c3 cc
      wcel wph 3cn a1i adddird wph cS cT caddc co c3 cmul co c1 c3 cmul co c3
      wph cS cT caddc co c1 c3 cmul ppsepsum.9 oveq1d wph c3 c3 cc wcel wph
      3cn a1i mullidd eqtrd eqtr3d breqtrd $.
  $}

${
  ppwall.1 $e |- ( ph -> ( A + B ) <_ 3 ) $.
  $( A single upper bound on the sum excludes the opposite corner. $)
  ppwall $p |- ( ph -> -. ( A = 2 /\ B = 2 ) ) $=
    cA c2 wceq cB c2 wceq wa cA cB caddc co c3 cle wbr wph cA c2 wceq cB c2
      wceq wa cA cB caddc co c3 cle wbr c4 c3 cle wbr c3 c4 clt wbr c4 c3 cle
      wbr wn 3lt4 c3 c4 3re 4re ltnlei mpbi cA c2 wceq cB c2 wceq wa cA cB
      caddc co c4 c3 cle cA c2 wceq cB c2 wceq wa cA cB caddc co c2 c2 caddc
      co c4 cA c2 cB c2 caddc oveq12 2p2e4 eqtrdi breq1d mtbiri ppwall.1 nsyl3
      $.
$}

  ${
    ppsep.1 $e |- ( ph -> B e. RR ) $.
    ppsep.2 $e |- ( ph -> C e. RR ) $.
    ppsep.3 $e |- ( ph -> S e. RR ) $.
    ppsep.4 $e |- ( ph -> T e. RR ) $.
    ppsep.5 $e |- ( ph -> B < 3 ) $.
    ppsep.6 $e |- ( ph -> C < 3 ) $.
    ppsep.7 $e |- ( ph -> 0 <_ S ) $.
    ppsep.8 $e |- ( ph -> 0 <_ T ) $.
    ppsep.9 $e |- ( ph -> ( S + T ) = 1 ) $.
    $( A convex combination of ( B , -2 ) and ( -2 , C ) cannot equal ( 2 , 2
       ) when the free real coordinates are both below 3. Coordinates are
       scaled by 3 relative to the unit disc. $)
    ppsep $p |- ( ph -> -. ( ( ( S x. B ) + ( T x. -u 2 ) ) = 2 /\ ( ( S x. -u
      2 ) + ( T x. C ) ) = 2 ) ) $=
    wph cS cB cmul co cT c2 cneg cmul co caddc co cS c2 cneg cmul co cT cC
      cmul co caddc co wph cB cC cS cT ppsep.1 ppsep.2 ppsep.3 ppsep.4 ppsep.5
      ppsep.6 ppsep.7 ppsep.8 ppsep.9 ppsepsum ppwall $.
  $}

  ${
    $d s t $.
    $d s ph $.
    $d t ph $.
    $d s B $.
    $d s C $.
    $d t B $.
    $d t C $.
    ppsepno.1 $e |- ( ph -> B e. RR ) $.
    ppsepno.2 $e |- ( ph -> C e. RR ) $.
    ppsepno.3 $e |- ( ph -> B < 3 ) $.
    ppsepno.4 $e |- ( ph -> C < 3 ) $.
    $( No real barycentric weights reach the opposite corner. Both endpoints
       of the weight interval are included. $)
    ppsepno $p |- ( ph -> -. E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s
      + t ) = 1 ) /\ ( ( ( s x. B ) + ( t x. -u 2 ) ) = 2 /\ ( ( s x. -u 2 ) +
      ( t x. C ) ) = 2 ) ) ) $=
      wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      vs cv cB cmul co vt cv c2 cneg cmul co caddc co c2 wceq vs cv c2 cneg
      cmul co vt cv cC cmul co caddc co c2 wceq wa wa vt cr wrex vs cr wph vs
      cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cB cmul co vt cv c2 cneg cmul co caddc co c2 wceq vs
      cv c2 cneg cmul co vt cv cC cmul co caddc co c2 wceq wa wa vt cr wph vs
      cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv
      vt cv caddc co c1 wceq w3a vs cv cB cmul co vt cv c2 cneg cmul co caddc
      co c2 wceq vs cv c2 cneg cmul co vt cv cC cmul co caddc co c2 wceq wa wa
      wn wi wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a wa vs cv cB cmul co vt cv c2
      cneg cmul co caddc co c2 wceq vs cv c2 cneg cmul co vt cv cC cmul co
      caddc co c2 wceq wa wn wi wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a wa cB cC
      vs cv vt cv wph cB cr wcel vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a ppsepno.1 ad3antrrr
      wph cC cr wcel vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a ppsepno.2 ad3antrrr wph vs cv
      cr wcel wa vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a wph vs cv cr wcel simpr ad2antrr
      wph vs cv cr wcel wa vt cv cr wcel wa vt cv cr wcel cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a wph vs cv cr wcel wa
      vt cv cr wcel simpr adantr wph cB c3 clt wbr vs cv cr wcel vt cv cr wcel
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      ppsepno.3 ad3antrrr wph cC c3 clt wbr vs cv cr wcel vt cv cr wcel cc0 vs
      cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a ppsepno.4
      ad3antrrr wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq simpr1 wph vs cv cr wcel wa vt
      cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq simpr2 wph vs cv cr wcel wa vt cv cr wcel wa cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq simpr3 ppsep wph vs cv cr
      wcel wa vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cB cmul co vt cv c2 cneg cmul co caddc co c2
      wceq vs cv c2 cneg cmul co vt cv cC cmul co caddc co c2 wceq wa nan
      mpbir nrexdv nrexdv $.
  $}
