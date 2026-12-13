$( Common witnesses for the two affine equations of a midpoint.
   No extra assumptions about the domain are required here. $)
${
  $d s t $.
  ${
    $d s t A $.  $d s t B $.  $d s t C $.
    $d s t D $.  $d s t E $.  $d s t F $.
    ppweightex.1 $e |- ( 0 <_ ( 1 / 2 ) /\ 0 <_ ( 1 / 2 ) /\
        ( ( 1 / 2 ) + ( 1 / 2 ) ) = 1 ) $.
    ppweightex.2 $e |- ( ( ( 1 / 2 ) x. A ) + ( ( 1 / 2 ) x. B ) ) = C $.
    ppweightex.3 $e |- ( ( ( 1 / 2 ) x. D ) + ( ( 1 / 2 ) x. E ) ) = F $.
    $( Use restricted existential introduction twice, keeping the
       same weights for both coordinates. $)
    ppweightex $p |- E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\
        ( ( ( s x. A ) + ( t x. B ) ) = C /\
          ( ( s x. D ) + ( t x. E ) ) = F ) ) $=
    c1 c2 cdiv co cr wcel c1 c2 cdiv co cr wcel cc0 c1 c2 cdiv co cle wbr cc0
    c1 c2 cdiv co cle wbr c1 c2 cdiv co c1 c2 cdiv co caddc co c1 wceq w3a c1
    c2 cdiv co cA cmul co c1 c2 cdiv co cB cmul co caddc co cC wceq c1 c2
    cdiv co cD cmul co c1 c2 cdiv co cE cmul co caddc co cF wceq wa wa cc0 vs
    cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cA
    cmul co vt cv cB cmul co caddc co cC wceq vs cv cD cmul co vt cv cE cmul
    co caddc co cF wceq wa wa vt cr wrex vs cr wrex halfre halfre cc0 c1 c2
    cdiv co cle wbr cc0 c1 c2 cdiv co cle wbr c1 c2 cdiv co c1 c2 cdiv co
    caddc co c1 wceq w3a c1 c2 cdiv co cA cmul co c1 c2 cdiv co cB cmul co
    caddc co cC wceq c1 c2 cdiv co cD cmul co c1 c2 cdiv co cE cmul co caddc
    co cF wceq wa ppweightex.1 c1 c2 cdiv co cA cmul co c1 c2 cdiv co cB cmul
    co caddc co cC wceq c1 c2 cdiv co cD cmul co c1 c2 cdiv co cE cmul co
    caddc co cF wceq ppweightex.2 ppweightex.3 pm3.2i pm3.2i cc0 vs cv cle
    wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cA cmul co
    vt cv cB cmul co caddc co cC wceq vs cv cD cmul co vt cv cE cmul co caddc
    co cF wceq wa wa cc0 c1 c2 cdiv co cle wbr cc0 c1 c2 cdiv co cle wbr c1
    c2 cdiv co c1 c2 cdiv co caddc co c1 wceq w3a c1 c2 cdiv co cA cmul co c1
    c2 cdiv co cB cmul co caddc co cC wceq c1 c2 cdiv co cD cmul co c1 c2
    cdiv co cE cmul co caddc co cF wceq wa wa cc0 c1 c2 cdiv co cle wbr cc0
    vt cv cle wbr c1 c2 cdiv co vt cv caddc co c1 wceq w3a c1 c2 cdiv co cA
    cmul co vt cv cB cmul co caddc co cC wceq c1 c2 cdiv co cD cmul co vt cv
    cE cmul co caddc co cF wceq wa wa vs vt c1 c2 cdiv co c1 c2 cdiv co cr cr
    vs cv c1 c2 cdiv co wceq cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
    caddc co c1 wceq w3a cc0 c1 c2 cdiv co cle wbr cc0 vt cv cle wbr c1 c2
    cdiv co vt cv caddc co c1 wceq w3a vs cv cA cmul co vt cv cB cmul co
    caddc co cC wceq vs cv cD cmul co vt cv cE cmul co caddc co cF wceq wa c1
    c2 cdiv co cA cmul co vt cv cB cmul co caddc co cC wceq c1 c2 cdiv co cD
    cmul co vt cv cE cmul co caddc co cF wceq wa vs cv c1 c2 cdiv co wceq cc0
    vs cv cle wbr cc0 c1 c2 cdiv co cle wbr cc0 vt cv cle wbr cc0 vt cv cle
    wbr vs cv vt cv caddc co c1 wceq c1 c2 cdiv co vt cv caddc co c1 wceq vs
    cv c1 c2 cdiv co cc0 cle breq2 vs cv c1 c2 cdiv co wceq cc0 vt cv cle wbr
    biidd vs cv c1 c2 cdiv co wceq vs cv vt cv caddc co c1 c2 cdiv co vt cv
    caddc co c1 vs cv c1 c2 cdiv co vt cv caddc oveq1 eqeq1d 3anbi123d vs cv
    c1 c2 cdiv co wceq vs cv cA cmul co vt cv cB cmul co caddc co cC wceq c1
    c2 cdiv co cA cmul co vt cv cB cmul co caddc co cC wceq vs cv cD cmul co
    vt cv cE cmul co caddc co cF wceq c1 c2 cdiv co cD cmul co vt cv cE cmul
    co caddc co cF wceq vs cv c1 c2 cdiv co wceq vs cv cA cmul co vt cv cB
    cmul co caddc co c1 c2 cdiv co cA cmul co vt cv cB cmul co caddc co cC vs
    cv c1 c2 cdiv co wceq vs cv cA cmul co c1 c2 cdiv co cA cmul co vt cv cB
    cmul co caddc vs cv c1 c2 cdiv co cA cmul oveq1 oveq1d eqeq1d vs cv c1 c2
    cdiv co wceq vs cv cD cmul co vt cv cE cmul co caddc co c1 c2 cdiv co cD
    cmul co vt cv cE cmul co caddc co cF vs cv c1 c2 cdiv co wceq vs cv cD
    cmul co c1 c2 cdiv co cD cmul co vt cv cE cmul co caddc vs cv c1 c2 cdiv
    co cD cmul oveq1 oveq1d eqeq1d anbi12d anbi12d vt cv c1 c2 cdiv co wceq
    cc0 c1 c2 cdiv co cle wbr cc0 vt cv cle wbr c1 c2 cdiv co vt cv caddc co
    c1 wceq w3a cc0 c1 c2 cdiv co cle wbr cc0 c1 c2 cdiv co cle wbr c1 c2
    cdiv co c1 c2 cdiv co caddc co c1 wceq w3a c1 c2 cdiv co cA cmul co vt cv
    cB cmul co caddc co cC wceq c1 c2 cdiv co cD cmul co vt cv cE cmul co
    caddc co cF wceq wa c1 c2 cdiv co cA cmul co c1 c2 cdiv co cB cmul co
    caddc co cC wceq c1 c2 cdiv co cD cmul co c1 c2 cdiv co cE cmul co caddc
    co cF wceq wa vt cv c1 c2 cdiv co wceq cc0 c1 c2 cdiv co cle wbr cc0 c1
    c2 cdiv co cle wbr cc0 vt cv cle wbr cc0 c1 c2 cdiv co cle wbr c1 c2 cdiv
    co vt cv caddc co c1 wceq c1 c2 cdiv co c1 c2 cdiv co caddc co c1 wceq vt
    cv c1 c2 cdiv co wceq cc0 c1 c2 cdiv co cle wbr biidd vt cv c1 c2 cdiv co
    cc0 cle breq2 vt cv c1 c2 cdiv co wceq c1 c2 cdiv co vt cv caddc co c1 c2
    cdiv co c1 c2 cdiv co caddc co c1 vt cv c1 c2 cdiv co c1 c2 cdiv co caddc
    oveq2 eqeq1d 3anbi123d vt cv c1 c2 cdiv co wceq c1 c2 cdiv co cA cmul co
    vt cv cB cmul co caddc co cC wceq c1 c2 cdiv co cA cmul co c1 c2 cdiv co
    cB cmul co caddc co cC wceq c1 c2 cdiv co cD cmul co vt cv cE cmul co
    caddc co cF wceq c1 c2 cdiv co cD cmul co c1 c2 cdiv co cE cmul co caddc
    co cF wceq vt cv c1 c2 cdiv co wceq c1 c2 cdiv co cA cmul co vt cv cB
    cmul co caddc co c1 c2 cdiv co cA cmul co c1 c2 cdiv co cB cmul co caddc
    co cC vt cv c1 c2 cdiv co wceq vt cv cB cmul co c1 c2 cdiv co cB cmul co
    c1 c2 cdiv co cA cmul co caddc vt cv c1 c2 cdiv co cB cmul oveq1 oveq2d
    eqeq1d vt cv c1 c2 cdiv co wceq c1 c2 cdiv co cD cmul co vt cv cE cmul co
    caddc co c1 c2 cdiv co cD cmul co c1 c2 cdiv co cE cmul co caddc co cF vt
    cv c1 c2 cdiv co wceq vt cv cE cmul co c1 c2 cdiv co cE cmul co c1 c2
    cdiv co cD cmul co caddc vt cv c1 c2 cdiv co cE cmul oveq1 oveq2d eqeq1d
    anbi12d anbi12d rspc2ev mp3an $.
  $}

  $( Diagonal 1 of the scaled square passes through the origin. $)
  ppweights1 $p |- E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\
        ( ( ( s x. -u 2 ) + ( t x. 2 ) ) = 0 /\
          ( ( s x. -u 2 ) + ( t x. 2 ) ) = 0 ) ) $=
    vt c2 cneg c2 cc0 c2 cneg c2 cc0 vs ppflathalf ppflatmidnp ppflatmidnp
    ppweightex $.

  $( Diagonal 2 of the scaled square passes through the origin. $)
  ppweights2 $p |- E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\
        ( ( ( s x. 2 ) + ( t x. -u 2 ) ) = 0 /\
          ( ( s x. -u 2 ) + ( t x. 2 ) ) = 0 ) ) $=
    vt c2 c2 cneg cc0 c2 cneg c2 cc0 vs ppflathalf ppflatmidpn ppflatmidnp
    ppweightex $.
$}
