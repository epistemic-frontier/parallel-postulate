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
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      vs cv cA cmul co vt cv cB cmul co caddc co cC wceq vs cv cD cmul co vt
      cv cE cmul co caddc co cF wceq wa wa cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cJ cmul co vt cv cK cmul co
      caddc co cL wceq vs cv cM cmul co vt cv cN cmul co caddc co cO wceq wa
      wa vs vt cr cr wph vs cv cA cmul co vt cv cB cmul co caddc co cC wceq
      vs cv cD cmul co vt cv cE cmul co caddc co cF wceq wa vs cv cJ cmul co
      vt cv cK cmul co caddc co cL wceq vs cv cM cmul co vt cv cN cmul co
      caddc co cO wceq wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a wph vs cv cA cmul co vt cv cB cmul co caddc co cC
      wceq vs cv cJ cmul co vt cv cK cmul co caddc co cL wceq vs cv cD cmul
      co vt cv cE cmul co caddc co cF wceq vs cv cM cmul co vt cv cN cmul co
      caddc co cO wceq wph vs cv cA cmul co vt cv cB cmul co caddc co vs cv
      cJ cmul co vt cv cK cmul co caddc co cC cL wph vs cv cA cmul co vs cv
      cJ cmul co vt cv cB cmul co vt cv cK cmul co caddc wph cA cJ vs cv cmul
      ppcoeq.1 oveq2d wph cB cK vt cv cmul ppcoeq.2 oveq2d oveq12d ppcoeq.3
      eqeq12d wph vs cv cD cmul co vt cv cE cmul co caddc co vs cv cM cmul co
      vt cv cN cmul co caddc co cF cO wph vs cv cD cmul co vs cv cM cmul co
      vt cv cE cmul co vt cv cN cmul co caddc wph cD cM vs cv cmul ppcoeq.4
      oveq2d wph cE cN vt cv cmul ppcoeq.5 oveq2d oveq12d ppcoeq.6 eqeq12d
      anbi12d anbi2d 2rexbidv $.
$}

${
  $d x y i j k s t $.
  $d i j k s t P $.
  ppmid.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y
    ^ 2 ) ) < 9 ) } $.
  ppmid.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( The centre belongs to this diagonal of the square in the disk. $)
  ppmid1 $p |- <. 0 , 0 >. e. ( <. -u 2 , -u 2 >. I <. 2 , 2 >. ) $=
    cc0 cc0 cop c2 cneg c2 cneg cop c2 c2 cop cI co wcel wtru cc0 cc0 cop c2
      cneg c2 cneg cop c2 c2 cop cI co wcel cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv c2
      cmul co caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc
      co cc0 wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv c2
      cmul co caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc
      co cc0 wceq wa wa vt cr wrex vs cr wrex wtru vt vs ppweights1 a1i wtru
      cc0 cc0 cop c2 cneg c2 cneg cop c2 c2 cop cI co wcel cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg c2
      cneg cop c1st cfv cmul co vt cv c2 c2 cop c1st cfv cmul co caddc co cc0
      cc0 cop c1st cfv wceq vs cv c2 cneg c2 cneg cop c2nd cfv cmul co vt cv
      c2 c2 cop c2nd cfv cmul co caddc co cc0 cc0 cop c2nd cfv wceq wa wa vt
      cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv c2 cmul co caddc co
      cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc co cc0 wceq wa wa
      vt cr wrex vs cr wrex wtru vt cP vi vj vk cI c2 cneg c2 cneg cop c2 c2
      cop cc0 cc0 cop vs ppmid.i c2 cneg c2 cneg cop cP wcel wtru vx vy cP
      ppmid.p ppdiskpx a1i c2 c2 cop cP wcel wtru vx vy cP ppmid.p ppdiskpv
      a1i cc0 cc0 cop cP wcel wtru vx vy cP ppmid.p ppdiskpu a1i cP cvv wcel
      wtru vx vy cP ppmid.p ppdiskex a1i ppitv wtru vt c2 cneg c2 cneg cop
      c1st cfv c2 c2 cop c1st cfv cc0 cc0 cop c1st cfv c2 cneg c2 cneg cop
      c2nd cfv c2 c2 cop c2nd cfv cc0 cc0 cop c2nd cfv c2 cneg c2 cc0 c2 cneg
      c2 cc0 vs c2 cneg c2 cneg cop c1st cfv c2 cneg wceq wtru ppdiskx1 a1i
      c2 c2 cop c1st cfv c2 wceq wtru ppdiskv1 a1i cc0 cc0 cop c1st cfv cc0
      wceq wtru ppdisku1 a1i c2 cneg c2 cneg cop c2nd cfv c2 cneg wceq wtru
      ppdiskx2 a1i c2 c2 cop c2nd cfv c2 wceq wtru ppdiskv2 a1i cc0 cc0 cop
      c2nd cfv cc0 wceq wtru ppdisku2 a1i ppcoeq bitrd mpbird mptru $.
$( The centre belongs to this diagonal of the square in the disk. $)
  ppmid2 $p |- <. 0 , 0 >. e. ( <. 2 , -u 2 >. I <. -u 2 , 2 >. ) $=
    cc0 cc0 cop c2 c2 cneg cop c2 cneg c2 cop cI co wcel wtru cc0 cc0 cop c2
      c2 cneg cop c2 cneg c2 cop cI co wcel cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cmul co vt cv c2 cneg
      cmul co caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc
      co cc0 wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cmul co vt cv c2 cneg
      cmul co caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc
      co cc0 wceq wa wa vt cr wrex vs cr wrex wtru vt vs ppweights2 a1i wtru
      cc0 cc0 cop c2 c2 cneg cop c2 cneg c2 cop cI co wcel cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 c2 cneg cop
      c1st cfv cmul co vt cv c2 cneg c2 cop c1st cfv cmul co caddc co cc0 cc0
      cop c1st cfv wceq vs cv c2 c2 cneg cop c2nd cfv cmul co vt cv c2 cneg
      c2 cop c2nd cfv cmul co caddc co cc0 cc0 cop c2nd cfv wceq wa wa vt cr
      wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a vs cv c2 cmul co vt cv c2 cneg cmul co caddc co cc0 wceq
      vs cv c2 cneg cmul co vt cv c2 cmul co caddc co cc0 wceq wa wa vt cr
      wrex vs cr wrex wtru vt cP vi vj vk cI c2 c2 cneg cop c2 cneg c2 cop
      cc0 cc0 cop vs ppmid.i c2 c2 cneg cop cP wcel wtru vx vy cP ppmid.p
      ppdiskpy a1i c2 cneg c2 cop cP wcel wtru vx vy cP ppmid.p ppdiskpz a1i
      cc0 cc0 cop cP wcel wtru vx vy cP ppmid.p ppdiskpu a1i cP cvv wcel wtru
      vx vy cP ppmid.p ppdiskex a1i ppitv wtru vt c2 c2 cneg cop c1st cfv c2
      cneg c2 cop c1st cfv cc0 cc0 cop c1st cfv c2 c2 cneg cop c2nd cfv c2
      cneg c2 cop c2nd cfv cc0 cc0 cop c2nd cfv c2 c2 cneg cc0 c2 cneg c2 cc0
      vs c2 c2 cneg cop c1st cfv c2 wceq wtru ppdisky1 a1i c2 cneg c2 cop
      c1st cfv c2 cneg wceq wtru ppdiskz1 a1i cc0 cc0 cop c1st cfv cc0 wceq
      wtru ppdisku1 a1i c2 c2 cneg cop c2nd cfv c2 cneg wceq wtru ppdisky2
      a1i c2 cneg c2 cop c2nd cfv c2 wceq wtru ppdiskz2 a1i cc0 cc0 cop c2nd
      cfv cc0 wceq wtru ppdisku2 a1i ppcoeq bitrd mpbird mptru $.
$}
