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
      cv cE cmul co caddc co cF wceq wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv cJ cmul co vt cv cK cmul co caddc
      co cL wceq vs cv cM cmul co vt cv cN cmul co caddc co cO wceq wa wa vs
      vt cr cr wph vs cv cA cmul co vt cv cB cmul co caddc co cC wceq vs cv cD
      cmul co vt cv cE cmul co caddc co cF wceq wa vs cv cJ cmul co vt cv cK
      cmul co caddc co cL wceq vs cv cM cmul co vt cv cN cmul co caddc co cO
      wceq wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a wph vs cv cA cmul co vt cv cB cmul co caddc co cC wceq vs cv cJ cmul
      co vt cv cK cmul co caddc co cL wceq vs cv cD cmul co vt cv cE cmul co
      caddc co cF wceq vs cv cM cmul co vt cv cN cmul co caddc co cO wceq wph
      vs cv cA cmul co vt cv cB cmul co caddc co vs cv cJ cmul co vt cv cK
      cmul co caddc co cC cL wph vs cv cA cJ vt cv cB cK caddc ppcoeq.1
      ppcoeq.2 pprightpair ppcoeq.3 eqeq12d wph vs cv cD cmul co vt cv cE cmul
      co caddc co vs cv cM cmul co vt cv cN cmul co caddc co cF cO wph vs cv
      cD cM vt cv cE cN caddc ppcoeq.4 ppcoeq.5 pprightpair ppcoeq.6 eqeq12d
      anbi12d anbi2d 2rexbidv $.
$}

${
  $d A v $.
  $d A w $.
  $d A x $.
  $d A y $.
  $d A z $.
  $d B v $.
  $d B w $.
  $d B x $.
  $d B y $.
  $d B z $.
  $d C v $.
  $d C w $.
  $d C x $.
  $d C y $.
  $d C z $.
  $d D v $.
  $d D w $.
  $d D x $.
  $d D y $.
  $d D z $.
  $d U v $.
  $d U w $.
  $d U x $.
  $d U y $.
  $d U z $.
  $d ph w $.
  $d ph x $.
  $d ph y $.
  $d ph z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  ppitvpair.1 $e |- P = ( z e. U , w e. U |-> { v e. U | E. x e. RR E. y e. RR
    ( ( 0 <_ x /\ 0 <_ y /\ ( x + y ) = 1 ) /\ ( ( ( x x. ( 1st ` z ) ) + ( y
    x. ( 1st ` w ) ) ) = ( 1st ` v ) /\ ( ( x x. ( 2nd ` z ) ) + ( y x. ( 2nd
    ` w ) ) ) = ( 2nd ` v ) ) ) } ) $.
  ppitvpair.2 $e |- ( ph -> C e. U ) $.
  ppitvpair.3 $e |- ( ph -> D e. U ) $.
  ppitvpair.4 $e |- ( ph -> <. A , B >. e. U ) $.
  ppitvpair.5 $e |- ( ph -> U e. _V ) $.
  ppitvpair.6 $e |- ( ph -> ( 1st ` C ) = Q ) $.
  ppitvpair.7 $e |- ( ph -> ( 1st ` D ) = R ) $.
  ppitvpair.8 $e |- ( ph -> ( 1st ` <. A , B >. ) = A ) $.
  ppitvpair.9 $e |- ( ph -> ( 2nd ` C ) = S ) $.
  ppitvpair.10 $e |- ( ph -> ( 2nd ` D ) = T ) $.
  ppitvpair.11 $e |- ( ph -> ( 2nd ` <. A , B >. ) = B ) $.
  $( Read both coordinates of an interval with one pair of weights. $)
  ppitvpair $p |- ( ph -> ( <. A , B >. e. ( C P D ) <-> E. x e. RR E. y e. RR
    ( ( 0 <_ x /\ 0 <_ y /\ ( x + y ) = 1 ) /\ ( ( ( x x. Q ) + ( y x. R ) ) =
    A /\ ( ( x x. S ) + ( y x. T ) ) = B ) ) ) ) $=
    wph cA cB cop cC cD cP co wcel cc0 vx cv cle wbr cc0 vy cv cle wbr vx cv
      vy cv caddc co c1 wceq w3a vx cv cC c1st cfv cmul co vy cv cD c1st cfv
      cmul co caddc co cA cB cop c1st cfv wceq vx cv cC c2nd cfv cmul co vy cv
      cD c2nd cfv cmul co caddc co cA cB cop c2nd cfv wceq wa wa vy cr wrex vx
      cr wrex cc0 vx cv cle wbr cc0 vy cv cle wbr vx cv vy cv caddc co c1 wceq
      w3a vx cv cQ cmul co vy cv cR cmul co caddc co cA wceq vx cv cS cmul co
      vy cv cT cmul co caddc co cB wceq wa wa vy cr wrex vx cr wrex wph vy cU
      vz vw vv cP cC cD cA cB cop vx ppitvpair.1 ppitvpair.2 ppitvpair.3
      ppitvpair.4 ppitvpair.5 ppitv wph vy cC c1st cfv cD c1st cfv cA cB cop
      c1st cfv cC c2nd cfv cD c2nd cfv cA cB cop c2nd cfv cQ cR cA cS cT cB vx
      ppitvpair.6 ppitvpair.7 ppitvpair.8 ppitvpair.9 ppitvpair.10
      ppitvpair.11 ppcoeq bitrd $.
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
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv c2 cmul
      co caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc co cc0
      wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs
      cv vt cv caddc co c1 wceq w3a vs cv c2 cneg cmul co vt cv c2 cmul co
      caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc co cc0
      wceq wa wa vt cr wrex vs cr wrex wtru vt vs ppweights1 a1i wtru vs vt vi
      vj vk cc0 cc0 c2 cneg c2 cneg cop c2 c2 cop cI c2 cneg c2 c2 cneg c2 cP
      ppmid.i c2 cneg c2 cneg cop cP wcel wtru vx vy cP ppmid.p ppdiskpx a1i
      c2 c2 cop cP wcel wtru vx vy cP ppmid.p ppdiskpv a1i cc0 cc0 cop cP wcel
      wtru vx vy cP ppmid.p ppdiskpu a1i cP cvv wcel wtru vx vy cP ppmid.p
      ppdiskex a1i c2 cneg c2 cneg cop c1st cfv c2 cneg wceq wtru ppdiskx1 a1i
      c2 c2 cop c1st cfv c2 wceq wtru ppdiskv1 a1i cc0 cc0 cop c1st cfv cc0
      wceq wtru ppdisku1 a1i c2 cneg c2 cneg cop c2nd cfv c2 cneg wceq wtru
      ppdiskx2 a1i c2 c2 cop c2nd cfv c2 wceq wtru ppdiskv2 a1i cc0 cc0 cop
      c2nd cfv cc0 wceq wtru ppdisku2 a1i ppitvpair mpbird mptru $.
$( The centre belongs to this diagonal of the square in the disk. $)
  ppmid2 $p |- <. 0 , 0 >. e. ( <. 2 , -u 2 >. I <. -u 2 , 2 >. ) $=
    cc0 cc0 cop c2 c2 cneg cop c2 cneg c2 cop cI co wcel wtru cc0 cc0 cop c2
      c2 cneg cop c2 cneg c2 cop cI co wcel cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv c2 cmul co vt cv c2 cneg cmul
      co caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc co cc0
      wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs
      cv vt cv caddc co c1 wceq w3a vs cv c2 cmul co vt cv c2 cneg cmul co
      caddc co cc0 wceq vs cv c2 cneg cmul co vt cv c2 cmul co caddc co cc0
      wceq wa wa vt cr wrex vs cr wrex wtru vt vs ppweights2 a1i wtru vs vt vi
      vj vk cc0 cc0 c2 c2 cneg cop c2 cneg c2 cop cI c2 c2 cneg c2 cneg c2 cP
      ppmid.i c2 c2 cneg cop cP wcel wtru vx vy cP ppmid.p ppdiskpy a1i c2
      cneg c2 cop cP wcel wtru vx vy cP ppmid.p ppdiskpz a1i cc0 cc0 cop cP
      wcel wtru vx vy cP ppmid.p ppdiskpu a1i cP cvv wcel wtru vx vy cP
      ppmid.p ppdiskex a1i c2 c2 cneg cop c1st cfv c2 wceq wtru ppdisky1 a1i
      c2 cneg c2 cop c1st cfv c2 cneg wceq wtru ppdiskz1 a1i cc0 cc0 cop c1st
      cfv cc0 wceq wtru ppdisku1 a1i c2 c2 cneg cop c2nd cfv c2 cneg wceq wtru
      ppdisky2 a1i c2 cneg c2 cop c2nd cfv c2 wceq wtru ppdiskz2 a1i cc0 cc0
      cop c2nd cfv cc0 wceq wtru ppdisku2 a1i ppitvpair mpbird mptru $.
$}
