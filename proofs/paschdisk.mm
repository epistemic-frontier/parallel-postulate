${
  ppaschmat.1 $e |- ( ph -> S = A ) $.
  ppaschmat.2 $e |- ( ph -> T = B ) $.
$( Change the two coefficients of an affine witness by equality. $)
  ppaschmat $p |- ( ph -> ( ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Y ) ) ) = ( 1st ` Z ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Y ) ) ) = ( 2nd ` Z ) ) ) <-> ( ( 0 <_ A /\
    0 <_ B /\ ( A + B ) = 1 ) /\ ( ( ( A x. ( 1st ` X ) ) + ( B x. ( 1st ` Y
    ) ) ) = ( 1st ` Z ) /\ ( ( A x. ( 2nd ` X ) ) + ( B x. ( 2nd ` Y ) ) ) =
    ( 2nd ` Z ) ) ) ) ) $=
    wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cc0 cA cle
      wbr cc0 cB cle wbr cA cB caddc co c1 wceq w3a cS cX c1st cfv cmul co cT
      cY c1st cfv cmul co caddc co cZ c1st cfv wceq cS cX c2nd cfv cmul co cT
      cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa cA cX c1st cfv cmul co
      cB cY c1st cfv cmul co caddc co cZ c1st cfv wceq cA cX c2nd cfv cmul co
      cB cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wph cc0 cS cle wbr
      cc0 cA cle wbr cc0 cT cle wbr cc0 cB cle wbr cS cT caddc co c1 wceq cA
      cB caddc co c1 wceq wph cS cA cc0 cle ppaschmat.1 breq2d wph cT cB cc0
      cle ppaschmat.2 breq2d wph cS cT caddc co cA cB caddc co c1 wph cS cA
      cT cB caddc ppaschmat.1 ppaschmat.2 oveq12d eqeq1d 3anbi123d wph cS cX
      c1st cfv cmul co cT cY c1st cfv cmul co caddc co cZ c1st cfv wceq cA cX
      c1st cfv cmul co cB cY c1st cfv cmul co caddc co cZ c1st cfv wceq cS cX
      c2nd cfv cmul co cT cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq cA cX
      c2nd cfv cmul co cB cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq wph
      cS cX c1st cfv cmul co cT cY c1st cfv cmul co caddc co cA cX c1st cfv
      cmul co cB cY c1st cfv cmul co caddc co cZ c1st cfv wph cS cX c1st cfv
      cmul co cA cX c1st cfv cmul co cT cY c1st cfv cmul co cB cY c1st cfv
      cmul co caddc wph cS cA cX c1st cfv cmul ppaschmat.1 oveq1d wph cT cB
      cY c1st cfv cmul ppaschmat.2 oveq1d oveq12d eqeq1d wph cS cX c2nd cfv
      cmul co cT cY c2nd cfv cmul co caddc co cA cX c2nd cfv cmul co cB cY
      c2nd cfv cmul co caddc co cZ c2nd cfv wph cS cX c2nd cfv cmul co cA cX
      c2nd cfv cmul co cT cY c2nd cfv cmul co cB cY c2nd cfv cmul co caddc
      wph cS cA cX c2nd cfv cmul ppaschmat.1 oveq1d wph cT cB cY c2nd cfv
      cmul ppaschmat.2 oveq1d oveq12d eqeq1d anbi12d anbi12d $.
$}

${
  $d s t S $.
  $d s t T $.
  $d s t X $.
  $d s t Y $.
  $d s t Z $.
  ppaschins.1 $e |- ( ph -> S e. RR ) $.
  ppaschins.2 $e |- ( ph -> T e. RR ) $.
  ppaschins.3 $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Y ) ) ) = ( 1st ` Z ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Y ) ) ) = ( 2nd ` Z ) ) ) ) $.
$( Supply explicit real weights to the two existential quantifiers. $)
  ppaschins $p |- ( ph -> E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. ( 1st ` X ) ) + ( t x. ( 1st ` Y ) ) ) = ( 1st `
    Z ) /\ ( ( s x. ( 2nd ` X ) ) + ( t x. ( 2nd ` Y ) ) ) = ( 2nd ` Z ) ) )
    ) $=
    wph cS cr wcel cT cr wcel cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1
      wceq w3a cS cX c1st cfv cmul co cT cY c1st cfv cmul co caddc co cZ c1st
      cfv wceq cS cX c2nd cfv cmul co cT cY c2nd cfv cmul co caddc co cZ c2nd
      cfv wceq wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul co caddc
      co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex ppaschins.1
      ppaschins.2 ppaschins.3 cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul
      co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd
      cfv cmul co caddc co cZ c2nd cfv wceq wa wa cc0 cS cle wbr cc0 cT cle
      wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cY c1st cfv
      cmul co caddc co cZ c1st cfv wceq cS cX c2nd cfv cmul co cT cY c2nd cfv
      cmul co caddc co cZ c2nd cfv wceq wa wa cc0 cS cle wbr cc0 vt cv cle
      wbr cS vt cv caddc co c1 wceq w3a cS cX c1st cfv cmul co vt cv cY c1st
      cfv cmul co caddc co cZ c1st cfv wceq cS cX c2nd cfv cmul co vt cv cY
      c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa vs vt cS cT cr cr vs
      cv cS wceq cS vt cv vs cv vt cv cX cY cZ vs cv cS wceq id vs cv cS wceq
      vt cv eqidd ppaschmat vt cv cT wceq cS cT cS vt cv cX cY cZ vt cv cT
      wceq cS eqidd vt cv cT wceq id ppaschmat rspc2ev syl3anc $.
$}

${
  $d s t m n X $.
  $d s t m n Y $.
  $d s t m n Z $.
$( Separate two pairs of bound variables for the same interval operation. $)
  ppaschren $p |- ( E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) =
    1 ) /\ ( ( ( s x. ( 1st ` X ) ) + ( t x. ( 1st ` Y ) ) ) = ( 1st ` Z ) /\
    ( ( s x. ( 2nd ` X ) ) + ( t x. ( 2nd ` Y ) ) ) = ( 2nd ` Z ) ) ) <-> E.
    m e. RR E. n e. RR ( ( 0 <_ m /\ 0 <_ n /\ ( m + n ) = 1 ) /\ ( ( ( m x.
    ( 1st ` X ) ) + ( n x. ( 1st ` Y ) ) ) = ( 1st ` Z ) /\ ( ( m x. ( 2nd `
    X ) ) + ( n x. ( 2nd ` Y ) ) ) = ( 2nd ` Z ) ) ) ) $=
    cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv cX c1st cfv cmul co vt cv cY c1st cfv cmul co caddc co cZ c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co cZ
      c2nd cfv wceq wa wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv
      caddc co c1 wceq w3a vm cv cX c1st cfv cmul co vn cv cY c1st cfv cmul
      co caddc co cZ c1st cfv wceq vm cv cX c2nd cfv cmul co vn cv cY c2nd
      cfv cmul co caddc co cZ c2nd cfv wceq wa wa cc0 vm cv cle wbr cc0 vt cv
      cle wbr vm cv vt cv caddc co c1 wceq w3a vm cv cX c1st cfv cmul co vt
      cv cY c1st cfv cmul co caddc co cZ c1st cfv wceq vm cv cX c2nd cfv cmul
      co vt cv cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa vs vt vm
      vn cr cr vs cv vm cv wceq vm cv vt cv vs cv vt cv cX cY cZ vs cv vm cv
      wceq id vs cv vm cv wceq vt cv eqidd ppaschmat vt cv vn cv wceq vm cv
      vn cv vm cv vt cv cX cY cZ vt cv vn cv wceq vm cv eqidd vt cv vn cv
      wceq id ppaschmat cbvrex2vw $.
$}

${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j ph $.
  $d s t S $.
  $d s t T $.
  ppaschintro.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
    ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppaschintro.1 $e |- ( ph -> X e. P ) $.
  ppaschintro.2 $e |- ( ph -> Y e. P ) $.
  ppaschintro.3 $e |- ( ph -> Z e. P ) $.
  ppaschintro.4 $e |- ( ph -> P e. _V ) $.
  ppaschintro.5 $e |- ( ph -> S e. RR ) $.
  ppaschintro.6 $e |- ( ph -> T e. RR ) $.
  ppaschintro.7 $e |- ( ph -> ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) ) $.
  ppaschintro.8 $e |- ( ph -> ( ( S x. ( 1st ` X ) ) + ( T x. ( 1st ` Y ) ) )
    = ( 1st ` Z ) ) $.
  ppaschintro.9 $e |- ( ph -> ( ( S x. ( 2nd ` X ) ) + ( T x. ( 2nd ` Y ) ) )
    = ( 2nd ` Z ) ) $.
$( Prove interval membership by exhibiting the two weights. $)
  ppaschintro $p |- ( ph -> Z e. ( X I Y ) ) $=
    wph cZ cX cY cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul
      co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd
      cfv cmul co caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex wph
      vt cS cT cX cY cZ vs ppaschintro.5 ppaschintro.6 wph cc0 cS cle wbr cc0
      cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cY c1st
      cfv cmul co caddc co cZ c1st cfv wceq cS cX c2nd cfv cmul co cT cY c2nd
      cfv cmul co caddc co cZ c2nd cfv wceq wa ppaschintro.7 wph cS cX c1st
      cfv cmul co cT cY c1st cfv cmul co caddc co cZ c1st cfv wceq cS cX c2nd
      cfv cmul co cT cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq
      ppaschintro.8 ppaschintro.9 jca jca ppaschins wph vt cP vi vj vk cI cX
      cY cZ vs ppaschintro.i ppaschintro.1 ppaschintro.2 ppaschintro.3
      ppaschintro.4 ppitv mpbird $.
$}
