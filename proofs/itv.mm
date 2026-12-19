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
    $d s t ph $.
    ppitveq.1 $e |- ( ph -> A = D ) $.
    ppitveq.2 $e |- ( ph -> B = E ) $.
    ppitveq.3 $e |- ( ph -> C = F ) $.
    $( Equality of the three points preserves the affine interval predicate.
      $)
    ppitveq $p |- ( ph -> ( E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s
      + t ) = 1 ) /\ ( ( ( s x. ( 1st ` A ) ) + ( t x. ( 1st ` B ) ) ) = (
      1st ` C ) /\ ( ( s x. ( 2nd ` A ) ) + ( t x. ( 2nd ` B ) ) ) = ( 2nd `
      C ) ) ) <-> E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1
      ) /\ ( ( ( s x. ( 1st ` D ) ) + ( t x. ( 1st ` E ) ) ) = ( 1st ` F ) /\
      ( ( s x. ( 2nd ` D ) ) + ( t x. ( 2nd ` E ) ) ) = ( 2nd ` F ) ) ) ) )
      $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      vs cv cA c1st cfv cmul co vt cv cB c1st cfv cmul co caddc co cC c1st cfv
      wceq vs cv cA c2nd cfv cmul co vt cv cB c2nd cfv cmul co caddc co cC
      c2nd cfv wceq wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cD c1st cfv cmul co vt cv cE c1st cfv cmul co
      caddc co cF c1st cfv wceq vs cv cD c2nd cfv cmul co vt cv cE c2nd cfv
      cmul co caddc co cF c2nd cfv wceq wa wa vs vt cr cr wph vs cv cA c1st
      cfv cmul co vt cv cB c1st cfv cmul co caddc co cC c1st cfv wceq vs cv cA
      c2nd cfv cmul co vt cv cB c2nd cfv cmul co caddc co cC c2nd cfv wceq wa
      vs cv cD c1st cfv cmul co vt cv cE c1st cfv cmul co caddc co cF c1st cfv
      wceq vs cv cD c2nd cfv cmul co vt cv cE c2nd cfv cmul co caddc co cF
      c2nd cfv wceq wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a wph vs cv cA c1st cfv cmul co vt cv cB c1st cfv cmul co
      caddc co cC c1st cfv wceq vs cv cD c1st cfv cmul co vt cv cE c1st cfv
      cmul co caddc co cF c1st cfv wceq vs cv cA c2nd cfv cmul co vt cv cB
      c2nd cfv cmul co caddc co cC c2nd cfv wceq vs cv cD c2nd cfv cmul co vt
      cv cE c2nd cfv cmul co caddc co cF c2nd cfv wceq wph vs cv cA c1st cfv
      cmul co vt cv cB c1st cfv cmul co caddc co vs cv cD c1st cfv cmul co vt
      cv cE c1st cfv cmul co caddc co cC c1st cfv cF c1st cfv wph vs cv cA
      c1st cfv cD c1st cfv vt cv cB c1st cfv cE c1st cfv caddc wph cA cD c1st
      ppitveq.1 fveq2d wph cB cE c1st ppitveq.2 fveq2d pprightpair wph cC cF
      c1st ppitveq.3 fveq2d eqeq12d wph vs cv cA c2nd cfv cmul co vt cv cB
      c2nd cfv cmul co caddc co vs cv cD c2nd cfv cmul co vt cv cE c2nd cfv
      cmul co caddc co cC c2nd cfv cF c2nd cfv wph vs cv cA c2nd cfv cD c2nd
      cfv vt cv cB c2nd cfv cE c2nd cfv caddc wph cA cD c2nd ppitveq.1 fveq2d
      wph cB cE c2nd ppitveq.2 fveq2d pprightpair wph cC cF c2nd ppitveq.3
      fveq2d eqeq12d anbi12d anbi2d 2rexbidv $.
  $}

  ${
    $d i j k s t P $.  $d i j k s t X $.  $d i j ph $.
    $d i j k s t Y $.  $d i j k s t Z $.
    ppitv.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + (
      t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
      2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppitv.x $e |- ( ph -> X e. P ) $.
    ppitv.y $e |- ( ph -> Y e. P ) $.
    ppitv.z $e |- ( ph -> Z e. P ) $.
    ppitv.p $e |- ( ph -> P e. _V ) $.
    $( Read membership in the interval as a pair of affine equations with
      nonnegative real coefficients summing to one. $)
    ppitv $p |- ( ph -> ( Z e. ( X I Y ) <-> E. s e. RR E. t e. RR ( ( 0 <_ s
      /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` X ) ) + ( t x. ( 1st
      ` Y ) ) ) = ( 1st ` Z ) /\ ( ( s x. ( 2nd ` X ) ) + ( t x. ( 2nd ` Y )
      ) ) = ( 2nd ` Z ) ) ) ) ) $=
      wph cZ cX cY cI co wcel cZ cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
      cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv
      cmul co caddc co vk cv c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk cP crab wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul
      co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd
      cfv cmul co caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex wph
      cP cP cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co caddc co
      vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv c2nd cfv
      cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk cP
      crab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul co caddc co vk cv
      c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc
      co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk cP crab cZ cI cvv
      cX cY vi vj ppitv.i ppitv.x ppitv.y wph cP cvv wcel cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv
      cmul co vt cv cY c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co vk cv c2nd cfv wceq
      wa wa vt cr wrex vs cr wrex vk cP crab cvv wcel ppitv.p cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cY c1st cfv cmul co caddc co vk cv c1st cfv wceq vs
      cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co vk cv c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex vk cP cvv rabexg syl vi cv cX wceq
      vj cv cY wceq wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul
      co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj
      cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul co caddc co vk cv
      c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc
      co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk cP vi cv cX wceq
      vj cv cY wceq wa vt vi cv vj cv vk cv cX cY vk cv vs vi cv cX wceq vj
      cv cY wceq simpl vi cv cX wceq vj cv cY wceq simpr vi cv cX wceq vj cv
      cY wceq wa vk cv eqidd ppitveq rabbidv elovmpod wph cZ cP wcel cZ cc0
      vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv
      cX c1st cfv cmul co vt cv cY c1st cfv cmul co caddc co vk cv c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co vk cv
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk cP crab wcel cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cY c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv
      cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co caddc co cZ c2nd cfv wceq
      wa wa vt cr wrex vs cr wrex wb ppitv.z cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cY
      c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv cX c2nd cfv cmul co
      vt cv cY c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex
      vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv cX c1st cfv cmul co vt cv cY c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cY c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex vk cZ cP vk cv cZ
      wceq vt cX cY vk cv cX cY cZ vs vk cv cZ wceq cX eqidd vk cv cZ wceq cY
      eqidd vk cv cZ wceq id ppitveq elrab3 syl bitrd $.
  $}
