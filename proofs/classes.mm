${
  $d y A $.
  pprguard.1 $e |- ( ( x e. A /\ y e. A ) -> ph ) $.
  $( Use ~ rgen2a only on a domain projection. Generalize the geometric
     premise once, with no new distinct-variable condition on x and y. $)
  pprguard $p |- A. x e. A A. y e. A ph $=
    wph vy cA wral vx cA vx cv cA wcel vx cv cA wcel vy cA wral wph vy cA wral
    vx cv cA wcel vy cA wral vx cA vx cv cA wcel vx vy cA vx cv cA wcel vy cv
    cA wcel simpl rgen2a rspec vx cv cA wcel wph vy cA vx cv cA wcel vy cv cA
    wcel wph pprguard.1 expcom ralimia syl rgen $.
$}

  ${
    $d P i j $.
    ppmiex.p $e |- P e. _V $.
    ppmiex.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
      ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
      x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
      ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    $( The affine interval operation is a set on every set domain. $)
    ppmiex $p |- I e. _V $=
      cI vi vj cP cP cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
        c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
        caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
        c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
        wrex vk cP crab cmpo cvv ppmiex.i vi vj cP cP cc0 vs cv cle wbr cc0 vt
        cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul
        co vt cv vj cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi
        cv c2nd cfv cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd
        cfv wceq wa wa vt cr wrex vs cr wrex vk cP crab ppmiex.p ppmiex.p mpoex
        eqeltri $.
  $}

  ${
    $d P i j $.
    ppmdex.p $e |- P e. _V $.
    ppmdex.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
      ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st `
      i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
      1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
    $( The squared Lorentz quotient is a set on every set domain. This does not
      establish positivity of its denominator. $)
    ppmdex $p |- D e. _V $=
      cD vi vj cP cP c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj
        cv c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv
        c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co
        c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv
        cmul co caddc co cmin co cmul co cdiv co cmpo cvv ppmdex.d vi vj cP cP
        c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv
        cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi cv c1st cfv
        cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin co c9 vj cv
        c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd cfv cmul co
        caddc co cmin co cmul co cdiv co ppmdex.p ppmdex.p mpoex eqeltri $.
  $}

  ${
    ppmnormeq.x $e |- ( ph -> X = A ) $.
    ppmnormeq.y $e |- ( ph -> Y = B ) $.
    $( Substitution in the scaled Lorentz numerator before squaring. $)
    ppmnormeq $p |- ( ph -> ( 9 - ( ( ( 1st ` X ) x. ( 1st ` Y ) ) + ( ( 2nd `
      X ) x. ( 2nd ` Y ) ) ) ) = ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( (
      2nd ` A ) x. ( 2nd ` B ) ) ) ) ) $=
      wph cX c1st cfv cY c1st cfv cmul co cX c2nd cfv cY c2nd cfv cmul co caddc
        co cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
        caddc co c9 cmin wph cX c1st cfv cY c1st cfv cmul co cA c1st cfv cB
        c1st cfv cmul co cX c2nd cfv cY c2nd cfv cmul co cA c2nd cfv cB c2nd
        cfv cmul co caddc wph cX c1st cfv cA c1st cfv cY c1st cfv cB c1st cfv
        cmul wph cX cA c1st ppmnormeq.x fveq2d wph cY cB c1st ppmnormeq.y
        fveq2d oveq12d wph cX c2nd cfv cA c2nd cfv cY c2nd cfv cB c2nd cfv cmul
        wph cX cA c2nd ppmnormeq.x fveq2d wph cY cB c2nd ppmnormeq.y fveq2d
        oveq12d oveq12d oveq2d $.
  $}

  ${
    $d P i j $.
    $d B i j $.
    $d A i j $.
    ppmdval.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
      1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
      1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
      ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
      ) $.
    $( Evaluation of the Lorentz quotient at two points. $)
    ppmdval $p |- ( ( A e. P /\ B e. P ) -> ( A D B ) = ( ( ( 9 - ( ( ( 1st ` A
      ) x. ( 1st ` B ) ) + ( ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) ^ 2 ) / ( ( 9 - (
      ( ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. (
      9 - ( ( ( 1st ` B ) x. ( 1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd ` B ) ) ) )
      ) ) ) $=
      vi vj cA cB cP cP c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv
        vj cv c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vi cv c1st cfv vi
        cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co cmin
        co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd cfv vj cv c2nd
        cfv cmul co caddc co cmin co cmul co cdiv co c9 cA c1st cfv cB c1st cfv
        cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9
        cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
        co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv
        cmul co caddc co cmin co cmul co cdiv co cD vi cv cA wceq vj cv cB wceq
        wa c9 vi cv c1st cfv vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd
        cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cB c1st cfv cmul
        co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vi cv
        c1st cfv vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co
        caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd
        cfv vj cv c2nd cfv cmul co caddc co cmin co cmul co c9 cA c1st cfv cA
        c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB
        c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co
        cmin co cmul co cdiv vi cv cA wceq vj cv cB wceq wa c9 vi cv c1st cfv
        vj cv c1st cfv cmul co vi cv c2nd cfv vj cv c2nd cfv cmul co caddc co
        cmin co c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul
        co caddc co cmin co c2 cexp vi cv cA wceq vj cv cB wceq wa cA cB vi cv
        vj cv vi cv cA wceq vj cv cB wceq simpl vi cv cA wceq vj cv cB wceq
        simpr ppmnormeq oveq1d vi cv cA wceq vj cv cB wceq wa c9 vi cv c1st cfv
        vi cv c1st cfv cmul co vi cv c2nd cfv vi cv c2nd cfv cmul co caddc co
        cmin co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul
        co caddc co cmin co c9 vj cv c1st cfv vj cv c1st cfv cmul co vj cv c2nd
        cfv vj cv c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv
        cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul vi cv cA
        wceq vj cv cB wceq wa cA cA vi cv vi cv vi cv cA wceq vj cv cB wceq
        simpl vi cv cA wceq vj cv cB wceq simpl ppmnormeq vi cv cA wceq vj cv
        cB wceq wa cB cB vj cv vj cv vi cv cA wceq vj cv cB wceq simpr vi cv cA
        wceq vj cv cB wceq simpr ppmnormeq oveq12d oveq12d ppmdval.d c9 cA c1st
        cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin
        co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd
        cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd
        cfv cB c2nd cfv cmul co caddc co cmin co cmul co cdiv ovex ovmpoa $.
  $}

  ${
    ppmnormcl.a $e |- ( ph -> A e. ( RR X. RR ) ) $.
    $( A diagonal factor is complex for a real ordered pair. $)
    ppmnormcl $p |- ( ph -> ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd `
      A ) x. ( 2nd ` A ) ) ) ) e. CC ) $=
      wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
        caddc co c9 cc wcel wph 9cn a1i wph cA c1st cfv cA c1st cfv cmul co cA
        c2nd cfv cA c2nd cfv cmul co wph cA c1st cfv cA c1st cfv wph cA c1st
        cfv wph cA cr cr cxp wcel cA c1st cfv cr wcel ppmnormcl.a cA cr cr
        xp1st syl recnd wph cA c1st cfv wph cA cr cr cxp wcel cA c1st cfv cr
        wcel ppmnormcl.a cA cr cr xp1st syl recnd mulcld wph cA c2nd cfv cA
        c2nd cfv wph cA c2nd cfv wph cA cr cr cxp wcel cA c2nd cfv cr wcel
        ppmnormcl.a cA cr cr xp2nd syl recnd wph cA c2nd cfv wph cA cr cr cxp
        wcel cA c2nd cfv cr wcel ppmnormcl.a cA cr cr xp2nd syl recnd mulcld
        addcld subcld $.
  $}

  ${
    ppmnormcom.a $e |- ( ph -> A e. ( RR X. RR ) ) $.
    ppmnormcom.b $e |- ( ph -> B e. ( RR X. RR ) ) $.
    $( Symmetry of the scaled Lorentz numerator before squaring. $)
    ppmnormcom $p |- ( ph -> ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( ( 2nd `
      A ) x. ( 2nd ` B ) ) ) ) = ( 9 - ( ( ( 1st ` B ) x. ( 1st ` A ) ) + ( (
      2nd ` B ) x. ( 2nd ` A ) ) ) ) ) $=
      wph cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc
        co cB c1st cfv cA c1st cfv cmul co cB c2nd cfv cA c2nd cfv cmul co
        caddc co c9 cmin wph cA c1st cfv cB c1st cfv cmul co cB c1st cfv cA
        c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co cB c2nd cfv cA c2nd
        cfv cmul co caddc wph cA c1st cfv cB c1st cfv wph cA c1st cfv wph cA cr
        cr cxp wcel cA c1st cfv cr wcel ppmnormcom.a cA cr cr xp1st syl recnd
        wph cB c1st cfv wph cB cr cr cxp wcel cB c1st cfv cr wcel ppmnormcom.b
        cB cr cr xp1st syl recnd mulcomd wph cA c2nd cfv cB c2nd cfv wph cA
        c2nd cfv wph cA cr cr cxp wcel cA c2nd cfv cr wcel ppmnormcom.a cA cr
        cr xp2nd syl recnd wph cB c2nd cfv wph cB cr cr cxp wcel cB c2nd cfv cr
        wcel ppmnormcom.b cB cr cr xp2nd syl recnd mulcomd oveq12d oveq2d $.
  $}

  ${
    $d P i j y $.
    $d i j x $.
    ppma1.p $e |- P C_ ( RR X. RR ) $.
    ppma1.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st
      ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st `
      i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( (
      1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) $.
    $( A1 for the explicit squared Lorentz quotient on any subset of the real
      coordinate plane. The proof does not divide an equation or require a
      nonzero diagonal factor. $)
    ppma1 $p |- A. x e. P A. y e. P ( x D y ) = ( y D x ) $=
      vx cv vy cv cD co vy cv vx cv cD co wceq vx vy cP vx cv cP wcel vy cv cP
        wcel wa c9 vx cv c1st cfv vy cv c1st cfv cmul co vx cv c2nd cfv vy cv
        c2nd cfv cmul co caddc co cmin co c2 cexp co c9 vx cv c1st cfv vx cv
        c1st cfv cmul co vx cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co
        c9 vy cv c1st cfv vy cv c1st cfv cmul co vy cv c2nd cfv vy cv c2nd cfv
        cmul co caddc co cmin co cmul co cdiv co c9 vy cv c1st cfv vx cv c1st
        cfv cmul co vy cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co c2
        cexp co c9 vy cv c1st cfv vy cv c1st cfv cmul co vy cv c2nd cfv vy cv
        c2nd cfv cmul co caddc co cmin co c9 vx cv c1st cfv vx cv c1st cfv cmul
        co vx cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co cmul co cdiv
        co vx cv vy cv cD co vy cv vx cv cD co vx cv cP wcel vy cv cP wcel wa
        c9 vx cv c1st cfv vy cv c1st cfv cmul co vx cv c2nd cfv vy cv c2nd cfv
        cmul co caddc co cmin co c2 cexp co c9 vy cv c1st cfv vx cv c1st cfv
        cmul co vy cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co c2 cexp
        co c9 vx cv c1st cfv vx cv c1st cfv cmul co vx cv c2nd cfv vx cv c2nd
        cfv cmul co caddc co cmin co c9 vy cv c1st cfv vy cv c1st cfv cmul co
        vy cv c2nd cfv vy cv c2nd cfv cmul co caddc co cmin co cmul co c9 vy cv
        c1st cfv vy cv c1st cfv cmul co vy cv c2nd cfv vy cv c2nd cfv cmul co
        caddc co cmin co c9 vx cv c1st cfv vx cv c1st cfv cmul co vx cv c2nd
        cfv vx cv c2nd cfv cmul co caddc co cmin co cmul co cdiv vx cv cP wcel
        vy cv cP wcel wa c9 vx cv c1st cfv vy cv c1st cfv cmul co vx cv c2nd
        cfv vy cv c2nd cfv cmul co caddc co cmin co c9 vy cv c1st cfv vx cv
        c1st cfv cmul co vy cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co
        c2 cexp vx cv cP wcel vy cv cP wcel wa vx cv vy cv vx cv cP wcel vy cv
        cP wcel wa cP cr cr cxp vx cv ppma1.p vx cv cP wcel vy cv cP wcel simpl
        sselid vx cv cP wcel vy cv cP wcel wa cP cr cr cxp vy cv ppma1.p vx cv
        cP wcel vy cv cP wcel simpr sselid ppmnormcom oveq1d vx cv cP wcel vy
        cv cP wcel wa c9 vx cv c1st cfv vx cv c1st cfv cmul co vx cv c2nd cfv
        vx cv c2nd cfv cmul co caddc co cmin co c9 vy cv c1st cfv vy cv c1st
        cfv cmul co vy cv c2nd cfv vy cv c2nd cfv cmul co caddc co cmin co vx
        cv cP wcel vy cv cP wcel wa vx cv vx cv cP wcel vy cv cP wcel wa cP cr
        cr cxp vx cv ppma1.p vx cv cP wcel vy cv cP wcel simpl sselid ppmnormcl
        vx cv cP wcel vy cv cP wcel wa vy cv vx cv cP wcel vy cv cP wcel wa cP
        cr cr cxp vy cv ppma1.p vx cv cP wcel vy cv cP wcel simpr sselid
        ppmnormcl mulcomd oveq12d vx cv vy cv cD cP vi vj ppma1.d ppmdval vy cv
        cP wcel vx cv cP wcel vy cv vx cv cD co c9 vy cv c1st cfv vx cv c1st
        cfv cmul co vy cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co c2
        cexp co c9 vy cv c1st cfv vy cv c1st cfv cmul co vy cv c2nd cfv vy cv
        c2nd cfv cmul co caddc co cmin co c9 vx cv c1st cfv vx cv c1st cfv cmul
        co vx cv c2nd cfv vx cv c2nd cfv cmul co caddc co cmin co cmul co cdiv
        co wceq vy cv vx cv cD cP vi vj ppma1.d ppmdval ancoms 3eqtr4d pprguard
        $.
  $}
