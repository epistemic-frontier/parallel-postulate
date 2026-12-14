  ${
    ppma5cross.1 $e |- ( ph -> A e. CC ) $.
    ppma5cross.2 $e |- ( ph -> B e. CC ) $.
    ppma5cross.3 $e |- ( ph -> R e. CC ) $.
    $( Expand the mixed quadratic term of the Lorentz norm. $)
    ppma5cross $p |- ( ph -> ( ( 2 x. ( A x. B ) ) x. R ) = ( ( A x. ( B x. R )
      ) + ( B x. ( A x. R ) ) ) ) $=
      wph c2 cA cB cmul co cmul co cR cmul co cA cB cmul co cA cB cmul co caddc
        co cR cmul co cA cB cmul co cR cmul co cA cB cmul co cR cmul co caddc
        co cA cB cR cmul co cmul co cB cA cR cmul co cmul co caddc co wph c2 cA
        cB cmul co cmul co cA cB cmul co cA cB cmul co caddc co cR cmul wph cA
        cB cmul co wph cA cB ppma5cross.1 ppma5cross.2 mulcld 2timesd oveq1d
        wph cA cB cmul co cA cB cmul co cR wph cA cB ppma5cross.1 ppma5cross.2
        mulcld wph cA cB ppma5cross.1 ppma5cross.2 mulcld ppma5cross.3 adddird
        wph cA cB cmul co cR cmul co cA cB cR cmul co cmul co cA cB cmul co cR
        cmul co cB cA cR cmul co cmul co caddc wph cA cB cR ppma5cross.1
        ppma5cross.2 ppma5cross.3 mulassd wph cA cB cmul co cR cmul co cA cB cR
        cmul co cmul co cB cA cR cmul co cmul co wph cA cB cR ppma5cross.1
        ppma5cross.2 ppma5cross.3 mulassd wph cA cB cR ppma5cross.1
        ppma5cross.2 ppma5cross.3 mul12d eqtrd oveq12d 3eqtrd $.
  $}

  ${
    ppma5expand.1 $e |- ( ph -> A e. CC ) $.
    ppma5expand.2 $e |- ( ph -> B e. CC ) $.
    ppma5expand.3 $e |- ( ph -> R e. CC ) $.
    $( Factor the unit-norm expression through the pairings with the original
      two endpoints. $)
    ppma5expand $p |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = ( ( A x. ( A - ( B x. R ) ) ) - ( B x. ( ( A x. R ) - B ) )
      ) ) $=
      wph cA c2 cexp co cB c2 cexp co caddc co c2 cA cB cmul co cmul co cR cmul
        co cmin co cA cA cmul co cB cB cmul co caddc co cA cB cR cmul co cmul
        co cB cA cR cmul co cmul co caddc co cmin co cA cA cB cR cmul co cmin
        co cmul co cB cA cR cmul co cB cmin co cmul co cmin co wph cA c2 cexp
        co cB c2 cexp co caddc co cA cA cmul co cB cB cmul co caddc co c2 cA cB
        cmul co cmul co cR cmul co cA cB cR cmul co cmul co cB cA cR cmul co
        cmul co caddc co cmin wph cA c2 cexp co cA cA cmul co cB c2 cexp co cB
        cB cmul co caddc wph cA ppma5expand.1 sqvald wph cB ppma5expand.2
        sqvald oveq12d wph cA cB cR ppma5expand.1 ppma5expand.2 ppma5expand.3
        ppma5cross oveq12d wph cA cA cB cR cmul co cmin co cmul co cB cA cR
        cmul co cB cmin co cmul co cmin co cA cA cmul co cA cB cR cmul co cmul
        co cmin co cB cA cR cmul co cmul co cB cB cmul co cmin co cmin co cA cA
        cmul co cB cB cmul co caddc co cA cB cR cmul co cmul co cB cA cR cmul
        co cmul co caddc co cmin co wph cA cA cB cR cmul co cmin co cmul co cA
        cA cmul co cA cB cR cmul co cmul co cmin co cB cA cR cmul co cB cmin co
        cmul co cB cA cR cmul co cmul co cB cB cmul co cmin co cmin wph cA cA
        cB cR cmul co ppma5expand.1 ppma5expand.1 wph cB cR ppma5expand.2
        ppma5expand.3 mulcld subdid wph cB cA cR cmul co cB ppma5expand.2 wph
        cA cR ppma5expand.1 ppma5expand.3 mulcld ppma5expand.2 subdid oveq12d
        wph cA cA cmul co cA cB cR cmul co cmul co cB cA cR cmul co cmul co cB
        cB cmul co wph cA cA ppma5expand.1 ppma5expand.1 mulcld wph cA cB cR
        cmul co ppma5expand.1 wph cB cR ppma5expand.2 ppma5expand.3 mulcld
        mulcld wph cB cA cR cmul co ppma5expand.2 wph cA cR ppma5expand.1
        ppma5expand.3 mulcld mulcld wph cB cB ppma5expand.2 ppma5expand.2
        mulcld subadd4d eqtrd eqtr4d $.
  $}

  ${
    ppma5norm.1 $e |- ( ph -> A e. CC ) $.
    ppma5norm.2 $e |- ( ph -> B e. CC ) $.
    ppma5norm.3 $e |- ( ph -> R e. CC ) $.
    ppma5norm.4 $e |- ( ph -> S = ( A - ( B x. R ) ) ) $.
    ppma5norm.5 $e |- ( ph -> T = ( ( A x. R ) - B ) ) $.
    ppma5norm.6 $e |- ( ph -> 1 = ( ( A x. S ) - ( B x. T ) ) ) $.
    $( The two endpoint pairings and the self-pairing imply the norm equation
      for the two coefficients. $)
    ppma5norm $p |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B ) )
      x. R ) ) = 1 ) $=
      wph cA c2 cexp co cB c2 cexp co caddc co c2 cA cB cmul co cmul co cR cmul
        co cmin co cA cA cB cR cmul co cmin co cmul co cB cA cR cmul co cB cmin
        co cmul co cmin co c1 wph cA cB cR ppma5norm.1 ppma5norm.2 ppma5norm.3
        ppma5expand wph c1 cA cS cmul co cB cT cmul co cmin co cA cA cB cR cmul
        co cmin co cmul co cB cA cR cmul co cB cmin co cmul co cmin co
        ppma5norm.6 wph cA cS cmul co cA cA cB cR cmul co cmin co cmul co cB cT
        cmul co cB cA cR cmul co cB cmin co cmul co cmin wph cS cA cB cR cmul
        co cmin co cA cmul ppma5norm.4 oveq2d wph cT cA cR cmul co cB cmin co
        cB cmul ppma5norm.5 oveq2d oveq12d eqtrd eqtr4d $.
  $}

  ${
    ppma5beta.1 $e |- ( ph -> X e. RR ) $.
    ppma5beta.2 $e |- ( ph -> Y e. RR ) $.
    ppma5beta.3 $e |- ( ph -> 1 < X ) $.
    ppma5beta.4 $e |- ( ph -> 1 <_ Y ) $.
    ppma5beta.5 $e |- ( ph -> A e. RR ) $.
    ppma5beta.6 $e |- ( ph -> B e. RR ) $.
    ppma5beta.7 $e |- ( ph -> 0 <_ B ) $.
    ppma5beta.8 $e |- ( ph -> ( sqrt ` Y ) = ( A - ( B x. ( sqrt ` X ) ) ) ) $.
    ppma5beta.9 $e |- ( ph -> ( sqrt ` Z ) = ( ( A x. ( sqrt ` X ) ) - B ) ) $.
    ppma5beta.10 $e |- ( ph -> 1 = ( ( A x. ( sqrt ` Y ) ) - ( B x. ( sqrt ` Z
      ) ) ) ) $.
    $( Recover the nonnegative ray coefficient from the squared distance data.
      $)
    ppma5beta $p |- ( ph -> B = ( sqrt ` ( ( Y - 1 ) / ( X - 1 ) ) ) ) $=
      wph cA cB cX cY ppma5beta.1 ppma5beta.2 ppma5beta.3 ppma5beta.4
        ppma5beta.5 ppma5beta.6 ppma5beta.7 wph cY csqrt cfv cA cB cX csqrt cfv
        cmul co cmin co ppma5beta.8 eqcomd wph cA cB cX csqrt cfv cY csqrt cfv
        cZ csqrt cfv wph cA ppma5beta.5 recnd wph cB ppma5beta.6 recnd wph cX
        wph cX ppma5beta.1 recnd sqrtcld ppma5beta.8 ppma5beta.9 ppma5beta.10
        ppma5norm ppxdt $.
  $}

  ${
    ppma5alpha.1 $e |- ( ph -> X e. RR ) $.
    ppma5alpha.2 $e |- ( ph -> Y e. RR ) $.
    ppma5alpha.3 $e |- ( ph -> 1 < X ) $.
    ppma5alpha.4 $e |- ( ph -> 1 <_ Y ) $.
    ppma5alpha.5 $e |- ( ph -> A e. RR ) $.
    ppma5alpha.6 $e |- ( ph -> B e. RR ) $.
    ppma5alpha.7 $e |- ( ph -> 0 <_ B ) $.
    ppma5alpha.8 $e |- ( ph -> ( sqrt ` Y ) = ( A - ( B x. ( sqrt ` X ) ) ) )
      $.
    ppma5alpha.9 $e |- ( ph -> ( sqrt ` Z ) = ( ( A x. ( sqrt ` X ) ) - B ) )
      $.
    ppma5alpha.10 $e |- ( ph -> 1 = ( ( A x. ( sqrt ` Y ) ) - ( B x. ( sqrt ` Z
      ) ) ) ) $.
    $( Recover the positive-direction coefficient from the two squared
      distances. $)
    ppma5alpha $p |- ( ph -> A = ( ( sqrt ` Y ) + ( ( sqrt ` X ) x. ( sqrt ` (
      ( Y - 1 ) / ( X - 1 ) ) ) ) ) ) $=
      wph cA cB cX cY ppma5alpha.1 ppma5alpha.2 ppma5alpha.3 ppma5alpha.4
        ppma5alpha.5 ppma5alpha.6 ppma5alpha.7 wph cY csqrt cfv cA cB cX csqrt
        cfv cmul co cmin co ppma5alpha.8 eqcomd wph cA cB cX csqrt cfv cY csqrt
        cfv cZ csqrt cfv wph cA ppma5alpha.5 recnd wph cB ppma5alpha.6 recnd
        wph cX wph cX ppma5alpha.1 recnd sqrtcld ppma5alpha.8 ppma5alpha.9
        ppma5alpha.10 ppma5norm ppxda $.
  $}

  ${
    ppma5eval.1 $e |- ( ph -> X e. RR ) $.
    ppma5eval.2 $e |- ( ph -> Y e. RR ) $.
    ppma5eval.3 $e |- ( ph -> 1 < X ) $.
    ppma5eval.4 $e |- ( ph -> 1 <_ Y ) $.
    ppma5eval.5 $e |- ( ph -> A e. RR ) $.
    ppma5eval.6 $e |- ( ph -> B e. RR ) $.
    ppma5eval.7 $e |- ( ph -> 0 <_ B ) $.
    ppma5eval.8 $e |- ( ph -> ( sqrt ` Y ) = ( A - ( B x. ( sqrt ` X ) ) ) ) $.
    ppma5eval.9 $e |- ( ph -> ( sqrt ` Z ) = ( ( A x. ( sqrt ` X ) ) - B ) ) $.
    ppma5eval.10 $e |- ( ph -> 1 = ( ( A x. ( sqrt ` Y ) ) - ( B x. ( sqrt ` Z
      ) ) ) ) $.
    ppma5eval.11 $e |- ( ph -> W e. RR ) $.
    ppma5eval.12 $e |- ( ph -> ( sqrt ` W ) = ( ( A x. ( sqrt ` U ) ) - ( B x.
      ( sqrt ` V ) ) ) ) $.
    $( Scalar comparison for A5. In the order of the four points x,y,z,u, put X
      = Dxy, Y = Dyz, Z = Dxz, U = Dyu, V = Dxu and W = Dzu. Only the three
      pairing identities and the arbitrary fourth-point pairing enter from the
      geometry. $)
    ppma5eval $p |- ( ph -> W = ( ( ( ( ( sqrt ` Y ) + ( ( sqrt ` X ) x. ( sqrt
      ` ( ( Y - 1 ) / ( X - 1 ) ) ) ) ) x. ( sqrt ` U ) ) - ( ( sqrt ` ( ( Y -
      1 ) / ( X - 1 ) ) ) x. ( sqrt ` V ) ) ) ^ 2 ) ) $=
      wph cW csqrt cfv c2 cexp co cW cY csqrt cfv cX csqrt cfv cY c1 cmin co cX
        c1 cmin co cdiv co csqrt cfv cmul co caddc co cU csqrt cfv cmul co cY
        c1 cmin co cX c1 cmin co cdiv co csqrt cfv cV csqrt cfv cmul co cmin co
        c2 cexp co wph cW cc wcel cW csqrt cfv c2 cexp co cW wceq wph cW
        ppma5eval.11 recnd cW sqrtth syl wph cW csqrt cfv cY csqrt cfv cX csqrt
        cfv cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cmul co caddc co cU
        csqrt cfv cmul co cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cV
        csqrt cfv cmul co cmin co c2 cexp wph cW csqrt cfv cA cU csqrt cfv cmul
        co cB cV csqrt cfv cmul co cmin co cY csqrt cfv cX csqrt cfv cY c1 cmin
        co cX c1 cmin co cdiv co csqrt cfv cmul co caddc co cU csqrt cfv cmul
        co cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cV csqrt cfv cmul co
        cmin co ppma5eval.12 wph cA cU csqrt cfv cmul co cY csqrt cfv cX csqrt
        cfv cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cmul co caddc co cU
        csqrt cfv cmul co cB cV csqrt cfv cmul co cY c1 cmin co cX c1 cmin co
        cdiv co csqrt cfv cV csqrt cfv cmul co cmin wph cA cY csqrt cfv cX
        csqrt cfv cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cmul co caddc
        co cU csqrt cfv cmul wph cA cB cX cY cZ ppma5eval.1 ppma5eval.2
        ppma5eval.3 ppma5eval.4 ppma5eval.5 ppma5eval.6 ppma5eval.7 ppma5eval.8
        ppma5eval.9 ppma5eval.10 ppma5alpha oveq1d wph cB cY c1 cmin co cX c1
        cmin co cdiv co csqrt cfv cV csqrt cfv cmul wph cA cB cX cY cZ
        ppma5eval.1 ppma5eval.2 ppma5eval.3 ppma5eval.4 ppma5eval.5 ppma5eval.6
        ppma5eval.7 ppma5eval.8 ppma5eval.9 ppma5eval.10 ppma5beta oveq1d
        oveq12d eqtrd oveq1d eqtr3d $.
  $}
