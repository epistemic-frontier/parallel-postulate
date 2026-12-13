  ${
    ppjbin.1 $e |- ( ph -> A e. CC ) $.
    ppjbin.2 $e |- ( ph -> B e. CC ) $.
    $( Expand the square of a difference for homogeneous coordinates. $)
    ppjbin $p |- ( ph -> ( ( A - B ) x. ( A - B ) ) = ( ( ( A x. A ) + ( B x.
      B ) ) - ( 2 x. ( A x. B ) ) ) ) $=
      wph cA cB cmin co cA cB cmin co cmul co cA cA cmul co cB cB cmul co
      caddc co cA cB cmul co cA cB cmul co caddc co cmin co cA cA cmul co cB
      cB cmul co caddc co c2 cA cB cmul co cmul co cmin co wph cA cB cA cB
      ppjbin.1 ppjbin.2 ppjbin.1 ppjbin.2 mulsubd wph cA cB cmul co cA cB cmul
      co caddc co c2 cA cB cmul co cmul co cA cA cmul co cB cB cmul co caddc
      co cmin wph c2 cA cB cmul co cmul co cA cB cmul co cA cB cmul co caddc
      co wph cA cB cmul co wph cA cB ppjbin.1 ppjbin.2 mulcld 2timesd eqcomd
      oveq2d eqtrd $.
  $}

  ${
    ppjcoord.1 $e |- ( ph -> C e. CC ) $.
    ppjcoord.2 $e |- ( ph -> E e. CC ) $.
    ppjcoord.3 $e |- ( ph -> X e. CC ) $.
    ppjcoord.4 $e |- ( ph -> Y e. CC ) $.
    $( One spatial coordinate of a linear combination, squared. $)
    ppjcoord $p |- ( ph -> ( ( ( C x. Y ) - ( E x. X ) ) x. ( ( C x. Y ) - ( E
      x. X ) ) ) = ( ( ( ( C x. C ) x. ( Y x. Y ) ) + ( ( E x. E ) x. ( X x. X
      ) ) ) - ( ( 2 x. ( C x. E ) ) x. ( X x. Y ) ) ) ) $=
      wph cC cY cmul co cE cX cmul co cmin co cC cY cmul co cE cX cmul co cmin
      co cmul co cC cY cmul co cC cY cmul co cmul co cE cX cmul co cE cX cmul
      co cmul co caddc co c2 cC cY cmul co cE cX cmul co cmul co cmul co cmin
      co cC cC cmul co cY cY cmul co cmul co cE cE cmul co cX cX cmul co cmul
      co caddc co c2 cC cE cmul co cmul co cX cY cmul co cmul co cmin co wph
      cC cY cmul co cE cX cmul co wph cC cY ppjcoord.1 ppjcoord.4 mulcld wph
      cE cX ppjcoord.2 ppjcoord.3 mulcld ppjbin wph cC cY cmul co cC cY cmul
      co cmul co cE cX cmul co cE cX cmul co cmul co caddc co cC cC cmul co cY
      cY cmul co cmul co cE cE cmul co cX cX cmul co cmul co caddc co c2 cC cY
      cmul co cE cX cmul co cmul co cmul co c2 cC cE cmul co cmul co cX cY
      cmul co cmul co cmin wph cC cY cmul co cC cY cmul co cmul co cC cC cmul
      co cY cY cmul co cmul co cE cX cmul co cE cX cmul co cmul co cE cE cmul
      co cX cX cmul co cmul co caddc wph cC cY cC cY ppjcoord.1 ppjcoord.4
      ppjcoord.1 ppjcoord.4 mul4d wph cE cX cE cX ppjcoord.2 ppjcoord.3
      ppjcoord.2 ppjcoord.3 mul4d oveq12d wph c2 cC cY cmul co cE cX cmul co
      cmul co cmul co c2 cC cE cmul co cX cY cmul co cmul co cmul co c2 cC cE
      cmul co cmul co cX cY cmul co cmul co wph cC cY cmul co cE cX cmul co
      cmul co cC cE cmul co cX cY cmul co cmul co c2 cmul wph cC cY cmul co cE
      cX cmul co cmul co cC cE cmul co cY cX cmul co cmul co cC cE cmul co cX
      cY cmul co cmul co wph cC cY cE cX ppjcoord.1 ppjcoord.4 ppjcoord.2
      ppjcoord.3 mul4d wph cY cX cmul co cX cY cmul co cC cE cmul co cmul wph
      cY cX ppjcoord.4 ppjcoord.3 mulcomd oveq2d eqtrd oveq2d wph c2 cC cE
      cmul co cmul co cX cY cmul co cmul co c2 cC cE cmul co cX cY cmul co
      cmul co cmul co wph c2 cC cE cmul co cX cY cmul co wph 2cnd wph cC cE
      ppjcoord.1 ppjcoord.2 mulcld wph cX cY ppjcoord.3 ppjcoord.4 mulcld
      mulassd eqcomd eqtrd oveq12d eqtrd $.
  $}

  ${
    ppjhom.1 $e |- ( ph -> C e. CC ) $.
    ppjhom.2 $e |- ( ph -> E e. CC ) $.
    $( The time coordinate of the same combination, with the radius squared.
       $)
    ppjhom $p |- ( ph -> ( 9 x. ( ( C - E ) x. ( C - E ) ) ) = ( ( ( ( C x. C
      ) x. 9 ) + ( ( E x. E ) x. 9 ) ) - ( ( 2 x. ( C x. E ) ) x. 9 ) ) ) $=
      wph c9 cC cE cmin co cC cE cmin co cmul co cmul co cC cC cmul co cE cE
      cmul co caddc co c9 cmul co c2 cC cE cmul co cmul co c9 cmul co cmin co
      cC cC cmul co c9 cmul co cE cE cmul co c9 cmul co caddc co c2 cC cE cmul
      co cmul co c9 cmul co cmin co wph c9 cC cE cmin co cC cE cmin co cmul co
      cmul co cC cC cmul co cE cE cmul co caddc co c2 cC cE cmul co cmul co
      cmin co c9 cmul co cC cC cmul co cE cE cmul co caddc co c9 cmul co c2 cC
      cE cmul co cmul co c9 cmul co cmin co wph c9 cC cE cmin co cC cE cmin co
      cmul co cmul co cC cE cmin co cC cE cmin co cmul co c9 cmul co cC cC
      cmul co cE cE cmul co caddc co c2 cC cE cmul co cmul co cmin co c9 cmul
      co wph c9 cC cE cmin co cC cE cmin co cmul co wph c9 c9 cr wcel wph 9re
      a1i recnd wph cC cE cmin co cC cE cmin co wph cC cE ppjhom.1 ppjhom.2
      subcld wph cC cE ppjhom.1 ppjhom.2 subcld mulcld mulcomd wph cC cE cmin
      co cC cE cmin co cmul co cC cC cmul co cE cE cmul co caddc co c2 cC cE
      cmul co cmul co cmin co c9 cmul wph cC cE ppjhom.1 ppjhom.2 ppjbin
      oveq1d eqtrd wph cC cC cmul co cE cE cmul co caddc co c2 cC cE cmul co
      cmul co c9 wph cC cC cmul co cE cE cmul co wph cC cC ppjhom.1 ppjhom.1
      mulcld wph cE cE ppjhom.2 ppjhom.2 mulcld addcld wph c2 cC cE cmul co
      wph 2cnd wph cC cE ppjhom.1 ppjhom.2 mulcld mulcld wph c9 c9 cr wcel wph
      9re a1i recnd subdird eqtrd wph cC cC cmul co cE cE cmul co caddc co c9
      cmul co cC cC cmul co c9 cmul co cE cE cmul co c9 cmul co caddc co c2 cC
      cE cmul co cmul co c9 cmul co cmin wph cC cC cmul co cE cE cmul co c9
      wph cC cC ppjhom.1 ppjhom.1 mulcld wph cE cE ppjhom.2 ppjhom.2 mulcld
      wph c9 c9 cr wcel wph 9re a1i recnd adddird oveq1d eqtrd $.
  $}

  ${
    ppjadd.1 $e |- ( ph -> A e. CC ) $.
    ppjadd.2 $e |- ( ph -> B e. CC ) $.
    ppjadd.3 $e |- ( ph -> C e. CC ) $.
    ppjadd.4 $e |- ( ph -> P e. CC ) $.
    ppjadd.5 $e |- ( ph -> Q e. CC ) $.
    ppjadd.6 $e |- ( ph -> R e. CC ) $.
    ppjadd.7 $e |- ( ph -> S e. CC ) $.
    ppjadd.8 $e |- ( ph -> T e. CC ) $.
    ppjadd.9 $e |- ( ph -> U e. CC ) $.
    $( Linearity of the weighted sum in its three arguments, for addition. $)
    ppjadd $p |- ( ph -> ( ( ( ( A x. P ) + ( B x. Q ) ) - ( C x. R ) ) + ( (
      ( A x. S ) + ( B x. T ) ) - ( C x. U ) ) ) = ( ( ( A x. ( P + S ) ) + (
      B x. ( Q + T ) ) ) - ( C x. ( R + U ) ) ) ) $=
      wph cA cP cmul co cB cQ cmul co caddc co cC cR cmul co cmin co cA cS
      cmul co cB cT cmul co caddc co cC cU cmul co cmin co caddc co cA cP cmul
      co cB cQ cmul co caddc co cA cS cmul co cB cT cmul co caddc co caddc co
      cC cR cmul co cC cU cmul co caddc co cmin co cA cP cS caddc co cmul co
      cB cQ cT caddc co cmul co caddc co cC cR cU caddc co cmul co cmin co wph
      cA cP cmul co cB cQ cmul co caddc co cA cS cmul co cB cT cmul co caddc
      co caddc co cC cR cmul co cC cU cmul co caddc co cmin co cA cP cmul co
      cB cQ cmul co caddc co cC cR cmul co cmin co cA cS cmul co cB cT cmul co
      caddc co cC cU cmul co cmin co caddc co wph cA cP cmul co cB cQ cmul co
      caddc co cA cS cmul co cB cT cmul co caddc co cC cR cmul co cC cU cmul
      co wph cA cP cmul co cB cQ cmul co wph cA cP ppjadd.1 ppjadd.4 mulcld
      wph cB cQ ppjadd.2 ppjadd.5 mulcld addcld wph cA cS cmul co cB cT cmul
      co wph cA cS ppjadd.1 ppjadd.7 mulcld wph cB cT ppjadd.2 ppjadd.8 mulcld
      addcld wph cC cR ppjadd.3 ppjadd.6 mulcld wph cC cU ppjadd.3 ppjadd.9
      mulcld addsub4d eqcomd wph cA cP cmul co cB cQ cmul co caddc co cA cS
      cmul co cB cT cmul co caddc co caddc co cA cP cS caddc co cmul co cB cQ
      cT caddc co cmul co caddc co cC cR cmul co cC cU cmul co caddc co cC cR
      cU caddc co cmul co cmin wph cA cP cmul co cB cQ cmul co caddc co cA cS
      cmul co cB cT cmul co caddc co caddc co cA cP cmul co cA cS cmul co
      caddc co cB cQ cmul co cB cT cmul co caddc co caddc co cA cP cS caddc co
      cmul co cB cQ cT caddc co cmul co caddc co wph cA cP cmul co cB cQ cmul
      co cA cS cmul co cB cT cmul co wph cA cP ppjadd.1 ppjadd.4 mulcld wph cB
      cQ ppjadd.2 ppjadd.5 mulcld wph cA cS ppjadd.1 ppjadd.7 mulcld wph cB cT
      ppjadd.2 ppjadd.8 mulcld add4d wph cA cP cmul co cA cS cmul co caddc co
      cA cP cS caddc co cmul co cB cQ cmul co cB cT cmul co caddc co cB cQ cT
      caddc co cmul co caddc wph cA cP cS caddc co cmul co cA cP cmul co cA cS
      cmul co caddc co wph cA cP cS ppjadd.1 ppjadd.4 ppjadd.7 adddid eqcomd
      wph cB cQ cT caddc co cmul co cB cQ cmul co cB cT cmul co caddc co wph
      cB cQ cT ppjadd.2 ppjadd.5 ppjadd.8 adddid eqcomd oveq12d eqtrd wph cC
      cR cU caddc co cmul co cC cR cmul co cC cU cmul co caddc co wph cC cR cU
      ppjadd.3 ppjadd.6 ppjadd.9 adddid eqcomd oveq12d eqtrd $.
  $}

  ${
    ppjsub.1 $e |- ( ph -> A e. CC ) $.
    ppjsub.2 $e |- ( ph -> B e. CC ) $.
    ppjsub.3 $e |- ( ph -> C e. CC ) $.
    ppjsub.4 $e |- ( ph -> P e. CC ) $.
    ppjsub.5 $e |- ( ph -> Q e. CC ) $.
    ppjsub.6 $e |- ( ph -> R e. CC ) $.
    ppjsub.7 $e |- ( ph -> S e. CC ) $.
    ppjsub.8 $e |- ( ph -> T e. CC ) $.
    ppjsub.9 $e |- ( ph -> U e. CC ) $.
    $( Linearity of the weighted sum in its three arguments, for subtraction.
       $)
    ppjsub $p |- ( ph -> ( ( ( ( A x. P ) + ( B x. Q ) ) - ( C x. R ) ) - ( (
      ( A x. S ) + ( B x. T ) ) - ( C x. U ) ) ) = ( ( ( A x. ( P - S ) ) + (
      B x. ( Q - T ) ) ) - ( C x. ( R - U ) ) ) ) $=
      wph cA cP cmul co cB cQ cmul co caddc co cC cR cmul co cmin co cA cS
      cmul co cB cT cmul co caddc co cC cU cmul co cmin co cmin co cA cP cmul
      co cB cQ cmul co caddc co cA cS cmul co cB cT cmul co caddc co cmin co
      cC cR cmul co cC cU cmul co cmin co cmin co cA cP cS cmin co cmul co cB
      cQ cT cmin co cmul co caddc co cC cR cU cmin co cmul co cmin co wph cA
      cP cmul co cB cQ cmul co caddc co cC cR cmul co cA cS cmul co cB cT cmul
      co caddc co cC cU cmul co wph cA cP cmul co cB cQ cmul co wph cA cP
      ppjsub.1 ppjsub.4 mulcld wph cB cQ ppjsub.2 ppjsub.5 mulcld addcld wph
      cC cR ppjsub.3 ppjsub.6 mulcld wph cA cS cmul co cB cT cmul co wph cA cS
      ppjsub.1 ppjsub.7 mulcld wph cB cT ppjsub.2 ppjsub.8 mulcld addcld wph
      cC cU ppjsub.3 ppjsub.9 mulcld sub4d wph cA cP cmul co cB cQ cmul co
      caddc co cA cS cmul co cB cT cmul co caddc co cmin co cA cP cS cmin co
      cmul co cB cQ cT cmin co cmul co caddc co cC cR cmul co cC cU cmul co
      cmin co cC cR cU cmin co cmul co cmin wph cA cP cmul co cB cQ cmul co
      caddc co cA cS cmul co cB cT cmul co caddc co cmin co cA cP cmul co cA
      cS cmul co cmin co cB cQ cmul co cB cT cmul co cmin co caddc co cA cP cS
      cmin co cmul co cB cQ cT cmin co cmul co caddc co wph cA cP cmul co cB
      cQ cmul co cA cS cmul co cB cT cmul co wph cA cP ppjsub.1 ppjsub.4
      mulcld wph cB cQ ppjsub.2 ppjsub.5 mulcld wph cA cS ppjsub.1 ppjsub.7
      mulcld wph cB cT ppjsub.2 ppjsub.8 mulcld addsub4d wph cA cP cmul co cA
      cS cmul co cmin co cA cP cS cmin co cmul co cB cQ cmul co cB cT cmul co
      cmin co cB cQ cT cmin co cmul co caddc wph cA cP cS cmin co cmul co cA
      cP cmul co cA cS cmul co cmin co wph cA cP cS ppjsub.1 ppjsub.4 ppjsub.7
      subdid eqcomd wph cB cQ cT cmin co cmul co cB cQ cmul co cB cT cmul co
      cmin co wph cB cQ cT ppjsub.2 ppjsub.5 ppjsub.8 subdid eqcomd oveq12d
      eqtrd wph cC cR cU cmin co cmul co cC cR cmul co cC cU cmul co cmin co
      wph cC cR cU ppjsub.3 ppjsub.6 ppjsub.9 subdid eqcomd oveq12d eqtrd $.
  $}

  ${
    ppjform.1 $e |- ( ph -> C e. CC ) $.
    ppjform.2 $e |- ( ph -> E e. CC ) $.
    ppjform.3 $e |- ( ph -> X e. CC ) $.
    ppjform.4 $e |- ( ph -> U e. CC ) $.
    ppjform.5 $e |- ( ph -> Y e. CC ) $.
    ppjform.6 $e |- ( ph -> V e. CC ) $.
    $( Collect the two spatial squares and the time coordinate into the three
       entries of the Gram matrix. $)
    ppjform $p |- ( ph -> ( ( 9 x. ( ( C - E ) x. ( C - E ) ) ) - ( ( ( ( C x.
      Y ) - ( E x. X ) ) x. ( ( C x. Y ) - ( E x. X ) ) ) + ( ( ( C x. V ) - (
      E x. U ) ) x. ( ( C x. V ) - ( E x. U ) ) ) ) ) = ( ( ( ( C x. C ) x. (
      9 - ( ( Y x. Y ) + ( V x. V ) ) ) ) + ( ( E x. E ) x. ( 9 - ( ( X x. X )
      + ( U x. U ) ) ) ) ) - ( ( 2 x. ( C x. E ) ) x. ( 9 - ( ( X x. Y ) + ( U
      x. V ) ) ) ) ) ) $=
      wph c9 cC cE cmin co cC cE cmin co cmul co cmul co cC cY cmul co cE cX
      cmul co cmin co cC cY cmul co cE cX cmul co cmin co cmul co cC cV cmul
      co cE cU cmul co cmin co cC cV cmul co cE cU cmul co cmin co cmul co
      caddc co cmin co cC cC cmul co c9 cmul co cE cE cmul co c9 cmul co caddc
      co c2 cC cE cmul co cmul co c9 cmul co cmin co cC cC cmul co cY cY cmul
      co cV cV cmul co caddc co cmul co cE cE cmul co cX cX cmul co cU cU cmul
      co caddc co cmul co caddc co c2 cC cE cmul co cmul co cX cY cmul co cU
      cV cmul co caddc co cmul co cmin co cmin co cC cC cmul co c9 cY cY cmul
      co cV cV cmul co caddc co cmin co cmul co cE cE cmul co c9 cX cX cmul co
      cU cU cmul co caddc co cmin co cmul co caddc co c2 cC cE cmul co cmul co
      c9 cX cY cmul co cU cV cmul co caddc co cmin co cmul co cmin co wph c9
      cC cE cmin co cC cE cmin co cmul co cmul co cC cC cmul co c9 cmul co cE
      cE cmul co c9 cmul co caddc co c2 cC cE cmul co cmul co c9 cmul co cmin
      co cC cY cmul co cE cX cmul co cmin co cC cY cmul co cE cX cmul co cmin
      co cmul co cC cV cmul co cE cU cmul co cmin co cC cV cmul co cE cU cmul
      co cmin co cmul co caddc co cC cC cmul co cY cY cmul co cV cV cmul co
      caddc co cmul co cE cE cmul co cX cX cmul co cU cU cmul co caddc co cmul
      co caddc co c2 cC cE cmul co cmul co cX cY cmul co cU cV cmul co caddc
      co cmul co cmin co cmin wph cC cE ppjform.1 ppjform.2 ppjhom wph cC cY
      cmul co cE cX cmul co cmin co cC cY cmul co cE cX cmul co cmin co cmul
      co cC cV cmul co cE cU cmul co cmin co cC cV cmul co cE cU cmul co cmin
      co cmul co caddc co cC cC cmul co cY cY cmul co cmul co cE cE cmul co cX
      cX cmul co cmul co caddc co c2 cC cE cmul co cmul co cX cY cmul co cmul
      co cmin co cC cC cmul co cV cV cmul co cmul co cE cE cmul co cU cU cmul
      co cmul co caddc co c2 cC cE cmul co cmul co cU cV cmul co cmul co cmin
      co caddc co cC cC cmul co cY cY cmul co cV cV cmul co caddc co cmul co
      cE cE cmul co cX cX cmul co cU cU cmul co caddc co cmul co caddc co c2
      cC cE cmul co cmul co cX cY cmul co cU cV cmul co caddc co cmul co cmin
      co wph cC cY cmul co cE cX cmul co cmin co cC cY cmul co cE cX cmul co
      cmin co cmul co cC cC cmul co cY cY cmul co cmul co cE cE cmul co cX cX
      cmul co cmul co caddc co c2 cC cE cmul co cmul co cX cY cmul co cmul co
      cmin co cC cV cmul co cE cU cmul co cmin co cC cV cmul co cE cU cmul co
      cmin co cmul co cC cC cmul co cV cV cmul co cmul co cE cE cmul co cU cU
      cmul co cmul co caddc co c2 cC cE cmul co cmul co cU cV cmul co cmul co
      cmin co caddc wph cC cE cX cY ppjform.1 ppjform.2 ppjform.3 ppjform.5
      ppjcoord wph cC cE cU cV ppjform.1 ppjform.2 ppjform.4 ppjform.6
      ppjcoord oveq12d wph cC cC cmul co cE cE cmul co c2 cC cE cmul co cmul
      co cY cY cmul co cX cX cmul co cX cY cmul co cV cV cmul co cU cU cmul co
      cU cV cmul co wph cC cC ppjform.1 ppjform.1 mulcld wph cE cE ppjform.2
      ppjform.2 mulcld wph c2 cC cE cmul co wph 2cnd wph cC cE ppjform.1
      ppjform.2 mulcld mulcld wph cY cY ppjform.5 ppjform.5 mulcld wph cX cX
      ppjform.3 ppjform.3 mulcld wph cX cY ppjform.3 ppjform.5 mulcld wph cV
      cV ppjform.6 ppjform.6 mulcld wph cU cU ppjform.4 ppjform.4 mulcld wph
      cU cV ppjform.4 ppjform.6 mulcld ppjadd eqtrd oveq12d wph cC cC cmul co
      cE cE cmul co c2 cC cE cmul co cmul co c9 c9 c9 cY cY cmul co cV cV cmul
      co caddc co cX cX cmul co cU cU cmul co caddc co cX cY cmul co cU cV
      cmul co caddc co wph cC cC ppjform.1 ppjform.1 mulcld wph cE cE
      ppjform.2 ppjform.2 mulcld wph c2 cC cE cmul co wph 2cnd wph cC cE
      ppjform.1 ppjform.2 mulcld mulcld wph c9 c9 cr wcel wph 9re a1i recnd
      wph c9 c9 cr wcel wph 9re a1i recnd wph c9 c9 cr wcel wph 9re a1i recnd
      wph cY cY cmul co cV cV cmul co wph cY cY ppjform.5 ppjform.5 mulcld wph
      cV cV ppjform.6 ppjform.6 mulcld addcld wph cX cX cmul co cU cU cmul co
      wph cX cX ppjform.3 ppjform.3 mulcld wph cU cU ppjform.4 ppjform.4
      mulcld addcld wph cX cY cmul co cU cV cmul co wph cX cY ppjform.3
      ppjform.5 mulcld wph cU cV ppjform.4 ppjform.6 mulcld addcld ppjsub
      eqtrd $.
  $}

  ${
    ppjfac.1 $e |- ( ph -> A e. CC ) $.
    ppjfac.2 $e |- ( ph -> B e. CC ) $.
    ppjfac.3 $e |- ( ph -> C e. CC ) $.
    ppjfac.4 $e |- ( ph -> E e. CC ) $.
    ppjfac.5 $e |- ( ph -> H e. CC ) $.
    ppjfac.6 $e |- ( ph -> K e. CC ) $.
    ppjfac.7 $e |- ( ph -> R e. CC ) $.
    ppjfac.8 $e |- ( ph -> ( C x. K ) = A ) $.
    ppjfac.9 $e |- ( ph -> ( E x. H ) = B ) $.
    $( Cancel the two height factors in the diagonal and mixed products. $)
    ppjfac $p |- ( ph -> ( ( ( ( C x. C ) x. ( K ^ 2 ) ) + ( ( E x. E ) x. ( H
      ^ 2 ) ) ) - ( ( 2 x. ( C x. E ) ) x. ( ( H x. R ) x. K ) ) ) = ( ( ( A ^
      2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B ) ) x. R ) ) ) $=
      wph cC cC cmul co cK c2 cexp co cmul co cE cE cmul co cH c2 cexp co cmul
      co caddc co cA c2 cexp co cB c2 cexp co caddc co c2 cC cE cmul co cmul
      co cH cR cmul co cK cmul co cmul co c2 cA cB cmul co cmul co cR cmul co
      cmin wph cC cC cmul co cK c2 cexp co cmul co cA c2 cexp co cE cE cmul co
      cH c2 cexp co cmul co cB c2 cexp co caddc wph cC cC cmul co cK c2 cexp
      co cmul co cC cK cmul co c2 cexp co cA c2 cexp co wph cC cC cmul co cK
      c2 cexp co cmul co cC c2 cexp co cK c2 cexp co cmul co cC cK cmul co c2
      cexp co wph cC cC cmul co cC c2 cexp co cK c2 cexp co cmul wph cC c2
      cexp co cC cC cmul co wph cC ppjfac.3 sqvald eqcomd oveq1d wph cC cK
      cmul co c2 cexp co cC c2 cexp co cK c2 cexp co cmul co wph cC cK
      ppjfac.3 ppjfac.6 sqmuld eqcomd eqtrd wph cC cK cmul co cA c2 cexp
      ppjfac.8 oveq1d eqtrd wph cE cE cmul co cH c2 cexp co cmul co cE cH cmul
      co c2 cexp co cB c2 cexp co wph cE cE cmul co cH c2 cexp co cmul co cE
      c2 cexp co cH c2 cexp co cmul co cE cH cmul co c2 cexp co wph cE cE cmul
      co cE c2 cexp co cH c2 cexp co cmul wph cE c2 cexp co cE cE cmul co wph
      cE ppjfac.4 sqvald eqcomd oveq1d wph cE cH cmul co c2 cexp co cE c2 cexp
      co cH c2 cexp co cmul co wph cE cH ppjfac.4 ppjfac.5 sqmuld eqcomd eqtrd
      wph cE cH cmul co cB c2 cexp ppjfac.9 oveq1d eqtrd oveq12d wph c2 cC cE
      cmul co cmul co cH cR cmul co cK cmul co cmul co c2 cC cE cmul co cK cH
      cmul co cmul co cmul co cR cmul co c2 cA cB cmul co cmul co cR cmul co
      wph c2 cC cE cmul co cmul co cH cR cmul co cK cmul co cmul co c2 cC cE
      cmul co cmul co cK cH cmul co cR cmul co cmul co c2 cC cE cmul co cK cH
      cmul co cmul co cmul co cR cmul co wph cH cR cmul co cK cmul co cK cH
      cmul co cR cmul co c2 cC cE cmul co cmul co cmul wph cH cR cmul co cK
      cmul co cH cK cmul co cR cmul co cK cH cmul co cR cmul co wph cH cR cK
      ppjfac.5 ppjfac.7 ppjfac.6 mul32d wph cH cK cmul co cK cH cmul co cR
      cmul wph cH cK ppjfac.5 ppjfac.6 mulcomd oveq1d eqtrd oveq2d wph c2 cC
      cE cmul co cmul co cK cH cmul co cR cmul co cmul co c2 cC cE cmul co
      cmul co cK cH cmul co cmul co cR cmul co c2 cC cE cmul co cK cH cmul co
      cmul co cmul co cR cmul co wph c2 cC cE cmul co cmul co cK cH cmul co
      cmul co cR cmul co c2 cC cE cmul co cmul co cK cH cmul co cR cmul co
      cmul co wph c2 cC cE cmul co cmul co cK cH cmul co cR wph c2 cC cE cmul
      co wph 2cnd wph cC cE ppjfac.3 ppjfac.4 mulcld mulcld wph cK cH ppjfac.6
      ppjfac.5 mulcld ppjfac.7 mulassd eqcomd wph c2 cC cE cmul co cmul co cK
      cH cmul co cmul co c2 cC cE cmul co cK cH cmul co cmul co cmul co cR
      cmul wph c2 cC cE cmul co cK cH cmul co wph 2cnd wph cC cE ppjfac.3
      ppjfac.4 mulcld wph cK cH ppjfac.6 ppjfac.5 mulcld mulassd oveq1d eqtrd
      eqtrd wph c2 cC cE cmul co cK cH cmul co cmul co cmul co c2 cA cB cmul
      co cmul co cR cmul wph cC cE cmul co cK cH cmul co cmul co cA cB cmul co
      c2 cmul wph cC cE cmul co cK cH cmul co cmul co cC cK cmul co cE cH cmul
      co cmul co cA cB cmul co wph cC cE cK cH ppjfac.3 ppjfac.4 ppjfac.6
      ppjfac.5 mul4d wph cC cK cmul co cA cE cH cmul co cB cmul ppjfac.8
      ppjfac.9 oveq12d eqtrd oveq2d oveq1d eqtrd oveq12d $.
  $}

  ${
    ppjnz.1 $e |- ( ph -> W e. RR ) $.
    ppjnz.2 $e |- ( ph -> L e. RR ) $.
    ppjnz.3 $e |- ( ph -> M e. RR ) $.
    ppjnz.4 $e |- ( ph -> ( ( 9 x. ( W x. W ) ) - ( ( L x. L ) + ( M x. M ) )
      ) = 1 ) $.
    $( A real vector of unit norm has nonzero time coordinate. $)
    ppjnz $p |- ( ph -> W =/= 0 ) $=
      wph cW cW wph cW ppjnz.1 recnd wph cW ppjnz.1 recnd wph c9 cW cW cmul co
      wph c9 c9 cr wcel wph 9re a1i recnd wph cW cW wph cW ppjnz.1 recnd wph
      cW ppjnz.1 recnd mulcld wph c9 cW cW cmul co cmul co wph cc0 c1 cL cL
      cmul co cM cM cmul co caddc co caddc co c9 cW cW cmul co cmul co clt wph
      c1 cL cL cmul co cM cM cmul co caddc co wph 1red wph cL cL cmul co cM cM
      cmul co wph cL cL ppjnz.2 ppjnz.2 remulcld wph cM cM ppjnz.3 ppjnz.3
      remulcld readdcld cc0 c1 clt wbr wph 0lt1 a1i wph cL cL cmul co cM cM
      cmul co wph cL cL ppjnz.2 ppjnz.2 remulcld wph cM cM ppjnz.3 ppjnz.3
      remulcld wph cL ppjnz.2 msqge0d wph cM ppjnz.3 msqge0d addge0d addgtge0d
      wph c9 cW cW cmul co cmul co cL cL cmul co cM cM cmul co caddc co cmin
      co c1 wceq c1 cL cL cmul co cM cM cmul co caddc co caddc co c9 cW cW
      cmul co cmul co wceq ppjnz.4 wph c9 cW cW cmul co cmul co cL cL cmul co
      cM cM cmul co caddc co c1 wph c9 cW cW cmul co wph c9 c9 cr wcel wph 9re
      a1i recnd wph cW cW wph cW ppjnz.1 recnd wph cW ppjnz.1 recnd mulcld
      mulcld wph cL cL cmul co cM cM cmul co wph cL cL wph cL ppjnz.2 recnd
      wph cL ppjnz.2 recnd mulcld wph cM cM wph cM ppjnz.3 recnd wph cM
      ppjnz.3 recnd mulcld addcld wph 1cnd subadd2d mpbid breqtrd gt0ne0d
      mulne0bbd mulne0bad $.
  $}

  ${
    ppjquot.1 $e |- ( ph -> W e. RR ) $.
    ppjquot.2 $e |- ( ph -> L e. RR ) $.
    ppjquot.3 $e |- ( ph -> M e. RR ) $.
    ppjquot.4 $e |- ( ph -> ( ( 9 x. ( W x. W ) ) - ( ( L x. L ) + ( M x. M )
      ) ) = 1 ) $.
    $( The projected point has squared height equal to the reciprocal of the
       squared time coordinate. $)
    ppjquot $p |- ( ph -> ( 9 - ( ( ( L / W ) x. ( L / W ) ) + ( ( M / W ) x.
      ( M / W ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $=
      wph c9 cL cW cdiv co cL cW cdiv co cmul co cM cW cdiv co cM cW cdiv co
      cmul co caddc co cmin co c1 cW cW cmul co cdiv co c1 cW c2 cexp co cdiv
      co wph c9 cL cW cdiv co cL cW cdiv co cmul co cM cW cdiv co cM cW cdiv
      co cmul co caddc co cmin co c9 cW cW cmul co cmul co cL cL cmul co cM cM
      cmul co caddc co cmin co cW cW cmul co cdiv co c1 cW cW cmul co cdiv co
      wph c9 cL cW cdiv co cL cW cdiv co cmul co cM cW cdiv co cM cW cdiv co
      cmul co caddc co cmin co c9 cW cW cmul co cmul co cW cW cmul co cdiv co
      cL cL cmul co cM cM cmul co caddc co cW cW cmul co cdiv co cmin co c9 cW
      cW cmul co cmul co cL cL cmul co cM cM cmul co caddc co cmin co cW cW
      cmul co cdiv co wph c9 c9 cW cW cmul co cmul co cW cW cmul co cdiv co cL
      cW cdiv co cL cW cdiv co cmul co cM cW cdiv co cM cW cdiv co cmul co
      caddc co cL cL cmul co cM cM cmul co caddc co cW cW cmul co cdiv co cmin
      wph c9 cW cW cmul co cmul co cW cW cmul co cdiv co c9 wph c9 cW cW cmul
      co wph c9 c9 cr wcel wph 9re a1i recnd wph cW cW wph cW ppjquot.1 recnd
      wph cW ppjquot.1 recnd mulcld wph cW cW wph cW ppjquot.1 recnd wph cW
      ppjquot.1 recnd wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4
      ppjnz wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4 ppjnz mulne0d
      divcan4d eqcomd wph cL cW cdiv co cL cW cdiv co cmul co cM cW cdiv co cM
      cW cdiv co cmul co caddc co cL cL cmul co cW cW cmul co cdiv co cM cM
      cmul co cW cW cmul co cdiv co caddc co cL cL cmul co cM cM cmul co caddc
      co cW cW cmul co cdiv co wph cL cW cdiv co cL cW cdiv co cmul co cL cL
      cmul co cW cW cmul co cdiv co cM cW cdiv co cM cW cdiv co cmul co cM cM
      cmul co cW cW cmul co cdiv co caddc wph cL cW cL cW wph cL ppjquot.2
      recnd wph cW ppjquot.1 recnd wph cL ppjquot.2 recnd wph cW ppjquot.1
      recnd wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4 ppjnz wph cL
      cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4 ppjnz divmuldivd wph cM cW
      cM cW wph cM ppjquot.3 recnd wph cW ppjquot.1 recnd wph cM ppjquot.3
      recnd wph cW ppjquot.1 recnd wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3
      ppjquot.4 ppjnz wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4
      ppjnz divmuldivd oveq12d wph cL cL cmul co cM cM cmul co caddc co cW cW
      cmul co cdiv co cL cL cmul co cW cW cmul co cdiv co cM cM cmul co cW cW
      cmul co cdiv co caddc co wph cL cL cmul co cM cM cmul co cW cW cmul co
      wph cL cL wph cL ppjquot.2 recnd wph cL ppjquot.2 recnd mulcld wph cM cM
      wph cM ppjquot.3 recnd wph cM ppjquot.3 recnd mulcld wph cW cW wph cW
      ppjquot.1 recnd wph cW ppjquot.1 recnd mulcld wph cW cW wph cW ppjquot.1
      recnd wph cW ppjquot.1 recnd wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3
      ppjquot.4 ppjnz wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4
      ppjnz mulne0d divdird eqcomd eqtrd oveq12d wph c9 cW cW cmul co cmul co
      cL cL cmul co cM cM cmul co caddc co cmin co cW cW cmul co cdiv co c9 cW
      cW cmul co cmul co cW cW cmul co cdiv co cL cL cmul co cM cM cmul co
      caddc co cW cW cmul co cdiv co cmin co wph c9 cW cW cmul co cmul co cL
      cL cmul co cM cM cmul co caddc co cW cW cmul co wph c9 cW cW cmul co wph
      c9 c9 cr wcel wph 9re a1i recnd wph cW cW wph cW ppjquot.1 recnd wph cW
      ppjquot.1 recnd mulcld mulcld wph cL cL cmul co cM cM cmul co wph cL cL
      wph cL ppjquot.2 recnd wph cL ppjquot.2 recnd mulcld wph cM cM wph cM
      ppjquot.3 recnd wph cM ppjquot.3 recnd mulcld addcld wph cW cW wph cW
      ppjquot.1 recnd wph cW ppjquot.1 recnd mulcld wph cW cW wph cW ppjquot.1
      recnd wph cW ppjquot.1 recnd wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3
      ppjquot.4 ppjnz wph cL cM cW ppjquot.1 ppjquot.2 ppjquot.3 ppjquot.4
      ppjnz mulne0d divsubdird eqcomd eqtrd wph c9 cW cW cmul co cmul co cL cL
      cmul co cM cM cmul co caddc co cmin co c1 cW cW cmul co cdiv ppjquot.4
      oveq1d eqtrd wph cW cW cmul co cW c2 cexp co c1 cdiv wph cW c2 cexp co
      cW cW cmul co wph cW wph cW ppjquot.1 recnd sqvald eqcomd oveq2d eqtrd
      $.
  $}

  ${
    ppjcre.1 $e |- ( ph -> A e. RR ) $.
    ppjcre.2 $e |- ( ph -> B e. RR ) $.
    ppjcre.3 $e |- ( ph -> R e. RR ) $.
    ppjcre.4 $e |- ( ph -> H e. RR ) $.
    ppjcre.5 $e |- ( ph -> K e. RR ) $.
    ppjcre.6 $e |- ( ph -> X e. RR ) $.
    ppjcre.7 $e |- ( ph -> U e. RR ) $.
    ppjcre.8 $e |- ( ph -> Y e. RR ) $.
    ppjcre.9 $e |- ( ph -> V e. RR ) $.
    ppjcre.10 $e |- ( ph -> 0 < H ) $.
    ppjcre.11 $e |- ( ph -> 0 < K ) $.
    ppjcre.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjcre.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjcre.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjcre.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R )
      x. K ) ) $.
    ppjcre.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjcre.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjcre.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjcre.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjcre.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( Real closure of the homogeneous coefficient C. $)
    ppjcre $p |- ( ph -> C e. RR ) $=
      wph cC cA cK cdiv co cr ppjcre.16 wph cA cK ppjcre.1 ppjcre.5 wph cK
      ppjcre.11 gt0ne0d redivcld eqeltrd $.
  $}

  ${
    ppjere.1 $e |- ( ph -> A e. RR ) $.
    ppjere.2 $e |- ( ph -> B e. RR ) $.
    ppjere.3 $e |- ( ph -> R e. RR ) $.
    ppjere.4 $e |- ( ph -> H e. RR ) $.
    ppjere.5 $e |- ( ph -> K e. RR ) $.
    ppjere.6 $e |- ( ph -> X e. RR ) $.
    ppjere.7 $e |- ( ph -> U e. RR ) $.
    ppjere.8 $e |- ( ph -> Y e. RR ) $.
    ppjere.9 $e |- ( ph -> V e. RR ) $.
    ppjere.10 $e |- ( ph -> 0 < H ) $.
    ppjere.11 $e |- ( ph -> 0 < K ) $.
    ppjere.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjere.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjere.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjere.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R )
      x. K ) ) $.
    ppjere.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjere.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjere.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjere.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjere.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( Real closure of the homogeneous coefficient E. $)
    ppjere $p |- ( ph -> E e. RR ) $=
      wph cE cB cH cdiv co cr ppjere.17 wph cB cH ppjere.2 ppjere.4 wph cH
      ppjere.10 gt0ne0d redivcld eqeltrd $.
  $}

  ${
    ppjwre.1 $e |- ( ph -> A e. RR ) $.
    ppjwre.2 $e |- ( ph -> B e. RR ) $.
    ppjwre.3 $e |- ( ph -> R e. RR ) $.
    ppjwre.4 $e |- ( ph -> H e. RR ) $.
    ppjwre.5 $e |- ( ph -> K e. RR ) $.
    ppjwre.6 $e |- ( ph -> X e. RR ) $.
    ppjwre.7 $e |- ( ph -> U e. RR ) $.
    ppjwre.8 $e |- ( ph -> Y e. RR ) $.
    ppjwre.9 $e |- ( ph -> V e. RR ) $.
    ppjwre.10 $e |- ( ph -> 0 < H ) $.
    ppjwre.11 $e |- ( ph -> 0 < K ) $.
    ppjwre.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjwre.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjwre.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjwre.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R )
      x. K ) ) $.
    ppjwre.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjwre.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjwre.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjwre.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjwre.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( Real closure of the homogeneous coordinate W. $)
    ppjwre $p |- ( ph -> W e. RR ) $=
      wph cW cC cE cmin co cr ppjwre.18 wph cC cE wph cA cB cC cR cU cE cH cK
      cL cM cV cW cX cY ppjwre.1 ppjwre.2 ppjwre.3 ppjwre.4 ppjwre.5 ppjwre.6
      ppjwre.7 ppjwre.8 ppjwre.9 ppjwre.10 ppjwre.11 ppjwre.12 ppjwre.13
      ppjwre.14 ppjwre.15 ppjwre.16 ppjwre.17 ppjwre.18 ppjwre.19 ppjwre.20
      ppjcre wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjwre.1 ppjwre.2
      ppjwre.3 ppjwre.4 ppjwre.5 ppjwre.6 ppjwre.7 ppjwre.8 ppjwre.9 ppjwre.10
      ppjwre.11 ppjwre.12 ppjwre.13 ppjwre.14 ppjwre.15 ppjwre.16 ppjwre.17
      ppjwre.18 ppjwre.19 ppjwre.20 ppjere resubcld eqeltrd $.
  $}

  ${
    ppjlre.1 $e |- ( ph -> A e. RR ) $.
    ppjlre.2 $e |- ( ph -> B e. RR ) $.
    ppjlre.3 $e |- ( ph -> R e. RR ) $.
    ppjlre.4 $e |- ( ph -> H e. RR ) $.
    ppjlre.5 $e |- ( ph -> K e. RR ) $.
    ppjlre.6 $e |- ( ph -> X e. RR ) $.
    ppjlre.7 $e |- ( ph -> U e. RR ) $.
    ppjlre.8 $e |- ( ph -> Y e. RR ) $.
    ppjlre.9 $e |- ( ph -> V e. RR ) $.
    ppjlre.10 $e |- ( ph -> 0 < H ) $.
    ppjlre.11 $e |- ( ph -> 0 < K ) $.
    ppjlre.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjlre.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjlre.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjlre.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R )
      x. K ) ) $.
    ppjlre.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjlre.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjlre.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjlre.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjlre.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( Real closure of the homogeneous coordinate L. $)
    ppjlre $p |- ( ph -> L e. RR ) $=
      wph cL cC cY cmul co cE cX cmul co cmin co cr ppjlre.19 wph cC cY cmul
      co cE cX cmul co wph cC cY wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY
      ppjlre.1 ppjlre.2 ppjlre.3 ppjlre.4 ppjlre.5 ppjlre.6 ppjlre.7 ppjlre.8
      ppjlre.9 ppjlre.10 ppjlre.11 ppjlre.12 ppjlre.13 ppjlre.14 ppjlre.15
      ppjlre.16 ppjlre.17 ppjlre.18 ppjlre.19 ppjlre.20 ppjcre ppjlre.8
      remulcld wph cE cX wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY
      ppjlre.1 ppjlre.2 ppjlre.3 ppjlre.4 ppjlre.5 ppjlre.6 ppjlre.7 ppjlre.8
      ppjlre.9 ppjlre.10 ppjlre.11 ppjlre.12 ppjlre.13 ppjlre.14 ppjlre.15
      ppjlre.16 ppjlre.17 ppjlre.18 ppjlre.19 ppjlre.20 ppjere ppjlre.6
      remulcld resubcld eqeltrd $.
  $}

  ${
    ppjmre.1 $e |- ( ph -> A e. RR ) $.
    ppjmre.2 $e |- ( ph -> B e. RR ) $.
    ppjmre.3 $e |- ( ph -> R e. RR ) $.
    ppjmre.4 $e |- ( ph -> H e. RR ) $.
    ppjmre.5 $e |- ( ph -> K e. RR ) $.
    ppjmre.6 $e |- ( ph -> X e. RR ) $.
    ppjmre.7 $e |- ( ph -> U e. RR ) $.
    ppjmre.8 $e |- ( ph -> Y e. RR ) $.
    ppjmre.9 $e |- ( ph -> V e. RR ) $.
    ppjmre.10 $e |- ( ph -> 0 < H ) $.
    ppjmre.11 $e |- ( ph -> 0 < K ) $.
    ppjmre.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjmre.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjmre.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjmre.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R )
      x. K ) ) $.
    ppjmre.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjmre.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjmre.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjmre.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjmre.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( Real closure of the homogeneous coordinate M. $)
    ppjmre $p |- ( ph -> M e. RR ) $=
      wph cM cC cV cmul co cE cU cmul co cmin co cr ppjmre.20 wph cC cV cmul
      co cE cU cmul co wph cC cV wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY
      ppjmre.1 ppjmre.2 ppjmre.3 ppjmre.4 ppjmre.5 ppjmre.6 ppjmre.7 ppjmre.8
      ppjmre.9 ppjmre.10 ppjmre.11 ppjmre.12 ppjmre.13 ppjmre.14 ppjmre.15
      ppjmre.16 ppjmre.17 ppjmre.18 ppjmre.19 ppjmre.20 ppjcre ppjmre.9
      remulcld wph cE cU wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY
      ppjmre.1 ppjmre.2 ppjmre.3 ppjmre.4 ppjmre.5 ppjmre.6 ppjmre.7 ppjmre.8
      ppjmre.9 ppjmre.10 ppjmre.11 ppjmre.12 ppjmre.13 ppjmre.14 ppjmre.15
      ppjmre.16 ppjmre.17 ppjmre.18 ppjmre.19 ppjmre.20 ppjere ppjmre.7
      remulcld resubcld eqeltrd $.
  $}

  ${
    ppjunit.1 $e |- ( ph -> A e. RR ) $.
    ppjunit.2 $e |- ( ph -> B e. RR ) $.
    ppjunit.3 $e |- ( ph -> R e. RR ) $.
    ppjunit.4 $e |- ( ph -> H e. RR ) $.
    ppjunit.5 $e |- ( ph -> K e. RR ) $.
    ppjunit.6 $e |- ( ph -> X e. RR ) $.
    ppjunit.7 $e |- ( ph -> U e. RR ) $.
    ppjunit.8 $e |- ( ph -> Y e. RR ) $.
    ppjunit.9 $e |- ( ph -> V e. RR ) $.
    ppjunit.10 $e |- ( ph -> 0 < H ) $.
    ppjunit.11 $e |- ( ph -> 0 < K ) $.
    ppjunit.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjunit.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjunit.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjunit.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R
      ) x. K ) ) $.
    ppjunit.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjunit.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjunit.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjunit.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjunit.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( The two-point combination has norm one in homogeneous coordinates. No
       sign assumption on the two coefficients is needed. $)
    ppjunit $p |- ( ph -> ( ( 9 x. ( W x. W ) ) - ( ( L x. L ) + ( M x. M ) )
      ) = 1 ) $=
      wph c9 cW cW cmul co cmul co cL cL cmul co cM cM cmul co caddc co cmin
      co cA c2 cexp co cB c2 cexp co caddc co c2 cA cB cmul co cmul co cR cmul
      co cmin co c1 wph c9 cW cW cmul co cmul co cL cL cmul co cM cM cmul co
      caddc co cmin co cC cC cmul co cK c2 cexp co cmul co cE cE cmul co cH c2
      cexp co cmul co caddc co c2 cC cE cmul co cmul co cH cR cmul co cK cmul
      co cmul co cmin co cA c2 cexp co cB c2 cexp co caddc co c2 cA cB cmul co
      cmul co cR cmul co cmin co wph c9 cW cW cmul co cmul co cL cL cmul co cM
      cM cmul co caddc co cmin co cC cC cmul co c9 cY cY cmul co cV cV cmul co
      caddc co cmin co cmul co cE cE cmul co c9 cX cX cmul co cU cU cmul co
      caddc co cmin co cmul co caddc co c2 cC cE cmul co cmul co c9 cX cY cmul
      co cU cV cmul co caddc co cmin co cmul co cmin co cC cC cmul co cK c2
      cexp co cmul co cE cE cmul co cH c2 cexp co cmul co caddc co c2 cC cE
      cmul co cmul co cH cR cmul co cK cmul co cmul co cmin co wph c9 cW cW
      cmul co cmul co cL cL cmul co cM cM cmul co caddc co cmin co c9 cC cE
      cmin co cC cE cmin co cmul co cmul co cC cY cmul co cE cX cmul co cmin
      co cC cY cmul co cE cX cmul co cmin co cmul co cC cV cmul co cE cU cmul
      co cmin co cC cV cmul co cE cU cmul co cmin co cmul co caddc co cmin co
      cC cC cmul co c9 cY cY cmul co cV cV cmul co caddc co cmin co cmul co cE
      cE cmul co c9 cX cX cmul co cU cU cmul co caddc co cmin co cmul co caddc
      co c2 cC cE cmul co cmul co c9 cX cY cmul co cU cV cmul co caddc co cmin
      co cmul co cmin co wph c9 cW cW cmul co cmul co c9 cC cE cmin co cC cE
      cmin co cmul co cmul co cL cL cmul co cM cM cmul co caddc co cC cY cmul
      co cE cX cmul co cmin co cC cY cmul co cE cX cmul co cmin co cmul co cC
      cV cmul co cE cU cmul co cmin co cC cV cmul co cE cU cmul co cmin co
      cmul co caddc co cmin wph cW cW cmul co cC cE cmin co cC cE cmin co cmul
      co c9 cmul wph cW cC cE cmin co cW cC cE cmin co cmul ppjunit.18
      ppjunit.18 oveq12d oveq2d wph cL cL cmul co cC cY cmul co cE cX cmul co
      cmin co cC cY cmul co cE cX cmul co cmin co cmul co cM cM cmul co cC cV
      cmul co cE cU cmul co cmin co cC cV cmul co cE cU cmul co cmin co cmul
      co caddc wph cL cC cY cmul co cE cX cmul co cmin co cL cC cY cmul co cE
      cX cmul co cmin co cmul ppjunit.19 ppjunit.19 oveq12d wph cM cC cV cmul
      co cE cU cmul co cmin co cM cC cV cmul co cE cU cmul co cmin co cmul
      ppjunit.20 ppjunit.20 oveq12d oveq12d oveq12d wph cC cU cE cV cX cY wph
      cC wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjunit.1 ppjunit.2
      ppjunit.3 ppjunit.4 ppjunit.5 ppjunit.6 ppjunit.7 ppjunit.8 ppjunit.9
      ppjunit.10 ppjunit.11 ppjunit.12 ppjunit.13 ppjunit.14 ppjunit.15
      ppjunit.16 ppjunit.17 ppjunit.18 ppjunit.19 ppjunit.20 ppjcre recnd wph
      cE wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjunit.1 ppjunit.2
      ppjunit.3 ppjunit.4 ppjunit.5 ppjunit.6 ppjunit.7 ppjunit.8 ppjunit.9
      ppjunit.10 ppjunit.11 ppjunit.12 ppjunit.13 ppjunit.14 ppjunit.15
      ppjunit.16 ppjunit.17 ppjunit.18 ppjunit.19 ppjunit.20 ppjere recnd wph
      cX ppjunit.6 recnd wph cU ppjunit.7 recnd wph cY ppjunit.8 recnd wph cV
      ppjunit.9 recnd ppjform eqtrd wph cC cC cmul co c9 cY cY cmul co cV cV
      cmul co caddc co cmin co cmul co cE cE cmul co c9 cX cX cmul co cU cU
      cmul co caddc co cmin co cmul co caddc co cC cC cmul co cK c2 cexp co
      cmul co cE cE cmul co cH c2 cexp co cmul co caddc co c2 cC cE cmul co
      cmul co c9 cX cY cmul co cU cV cmul co caddc co cmin co cmul co c2 cC cE
      cmul co cmul co cH cR cmul co cK cmul co cmul co cmin wph cC cC cmul co
      c9 cY cY cmul co cV cV cmul co caddc co cmin co cmul co cC cC cmul co cK
      c2 cexp co cmul co cE cE cmul co c9 cX cX cmul co cU cU cmul co caddc co
      cmin co cmul co cE cE cmul co cH c2 cexp co cmul co caddc wph c9 cY cY
      cmul co cV cV cmul co caddc co cmin co cK c2 cexp co cC cC cmul co cmul
      ppjunit.14 oveq2d wph c9 cX cX cmul co cU cU cmul co caddc co cmin co cH
      c2 cexp co cE cE cmul co cmul ppjunit.13 oveq2d oveq12d wph c9 cX cY
      cmul co cU cV cmul co caddc co cmin co cH cR cmul co cK cmul co c2 cC cE
      cmul co cmul co cmul ppjunit.15 oveq2d oveq12d eqtrd wph cA cB cC cR cE
      cH cK wph cA ppjunit.1 recnd wph cB ppjunit.2 recnd wph cC wph cA cB cC
      cR cU cE cH cK cL cM cV cW cX cY ppjunit.1 ppjunit.2 ppjunit.3 ppjunit.4
      ppjunit.5 ppjunit.6 ppjunit.7 ppjunit.8 ppjunit.9 ppjunit.10 ppjunit.11
      ppjunit.12 ppjunit.13 ppjunit.14 ppjunit.15 ppjunit.16 ppjunit.17
      ppjunit.18 ppjunit.19 ppjunit.20 ppjcre recnd wph cE wph cA cB cC cR cU
      cE cH cK cL cM cV cW cX cY ppjunit.1 ppjunit.2 ppjunit.3 ppjunit.4
      ppjunit.5 ppjunit.6 ppjunit.7 ppjunit.8 ppjunit.9 ppjunit.10 ppjunit.11
      ppjunit.12 ppjunit.13 ppjunit.14 ppjunit.15 ppjunit.16 ppjunit.17
      ppjunit.18 ppjunit.19 ppjunit.20 ppjere recnd wph cH ppjunit.4 recnd wph
      cK ppjunit.5 recnd wph cR ppjunit.3 recnd wph cC cK cmul co cA cK cdiv
      co cK cmul co cA wph cC cA cK cdiv co cK cmul ppjunit.16 oveq1d wph cA
      cK wph cA ppjunit.1 recnd wph cK ppjunit.5 recnd wph cK ppjunit.11
      gt0ne0d divcan1d eqtrd wph cE cH cmul co cB cH cdiv co cH cmul co cB wph
      cE cB cH cdiv co cH cmul ppjunit.17 oveq1d wph cB cH wph cB ppjunit.2
      recnd wph cH ppjunit.4 recnd wph cH ppjunit.10 gt0ne0d divcan1d eqtrd
      ppjfac eqtrd ppjunit.12 eqtrd $.
  $}

  ${
    ppjwnz.1 $e |- ( ph -> A e. RR ) $.
    ppjwnz.2 $e |- ( ph -> B e. RR ) $.
    ppjwnz.3 $e |- ( ph -> R e. RR ) $.
    ppjwnz.4 $e |- ( ph -> H e. RR ) $.
    ppjwnz.5 $e |- ( ph -> K e. RR ) $.
    ppjwnz.6 $e |- ( ph -> X e. RR ) $.
    ppjwnz.7 $e |- ( ph -> U e. RR ) $.
    ppjwnz.8 $e |- ( ph -> Y e. RR ) $.
    ppjwnz.9 $e |- ( ph -> V e. RR ) $.
    ppjwnz.10 $e |- ( ph -> 0 < H ) $.
    ppjwnz.11 $e |- ( ph -> 0 < K ) $.
    ppjwnz.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjwnz.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjwnz.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjwnz.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R )
      x. K ) ) $.
    ppjwnz.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjwnz.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjwnz.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjwnz.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjwnz.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( The denominator for the projective image does not vanish. $)
    ppjwnz $p |- ( ph -> W =/= 0 ) $=
      wph cL cM cW wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjwnz.1
      ppjwnz.2 ppjwnz.3 ppjwnz.4 ppjwnz.5 ppjwnz.6 ppjwnz.7 ppjwnz.8 ppjwnz.9
      ppjwnz.10 ppjwnz.11 ppjwnz.12 ppjwnz.13 ppjwnz.14 ppjwnz.15 ppjwnz.16
      ppjwnz.17 ppjwnz.18 ppjwnz.19 ppjwnz.20 ppjwre wph cA cB cC cR cU cE cH
      cK cL cM cV cW cX cY ppjwnz.1 ppjwnz.2 ppjwnz.3 ppjwnz.4 ppjwnz.5
      ppjwnz.6 ppjwnz.7 ppjwnz.8 ppjwnz.9 ppjwnz.10 ppjwnz.11 ppjwnz.12
      ppjwnz.13 ppjwnz.14 ppjwnz.15 ppjwnz.16 ppjwnz.17 ppjwnz.18 ppjwnz.19
      ppjwnz.20 ppjlre wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjwnz.1
      ppjwnz.2 ppjwnz.3 ppjwnz.4 ppjwnz.5 ppjwnz.6 ppjwnz.7 ppjwnz.8 ppjwnz.9
      ppjwnz.10 ppjwnz.11 ppjwnz.12 ppjwnz.13 ppjwnz.14 ppjwnz.15 ppjwnz.16
      ppjwnz.17 ppjwnz.18 ppjwnz.19 ppjwnz.20 ppjmre wph cA cB cC cR cU cE cH
      cK cL cM cV cW cX cY ppjwnz.1 ppjwnz.2 ppjwnz.3 ppjwnz.4 ppjwnz.5
      ppjwnz.6 ppjwnz.7 ppjwnz.8 ppjwnz.9 ppjwnz.10 ppjwnz.11 ppjwnz.12
      ppjwnz.13 ppjwnz.14 ppjwnz.15 ppjwnz.16 ppjwnz.17 ppjwnz.18 ppjwnz.19
      ppjwnz.20 ppjunit ppjnz $.
  $}

  ${
    ppjproj.1 $e |- ( ph -> A e. RR ) $.
    ppjproj.2 $e |- ( ph -> B e. RR ) $.
    ppjproj.3 $e |- ( ph -> R e. RR ) $.
    ppjproj.4 $e |- ( ph -> H e. RR ) $.
    ppjproj.5 $e |- ( ph -> K e. RR ) $.
    ppjproj.6 $e |- ( ph -> X e. RR ) $.
    ppjproj.7 $e |- ( ph -> U e. RR ) $.
    ppjproj.8 $e |- ( ph -> Y e. RR ) $.
    ppjproj.9 $e |- ( ph -> V e. RR ) $.
    ppjproj.10 $e |- ( ph -> 0 < H ) $.
    ppjproj.11 $e |- ( ph -> 0 < K ) $.
    ppjproj.12 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x. B )
      ) x. R ) ) = 1 ) $.
    ppjproj.13 $e |- ( ph -> ( 9 - ( ( X x. X ) + ( U x. U ) ) ) = ( H ^ 2 ) )
      $.
    ppjproj.14 $e |- ( ph -> ( 9 - ( ( Y x. Y ) + ( V x. V ) ) ) = ( K ^ 2 ) )
      $.
    ppjproj.15 $e |- ( ph -> ( 9 - ( ( X x. Y ) + ( U x. V ) ) ) = ( ( H x. R
      ) x. K ) ) $.
    ppjproj.16 $e |- ( ph -> C = ( A / K ) ) $.
    ppjproj.17 $e |- ( ph -> E = ( B / H ) ) $.
    ppjproj.18 $e |- ( ph -> W = ( C - E ) ) $.
    ppjproj.19 $e |- ( ph -> L = ( ( C x. Y ) - ( E x. X ) ) ) $.
    ppjproj.20 $e |- ( ph -> M = ( ( C x. V ) - ( E x. U ) ) ) $.
    $( Project the unit combination to the disk and compute its squared
       height. $)
    ppjproj $p |- ( ph -> ( 9 - ( ( ( L / W ) x. ( L / W ) ) + ( ( M / W ) x.
      ( M / W ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $=
      wph cL cM cW wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjproj.1
      ppjproj.2 ppjproj.3 ppjproj.4 ppjproj.5 ppjproj.6 ppjproj.7 ppjproj.8
      ppjproj.9 ppjproj.10 ppjproj.11 ppjproj.12 ppjproj.13 ppjproj.14
      ppjproj.15 ppjproj.16 ppjproj.17 ppjproj.18 ppjproj.19 ppjproj.20 ppjwre
      wph cA cB cC cR cU cE cH cK cL cM cV cW cX cY ppjproj.1 ppjproj.2
      ppjproj.3 ppjproj.4 ppjproj.5 ppjproj.6 ppjproj.7 ppjproj.8 ppjproj.9
      ppjproj.10 ppjproj.11 ppjproj.12 ppjproj.13 ppjproj.14 ppjproj.15
      ppjproj.16 ppjproj.17 ppjproj.18 ppjproj.19 ppjproj.20 ppjlre wph cA cB
      cC cR cU cE cH cK cL cM cV cW cX cY ppjproj.1 ppjproj.2 ppjproj.3
      ppjproj.4 ppjproj.5 ppjproj.6 ppjproj.7 ppjproj.8 ppjproj.9 ppjproj.10
      ppjproj.11 ppjproj.12 ppjproj.13 ppjproj.14 ppjproj.15 ppjproj.16
      ppjproj.17 ppjproj.18 ppjproj.19 ppjproj.20 ppjmre wph cA cB cC cR cU cE
      cH cK cL cM cV cW cX cY ppjproj.1 ppjproj.2 ppjproj.3 ppjproj.4
      ppjproj.5 ppjproj.6 ppjproj.7 ppjproj.8 ppjproj.9 ppjproj.10 ppjproj.11
      ppjproj.12 ppjproj.13 ppjproj.14 ppjproj.15 ppjproj.16 ppjproj.17
      ppjproj.18 ppjproj.19 ppjproj.20 ppjunit ppjquot $.
  $}
