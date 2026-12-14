  ${
    ppmcpeq.1 $e |- ( ph -> X = A ) $.
    ppmcpeq.2 $e |- ( ph -> Y = B ) $.
    ppmcpeq.3 $e |- ( ph -> Z = C ) $.
    ppmcpeq.4 $e |- ( ph -> U = V ) $.
    $( The comparison expression respects equality of its four squared Lorentz
      inputs. This step uses congruence of functions only. $)
    ppmcpeq $p |- ( ph -> ( ( ( ( ( sqrt ` Y ) + ( ( sqrt ` X ) x. ( sqrt ` ( (
      Y - 1 ) / ( X - 1 ) ) ) ) ) x. ( sqrt ` U ) ) - ( ( sqrt ` ( ( Y - 1 ) /
      ( X - 1 ) ) ) x. ( sqrt ` Z ) ) ) ^ 2 ) = ( ( ( ( ( sqrt ` B ) + ( ( sqrt
      ` A ) x. ( sqrt ` ( ( B - 1 ) / ( A - 1 ) ) ) ) ) x. ( sqrt ` V ) ) - ( (
      sqrt ` ( ( B - 1 ) / ( A - 1 ) ) ) x. ( sqrt ` C ) ) ) ^ 2 ) ) $=
      wph cY csqrt cfv cX csqrt cfv cY c1 cmin co cX c1 cmin co cdiv co csqrt
        cfv cmul co caddc co cU csqrt cfv cmul co cY c1 cmin co cX c1 cmin co
        cdiv co csqrt cfv cZ csqrt cfv cmul co cmin co cB csqrt cfv cA csqrt
        cfv cB c1 cmin co cA c1 cmin co cdiv co csqrt cfv cmul co caddc co cV
        csqrt cfv cmul co cB c1 cmin co cA c1 cmin co cdiv co csqrt cfv cC
        csqrt cfv cmul co cmin co c2 cexp wph cY csqrt cfv cX csqrt cfv cY c1
        cmin co cX c1 cmin co cdiv co csqrt cfv cmul co caddc co cU csqrt cfv
        cmul co cB csqrt cfv cA csqrt cfv cB c1 cmin co cA c1 cmin co cdiv co
        csqrt cfv cmul co caddc co cV csqrt cfv cmul co cY c1 cmin co cX c1
        cmin co cdiv co csqrt cfv cZ csqrt cfv cmul co cB c1 cmin co cA c1 cmin
        co cdiv co csqrt cfv cC csqrt cfv cmul co cmin wph cY csqrt cfv cX
        csqrt cfv cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cmul co caddc
        co cB csqrt cfv cA csqrt cfv cB c1 cmin co cA c1 cmin co cdiv co csqrt
        cfv cmul co caddc co cU csqrt cfv cV csqrt cfv cmul wph cY csqrt cfv cB
        csqrt cfv cX csqrt cfv cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv
        cmul co cA csqrt cfv cB c1 cmin co cA c1 cmin co cdiv co csqrt cfv cmul
        co caddc wph cY cB csqrt ppmcpeq.2 fveq2d wph cX csqrt cfv cA csqrt cfv
        cY c1 cmin co cX c1 cmin co cdiv co csqrt cfv cB c1 cmin co cA c1 cmin
        co cdiv co csqrt cfv cmul wph cX cA csqrt ppmcpeq.1 fveq2d wph cY c1
        cmin co cX c1 cmin co cdiv co cB c1 cmin co cA c1 cmin co cdiv co csqrt
        wph cY c1 cmin co cB c1 cmin co cX c1 cmin co cA c1 cmin co cdiv wph cY
        cB c1 cmin ppmcpeq.2 oveq1d wph cX cA c1 cmin ppmcpeq.1 oveq1d oveq12d
        fveq2d oveq12d oveq12d wph cU cV csqrt ppmcpeq.4 fveq2d oveq12d wph cY
        c1 cmin co cX c1 cmin co cdiv co csqrt cfv cB c1 cmin co cA c1 cmin co
        cdiv co csqrt cfv cZ csqrt cfv cC csqrt cfv cmul wph cY c1 cmin co cX
        c1 cmin co cdiv co cB c1 cmin co cA c1 cmin co cdiv co csqrt wph cY c1
        cmin co cB c1 cmin co cX c1 cmin co cA c1 cmin co cdiv wph cY cB c1
        cmin ppmcpeq.2 oveq1d wph cX cA c1 cmin ppmcpeq.1 oveq1d oveq12d fveq2d
        wph cZ cC csqrt ppmcpeq.3 fveq2d oveq12d oveq12d oveq1d $.
  $}

  ${
    ppmcpbi.1 $e |- ( ph -> X = A ) $.
    ppmcpbi.2 $e |- ( ph -> Y = B ) $.
    ppmcpbi.3 $e |- ( ph -> Z = C ) $.
    ppmcpbi.4 $e |- ( ph -> U = V ) $.
    $( Change of variables in the comparison law. $)
    ppmcpbi $p |- ( ph -> ( ( ( X =/= Y /\ Y e. ( X I Z ) ) -> ( Z D U ) = ( (
      ( ( ( sqrt ` ( Y D Z ) ) + ( ( sqrt ` ( X D Y ) ) x. ( sqrt ` ( ( ( Y D Z
      ) - 1 ) / ( ( X D Y ) - 1 ) ) ) ) ) x. ( sqrt ` ( Y D U ) ) ) - ( ( sqrt
      ` ( ( ( Y D Z ) - 1 ) / ( ( X D Y ) - 1 ) ) ) x. ( sqrt ` ( X D U ) ) ) )
      ^ 2 ) ) <-> ( ( A =/= B /\ B e. ( A I C ) ) -> ( C D V ) = ( ( ( ( ( sqrt
      ` ( B D C ) ) + ( ( sqrt ` ( A D B ) ) x. ( sqrt ` ( ( ( B D C ) - 1 ) /
      ( ( A D B ) - 1 ) ) ) ) ) x. ( sqrt ` ( B D V ) ) ) - ( ( sqrt ` ( ( ( B
      D C ) - 1 ) / ( ( A D B ) - 1 ) ) ) x. ( sqrt ` ( A D V ) ) ) ) ^ 2 ) ) )
      ) $=
      wph cX cY wne cY cX cZ cI co wcel wa cA cB wne cB cA cC cI co wcel wa cZ
        cU cD co cY cZ cD co csqrt cfv cX cY cD co csqrt cfv cY cZ cD co c1
        cmin co cX cY cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co cY cU
        cD co csqrt cfv cmul co cY cZ cD co c1 cmin co cX cY cD co c1 cmin co
        cdiv co csqrt cfv cX cU cD co csqrt cfv cmul co cmin co c2 cexp co wceq
        cC cV cD co cB cC cD co csqrt cfv cA cB cD co csqrt cfv cB cC cD co c1
        cmin co cA cB cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co cB cV
        cD co csqrt cfv cmul co cB cC cD co c1 cmin co cA cB cD co c1 cmin co
        cdiv co csqrt cfv cA cV cD co csqrt cfv cmul co cmin co c2 cexp co wceq
        wph cX cY wne cA cB wne cY cX cZ cI co wcel cB cA cC cI co wcel wph cX
        cA cY cB ppmcpbi.1 ppmcpbi.2 neeq12d wph cY cB cX cZ cI co cA cC cI co
        ppmcpbi.2 wph cX cA cZ cC cI ppmcpbi.1 ppmcpbi.3 oveq12d eleq12d
        anbi12d wph cZ cU cD co cC cV cD co cY cZ cD co csqrt cfv cX cY cD co
        csqrt cfv cY cZ cD co c1 cmin co cX cY cD co c1 cmin co cdiv co csqrt
        cfv cmul co caddc co cY cU cD co csqrt cfv cmul co cY cZ cD co c1 cmin
        co cX cY cD co c1 cmin co cdiv co csqrt cfv cX cU cD co csqrt cfv cmul
        co cmin co c2 cexp co cB cC cD co csqrt cfv cA cB cD co csqrt cfv cB cC
        cD co c1 cmin co cA cB cD co c1 cmin co cdiv co csqrt cfv cmul co caddc
        co cB cV cD co csqrt cfv cmul co cB cC cD co c1 cmin co cA cB cD co c1
        cmin co cdiv co csqrt cfv cA cV cD co csqrt cfv cmul co cmin co c2 cexp
        co wph cZ cC cU cV cD ppmcpbi.3 ppmcpbi.4 oveq12d wph cA cB cD co cB cC
        cD co cA cV cD co cY cU cD co cB cV cD co cX cY cD co cY cZ cD co cX cU
        cD co wph cX cA cY cB cD ppmcpbi.1 ppmcpbi.2 oveq12d wph cY cB cZ cC cD
        ppmcpbi.2 ppmcpbi.3 oveq12d wph cX cA cU cV cD ppmcpbi.1 ppmcpbi.4
        oveq12d wph cY cB cU cV cD ppmcpbi.2 ppmcpbi.4 oveq12d ppmcpeq eqeq12d
        imbi12d $.
  $}

  ${
    $d a u x y z $.
    $d P u x y z $.
    $d I u x y z $.
    $d D u x y z $.
    $d b u y z $.
    $d c u z $.
    $d u v $.
    ppmcpspec.law $e |- A. x e. P A. y e. P A. z e. P A. u e. P ( ( x =/= y /\
      y e. ( x I z ) ) -> ( z D u ) = ( ( ( ( ( sqrt ` ( y D z ) ) + ( ( sqrt `
      ( x D y ) ) x. ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1 ) ) ) ) )
      x. ( sqrt ` ( y D u ) ) ) - ( ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y )
      - 1 ) ) ) x. ( sqrt ` ( x D u ) ) ) ) ^ 2 ) ) $.
    $( Specialize the single universal comparison law to the second quadruple.
      $)
    ppmcpspec $p |- ( ( ( a e. P /\ b e. P ) /\ ( c e. P /\ v e. P ) ) -> ( ( a
      =/= b /\ b e. ( a I c ) ) -> ( c D v ) = ( ( ( ( ( sqrt ` ( b D c ) ) + (
      ( sqrt ` ( a D b ) ) x. ( sqrt ` ( ( ( b D c ) - 1 ) / ( ( a D b ) - 1 )
      ) ) ) ) x. ( sqrt ` ( b D v ) ) ) - ( ( sqrt ` ( ( ( b D c ) - 1 ) / ( (
      a D b ) - 1 ) ) ) x. ( sqrt ` ( a D v ) ) ) ) ^ 2 ) ) ) $=
      va cv cP wcel vb cv cP wcel wa vc cv cP wcel vv cv cP wcel wa wa vx cv vy
        cv wne vy cv vx cv vz cv cI co wcel wa vz cv vu cv cD co vy cv vz cv cD
        co csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz cv cD co c1 cmin co
        vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co vy cv
        vu cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin co vx cv vy cv
        cD co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD co csqrt cfv cmul co
        cmin co c2 cexp co wceq wi vu cP wral vz cP wral vy cP wral vx cP wral
        va cv vb cv wne vb cv va cv vc cv cI co wcel wa vc cv vv cv cD co vb cv
        vc cv cD co csqrt cfv va cv vb cv cD co csqrt cfv vb cv vc cv cD co c1
        cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co
        vb cv vv cv cD co csqrt cfv cmul co vb cv vc cv cD co c1 cmin co va cv
        vb cv cD co c1 cmin co cdiv co csqrt cfv va cv vv cv cD co csqrt cfv
        cmul co cmin co c2 cexp co wceq wi ppmcpspec.law vx cv vy cv wne vy cv
        vx cv vz cv cI co wcel wa vz cv vu cv cD co vy cv vz cv cD co csqrt cfv
        vx cv vy cv cD co csqrt cfv vy cv vz cv cD co c1 cmin co vx cv vy cv cD
        co c1 cmin co cdiv co csqrt cfv cmul co caddc co vy cv vu cv cD co
        csqrt cfv cmul co vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1
        cmin co cdiv co csqrt cfv vx cv vu cv cD co csqrt cfv cmul co cmin co
        c2 cexp co wceq wi va cv vb cv wne vb cv va cv vc cv cI co wcel wa vc
        cv vv cv cD co vb cv vc cv cD co csqrt cfv va cv vb cv cD co csqrt cfv
        vb cv vc cv cD co c1 cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt
        cfv cmul co caddc co vb cv vv cv cD co csqrt cfv cmul co vb cv vc cv cD
        co c1 cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt cfv va cv vv
        cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi va cv vy cv wne
        vy cv va cv vz cv cI co wcel wa vz cv vu cv cD co vy cv vz cv cD co
        csqrt cfv va cv vy cv cD co csqrt cfv vy cv vz cv cD co c1 cmin co va
        cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co vy cv vu
        cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin co va cv vy cv cD
        co c1 cmin co cdiv co csqrt cfv va cv vu cv cD co csqrt cfv cmul co
        cmin co c2 cexp co wceq wi va cv vb cv wne vb cv va cv vz cv cI co wcel
        wa vz cv vu cv cD co vb cv vz cv cD co csqrt cfv va cv vb cv cD co
        csqrt cfv vb cv vz cv cD co c1 cmin co va cv vb cv cD co c1 cmin co
        cdiv co csqrt cfv cmul co caddc co vb cv vu cv cD co csqrt cfv cmul co
        vb cv vz cv cD co c1 cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt
        cfv va cv vu cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi va
        cv vb cv wne vb cv va cv vc cv cI co wcel wa vc cv vu cv cD co vb cv vc
        cv cD co csqrt cfv va cv vb cv cD co csqrt cfv vb cv vc cv cD co c1
        cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co
        vb cv vu cv cD co csqrt cfv cmul co vb cv vc cv cD co c1 cmin co va cv
        vb cv cD co c1 cmin co cdiv co csqrt cfv va cv vu cv cD co csqrt cfv
        cmul co cmin co c2 cexp co wceq wi vx vy vz vu va cv vb cv vc cv vv cv
        cP cP cP cP vx cv va cv wceq va cv vy cv vz cv cD vu cv cI vu cv vx cv
        vy cv vz cv vx cv va cv wceq id vx cv va cv wceq vy cv eqidd vx cv va
        cv wceq vz cv eqidd vx cv va cv wceq vu cv eqidd ppmcpbi vy cv vb cv
        wceq va cv vb cv vz cv cD vu cv cI vu cv va cv vy cv vz cv vy cv vb cv
        wceq va cv eqidd vy cv vb cv wceq id vy cv vb cv wceq vz cv eqidd vy cv
        vb cv wceq vu cv eqidd ppmcpbi vz cv vc cv wceq va cv vb cv vc cv cD vu
        cv cI vu cv va cv vb cv vz cv vz cv vc cv wceq va cv eqidd vz cv vc cv
        wceq vb cv eqidd vz cv vc cv wceq id vz cv vc cv wceq vu cv eqidd
        ppmcpbi vu cv vv cv wceq va cv vb cv vc cv cD vu cv cI vv cv va cv vb
        cv vc cv vu cv vv cv wceq va cv eqidd vu cv vv cv wceq vb cv eqidd vu
        cv vv cv wceq vc cv eqidd vu cv vv cv wceq id ppmcpbi rspc4v mpi $.
  $}

  ${
    $d y z $.
    $d x z $.
    $d a z $.
    $d P z $.
    $d D z $.
    ppmcpne.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x
      = y ) $.
    ppmcpne.x $e |- ( ph -> x e. P ) $.
    ppmcpne.y $e |- ( ph -> y e. P ) $.
    ppmcpne.a $e |- ( ph -> a e. P ) $.
    ppmcpne.ne $e |- ( ph -> x =/= y ) $.
    ppmcpne.edge $e |- ( ph -> ( x D y ) = ( a D b ) ) $.
    $( A3 transfers nondegeneracy of the first segment to the matching segment.
      $)
    ppmcpne $p |- ( ph -> a =/= b ) $=
      wph vx cv vy cv wne va cv vb cv wne ppmcpne.ne wph va cv vb cv vx cv vy
        cv wph va cv vb cv wceq vx cv vy cv wceq wph va cv vb cv wceq wa vx cv
        vy cv cD co va cv va cv cD co wceq vx cv vy cv wceq wph va cv vb cv
        wceq wa vx cv vy cv cD co va cv vb cv cD co va cv va cv cD co wph vx cv
        vy cv cD co va cv vb cv cD co wceq va cv vb cv wceq ppmcpne.edge adantr
        wph va cv vb cv wceq wa va cv vb cv va cv cD wph va cv vb cv wceq simpr
        oveq2d eqtr4d wph vx cv vy cv cD co va cv va cv cD co wceq vx cv vy cv
        wceq wi va cv vb cv wceq wph vx cv vy cv cD co vz cv vz cv cD co wceq
        vx cv vy cv wceq wi vx cv vy cv cD co va cv va cv cD co wceq vx cv vy
        cv wceq wi vz cP va cv vz cv va cv wceq vx cv vy cv cD co vz cv vz cv
        cD co wceq vx cv vy cv cD co va cv va cv cD co wceq vx cv vy cv wceq vz
        cv va cv wceq vz cv vz cv cD co va cv va cv cD co vx cv vy cv cD co vz
        cv va cv wceq vz cv va cv vz cv va cv cD vz cv va cv wceq id vz cv va
        cv wceq id oveq12d eqeq2d imbi1d wph vx cv cP wcel vy cv cP wcel vx cv
        vy cv cD co vz cv vz cv cD co wceq vx cv vy cv wceq wi vz cP wral
        ppmcpne.x ppmcpne.y vx cv cP wcel vx cv vy cv cD co vz cv vz cv cD co
        wceq vx cv vy cv wceq wi vz cP wral vy cP vx cv vy cv cD co vz cv vz cv
        cD co wceq vx cv vy cv wceq wi vz cP wral vy cP wral vx cP ppmcpne.a3
        rspec r19.21bi syl2anc ppmcpne.a rspcdva adantr mpd ex necon3d mpd $.
  $}

  ${
    $d a u x y z $.
    $d P u x y z $.
    $d I u x y z $.
    $d D u x y z $.
    $d b u y z $.
    $d c u z $.
    $d u v $.
    ppmcp5d.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x
      = y ) $.
    ppmcp5d.law $e |- A. x e. P A. y e. P A. z e. P A. u e. P ( ( x =/= y /\ y
      e. ( x I z ) ) -> ( z D u ) = ( ( ( ( ( sqrt ` ( y D z ) ) + ( ( sqrt ` (
      x D y ) ) x. ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1 ) ) ) ) ) x.
      ( sqrt ` ( y D u ) ) ) - ( ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1
      ) ) ) x. ( sqrt ` ( x D u ) ) ) ) ^ 2 ) ) $.
    ppmcp5d.x $e |- ( ph -> x e. P ) $.
    ppmcp5d.y $e |- ( ph -> y e. P ) $.
    ppmcp5d.z $e |- ( ph -> z e. P ) $.
    ppmcp5d.u $e |- ( ph -> u e. P ) $.
    ppmcp5d.a $e |- ( ph -> a e. P ) $.
    ppmcp5d.b $e |- ( ph -> b e. P ) $.
    ppmcp5d.c $e |- ( ph -> c e. P ) $.
    ppmcp5d.v $e |- ( ph -> v e. P ) $.
    ppmcp5d.pre $e |- ( ph -> ( ( x =/= y /\ y e. ( x I z ) /\ b e. ( a I c ) )
      /\ ( ( ( x D y ) = ( a D b ) /\ ( y D z ) = ( b D c ) ) /\ ( ( x D u ) =
      ( a D v ) /\ ( y D u ) = ( b D v ) ) ) ) ) $.
    $( The four given congruences determine the fifth via a common comparison
      expression. $)
    ppmcp5d $p |- ( ph -> ( z D u ) = ( c D v ) ) $=
      wph vy cv vz cv cD co csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz cv
        cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co
        caddc co vy cv vu cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin
        co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD co
        csqrt cfv cmul co cmin co c2 cexp co vb cv vc cv cD co csqrt cfv va cv
        vb cv cD co csqrt cfv vb cv vc cv cD co c1 cmin co va cv vb cv cD co c1
        cmin co cdiv co csqrt cfv cmul co caddc co vb cv vv cv cD co csqrt cfv
        cmul co vb cv vc cv cD co c1 cmin co va cv vb cv cD co c1 cmin co cdiv
        co csqrt cfv va cv vv cv cD co csqrt cfv cmul co cmin co c2 cexp co vz
        cv vu cv cD co vc cv vv cv cD co wph va cv vb cv cD co vb cv vc cv cD
        co va cv vv cv cD co vy cv vu cv cD co vb cv vv cv cD co vx cv vy cv cD
        co vy cv vz cv cD co vx cv vu cv cD co wph vx cv vy cv cD co va cv vb
        cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wph vx cv vy cv
        cD co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq
        wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv
        cv cD co wceq wa wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv
        va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy
        cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv
        cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa ppmcp5d.pre
        simprd simpld simpld wph vx cv vy cv cD co va cv vb cv cD co wceq vy cv
        vz cv cD co vb cv vc cv cD co wceq wph vx cv vy cv cD co va cv vb cv cD
        co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co
        va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wph
        vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI co
        wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb
        cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv
        vu cv cD co vb cv vv cv cD co wceq wa wa ppmcp5d.pre simprd simpld
        simprd wph vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co
        vb cv vv cv cD co wceq wph vx cv vy cv cD co va cv vb cv cD co wceq vy
        cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv
        cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wph vx cv vy cv
        wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv
        vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co
        wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb
        cv vv cv cD co wceq wa wa ppmcp5d.pre simprd simprd simpld wph vx cv vu
        cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co
        wceq wph vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb
        cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv
        vu cv cD co vb cv vv cv cD co wceq wa wph vx cv vy cv wne vy cv vx cv
        vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va
        cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv
        vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co
        wceq wa wa ppmcp5d.pre simprd simprd simprd ppmcpeq wph vx cv vy cv wne
        vy cv vx cv vz cv cI co wcel wa vz cv vu cv cD co vy cv vz cv cD co
        csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz cv cD co c1 cmin co vx
        cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co vy cv vu
        cv cD co csqrt cfv cmul co vy cv vz cv cD co c1 cmin co vx cv vy cv cD
        co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD co csqrt cfv cmul co
        cmin co c2 cexp co wceq wph vx cv vy cv wne vy cv vx cv vz cv cI co
        wcel wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv
        cI co wcel wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv
        vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz
        cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co
        wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa ppmcp5d.pre simpld
        simp1d wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc
        cv cI co wcel wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va
        cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv
        vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD
        co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa ppmcp5d.pre
        simpld simp2d jca wph vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa
        vu cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel wa vz cv
        vu cv cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co csqrt cfv vy
        cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt
        cfv cmul co caddc co vy cv vu cv cD co csqrt cfv cmul co vy cv vz cv cD
        co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv vx cv vu
        cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi wph vx cv cP wcel
        vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wph vx cv cP wcel vy cv
        cP wcel wa vz cv cP wcel wph vx cv cP wcel vy cv cP wcel ppmcp5d.x
        ppmcp5d.y jca ppmcp5d.z jca ppmcp5d.u jca vx cv cP wcel vy cv cP wcel
        wa vz cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel wa vz
        cv vu cv cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co csqrt cfv
        vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt
        cfv cmul co caddc co vy cv vu cv cD co csqrt cfv cmul co vy cv vz cv cD
        co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv vx cv vu
        cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi vu cP vx cv cP
        wcel vy cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel wa
        vz cv vu cv cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co csqrt
        cfv vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co
        csqrt cfv cmul co caddc co vy cv vu cv cD co csqrt cfv cmul co vy cv vz
        cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv vx
        cv vu cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi vu cP wral
        vz cP vx cv cP wcel vx cv vy cv wne vy cv vx cv vz cv cI co wcel wa vz
        cv vu cv cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co csqrt cfv
        vy cv vz cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt
        cfv cmul co caddc co vy cv vu cv cD co csqrt cfv cmul co vy cv vz cv cD
        co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv vx cv vu
        cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi vu cP wral vz cP
        wral vy cP vx cv vy cv wne vy cv vx cv vz cv cI co wcel wa vz cv vu cv
        cD co vy cv vz cv cD co csqrt cfv vx cv vy cv cD co csqrt cfv vy cv vz
        cv cD co c1 cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv cmul
        co caddc co vy cv vu cv cD co csqrt cfv cmul co vy cv vz cv cD co c1
        cmin co vx cv vy cv cD co c1 cmin co cdiv co csqrt cfv vx cv vu cv cD
        co csqrt cfv cmul co cmin co c2 cexp co wceq wi vu cP wral vz cP wral
        vy cP wral vx cP ppmcp5d.law rspec r19.21bi r19.21bi r19.21bi syl mpd
        wph va cv vb cv wne vb cv va cv vc cv cI co wcel wa vc cv vv cv cD co
        vb cv vc cv cD co csqrt cfv va cv vb cv cD co csqrt cfv vb cv vc cv cD
        co c1 cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt cfv cmul co
        caddc co vb cv vv cv cD co csqrt cfv cmul co vb cv vc cv cD co c1 cmin
        co va cv vb cv cD co c1 cmin co cdiv co csqrt cfv va cv vv cv cD co
        csqrt cfv cmul co cmin co c2 cexp co wceq wph va cv vb cv wne vb cv va
        cv vc cv cI co wcel wph vx vy vz cD cP va vb ppmcp5d.a3 ppmcp5d.x
        ppmcp5d.y ppmcp5d.a wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb
        cv va cv vc cv cI co wcel wph vx cv vy cv wne vy cv vx cv vz cv cI co
        wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD
        co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co
        va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa
        ppmcp5d.pre simpld simp1d wph vx cv vy cv cD co va cv vb cv cD co wceq
        vy cv vz cv cD co vb cv vc cv cD co wceq wph vx cv vy cv cD co va cv vb
        cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv
        cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq
        wa wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv
        cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD
        co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq
        vy cv vu cv cD co vb cv vv cv cD co wceq wa wa ppmcp5d.pre simprd
        simpld simpld ppmcpne wph vx cv vy cv wne vy cv vx cv vz cv cI co wcel
        vb cv va cv vc cv cI co wcel wph vx cv vy cv wne vy cv vx cv vz cv cI
        co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv
        cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD
        co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa
        wa ppmcp5d.pre simpld simp3d jca wph va cv cP wcel vb cv cP wcel wa vc
        cv cP wcel vv cv cP wcel wa wa va cv vb cv wne vb cv va cv vc cv cI co
        wcel wa vc cv vv cv cD co vb cv vc cv cD co csqrt cfv va cv vb cv cD co
        csqrt cfv vb cv vc cv cD co c1 cmin co va cv vb cv cD co c1 cmin co
        cdiv co csqrt cfv cmul co caddc co vb cv vv cv cD co csqrt cfv cmul co
        vb cv vc cv cD co c1 cmin co va cv vb cv cD co c1 cmin co cdiv co csqrt
        cfv va cv vv cv cD co csqrt cfv cmul co cmin co c2 cexp co wceq wi wph
        va cv cP wcel vb cv cP wcel wa vc cv cP wcel vv cv cP wcel wa wph va cv
        cP wcel vb cv cP wcel ppmcp5d.a ppmcp5d.b jca wph vc cv cP wcel vv cv
        cP wcel ppmcp5d.c ppmcp5d.v jca jca vx vy vz vv vu cD cP cI va vb vc
        ppmcp5d.law ppmcpspec syl mpd 3eqtr4d $.
  $}

  ${
    $d P a b c u v x y z $.
    $d I u x y z $.
    $d D u x y z $.
    ppma5.a3 $e |- A. x e. P A. y e. P A. z e. P ( ( x D y ) = ( z D z ) -> x =
      y ) $.
    ppma5.law $e |- A. x e. P A. y e. P A. z e. P A. u e. P ( ( x =/= y /\ y e.
      ( x I z ) ) -> ( z D u ) = ( ( ( ( ( sqrt ` ( y D z ) ) + ( ( sqrt ` ( x
      D y ) ) x. ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1 ) ) ) ) ) x. (
      sqrt ` ( y D u ) ) ) - ( ( sqrt ` ( ( ( y D z ) - 1 ) / ( ( x D y ) - 1 )
      ) ) x. ( sqrt ` ( x D u ) ) ) ) ^ 2 ) ) $.
    $( Reduction of the full A5 formula in istrkgcb to A3 and one universal
      four-point comparison formula. Apply ppma5safe to supply the
      comparison formula in the Klein disk. $)
    ppma5 $p |- A. x e. P A. y e. P A. z e. P A. u e. P A. a e. P A. b e. P A.
      c e. P A. v e. P ( ( ( x =/= y /\ y e. ( x I z ) /\ b e. ( a I c ) ) /\ (
      ( ( x D y ) = ( a D b ) /\ ( y D z ) = ( b D c ) ) /\ ( ( x D u ) = ( a D
      v ) /\ ( y D u ) = ( b D v ) ) ) ) -> ( z D u ) = ( c D v ) ) $=
      vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI co wcel
        w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc
        cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv
        cD co vb cv vv cv cD co wceq wa wa wa vz cv vu cv cD co vc cv vv cv cD
        co wceq wi vv cP wral vc cP wral vb cP wral va cP wral vu cP wral vz cP
        wral vx vy cP vx cv cP wcel vy cv cP wcel wa vx cv vy cv wne vy cv vx
        cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co
        va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx
        cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD
        co wceq wa wa wa vz cv vu cv cD co vc cv vv cv cD co wceq wi vv cP wral
        vc cP wral vb cP wral va cP wral vu cP wral vz cP vx cv cP wcel vy cv
        cP wcel wa vz cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co
        wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD
        co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co
        va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa
        wa vz cv vu cv cD co vc cv vv cv cD co wceq wi vv cP wral vc cP wral vb
        cP wral va cP wral vu cP vx cv cP wcel vy cv cP wcel wa vz cv cP wcel
        wa vu cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv
        va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy
        cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv
        cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa vz cv vu
        cv cD co vc cv vv cv cD co wceq wi vv cP wral vc cP wral vb cP wral va
        cP vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va
        cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv
        vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz
        cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co
        wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa vz cv vu cv cD
        co vc cv vv cv cD co wceq wi vv cP wral vc cP wral vb cP vx cv cP wcel
        vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb
        cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv
        vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz
        cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co
        wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa vz cv vu cv cD
        co vc cv vv cv cD co wceq wi vv cP wral vc cP vx cv cP wcel vy cv cP
        wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP
        wcel wa vc cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel
        vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co
        wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va
        cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa
        vz cv vu cv cD co vc cv vv cv cD co wceq wi vv cP vx cv cP wcel vy cv
        cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP
        wcel wa vc cv cP wcel wa vv cv cP wcel wa vx cv vy cv wne vy cv vx cv
        vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va
        cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv
        vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co
        wceq wa wa wa vz cv vu cv cD co vc cv vv cv cD co wceq vx cv cP wcel vy
        cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv
        cP wcel wa vc cv cP wcel wa vv cv cP wcel wa vx cv vy cv wne vy cv vx
        cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co
        va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx
        cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD
        co wceq wa wa wa wa vx vy vz vv vu cD cP cI va vb vc ppma5.a3 ppma5.law
        vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv
        cP wcel wa vb cv cP wcel wa vc cv cP wcel wa vv cv cP wcel wa vx cv cP
        wcel vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI
        co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co
        vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy
        cv vu cv cD co vb cv vv cv cD co wceq wa wa wa vx cv cP wcel vy cv cP
        wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP
        wcel wa vc cv cP wcel wa vx cv cP wcel vv cv cP wcel vx cv cP wcel vy
        cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv
        cP wcel wa vx cv cP wcel vc cv cP wcel vx cv cP wcel vy cv cP wcel wa
        vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vx cv cP wcel vb cv
        cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel
        wa vx cv cP wcel va cv cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP
        wcel wa vx cv cP wcel vu cv cP wcel vx cv cP wcel vy cv cP wcel wa vx
        cv cP wcel vz cv cP wcel vx cv cP wcel vy cv cP wcel simpl adantr
        adantr adantr adantr adantr adantr adantr vx cv cP wcel vy cv cP wcel
        wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa
        vc cv cP wcel wa vv cv cP wcel wa vy cv cP wcel vx cv vy cv wne vy cv
        vx cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD
        co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa
        vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv
        cD co wceq wa wa wa vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu
        cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv cP wcel wa vy cv
        cP wcel vv cv cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa
        vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vy cv cP wcel vc cv
        cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel
        wa va cv cP wcel wa vy cv cP wcel vb cv cP wcel vx cv cP wcel vy cv cP
        wcel wa vz cv cP wcel wa vu cv cP wcel wa vy cv cP wcel va cv cP wcel
        vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vy cv cP wcel vu cv cP
        wcel vx cv cP wcel vy cv cP wcel wa vy cv cP wcel vz cv cP wcel vx cv
        cP wcel vy cv cP wcel simpr adantr adantr adantr adantr adantr adantr
        adantr vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa
        va cv cP wcel wa vb cv cP wcel wa vc cv cP wcel wa vv cv cP wcel wa vz
        cv cP wcel vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc
        cv cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv
        cD co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co
        wceq vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa vx cv cP wcel vy
        cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv
        cP wcel wa vc cv cP wcel wa vz cv cP wcel vv cv cP wcel vx cv cP wcel
        vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb
        cv cP wcel wa vz cv cP wcel vc cv cP wcel vx cv cP wcel vy cv cP wcel
        wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vz cv cP wcel vb
        cv cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP
        wcel wa vz cv cP wcel va cv cP wcel vx cv cP wcel vy cv cP wcel wa vz
        cv cP wcel wa vz cv cP wcel vu cv cP wcel vx cv cP wcel vy cv cP wcel
        wa vz cv cP wcel simpr adantr adantr adantr adantr adantr adantr vx cv
        cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP
        wcel wa vb cv cP wcel wa vc cv cP wcel wa vv cv cP wcel wa vu cv cP
        wcel vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI
        co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co
        vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy
        cv vu cv cD co vb cv vv cv cD co wceq wa wa wa vx cv cP wcel vy cv cP
        wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP
        wcel wa vc cv cP wcel wa vu cv cP wcel vv cv cP wcel vx cv cP wcel vy
        cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv
        cP wcel wa vu cv cP wcel vc cv cP wcel vx cv cP wcel vy cv cP wcel wa
        vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vu cv cP wcel vb cv
        cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel
        wa vu cv cP wcel va cv cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP
        wcel wa vu cv cP wcel simpr adantr adantr adantr adantr adantr vx cv cP
        wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel
        wa vb cv cP wcel wa vc cv cP wcel wa vv cv cP wcel wa va cv cP wcel vx
        cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI co wcel
        w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc
        cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv
        cD co vb cv vv cv cD co wceq wa wa wa vx cv cP wcel vy cv cP wcel wa vz
        cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv
        cP wcel wa va cv cP wcel vv cv cP wcel vx cv cP wcel vy cv cP wcel wa
        vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa va
        cv cP wcel vc cv cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel
        wa vu cv cP wcel wa va cv cP wcel wa va cv cP wcel vb cv cP wcel vx cv
        cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP
        wcel simpr adantr adantr adantr adantr vx cv cP wcel vy cv cP wcel wa
        vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc
        cv cP wcel wa vv cv cP wcel wa vb cv cP wcel vx cv vy cv wne vy cv vx
        cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co
        va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx
        cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD
        co wceq wa wa wa vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv
        cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv cP wcel wa vb cv cP
        wcel vv cv cP wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu
        cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vb cv cP wcel vc cv cP
        wcel vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa
        va cv cP wcel wa vb cv cP wcel simpr adantr adantr adantr vx cv cP wcel
        vy cv cP wcel wa vz cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb
        cv cP wcel wa vc cv cP wcel wa vv cv cP wcel wa vc cv cP wcel vx cv vy
        cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx
        cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD
        co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq vy cv vu cv cD co
        vb cv vv cv cD co wceq wa wa wa vx cv cP wcel vy cv cP wcel wa vz cv cP
        wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv cP
        wcel wa vc cv cP wcel vv cv cP wcel vx cv cP wcel vy cv cP wcel wa vz
        cv cP wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv
        cP wcel simpr adantr adantr vx cv cP wcel vy cv cP wcel wa vz cv cP
        wcel wa vu cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv cP
        wcel wa vv cv cP wcel wa vv cv cP wcel vx cv vy cv wne vy cv vx cv vz
        cv cI co wcel vb cv va cv vc cv cI co wcel w3a vx cv vy cv cD co va cv
        vb cv cD co wceq vy cv vz cv cD co vb cv vc cv cD co wceq wa vx cv vu
        cv cD co va cv vv cv cD co wceq vy cv vu cv cD co vb cv vv cv cD co
        wceq wa wa wa vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv cP
        wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv cP wcel wa vv cv cP
        wcel simpr adantr vx cv cP wcel vy cv cP wcel wa vz cv cP wcel wa vu cv
        cP wcel wa va cv cP wcel wa vb cv cP wcel wa vc cv cP wcel wa vv cv cP
        wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel vb cv va cv vc cv
        cI co wcel w3a vx cv vy cv cD co va cv vb cv cD co wceq vy cv vz cv cD
        co vb cv vc cv cD co wceq wa vx cv vu cv cD co va cv vv cv cD co wceq
        vy cv vu cv cD co vb cv vv cv cD co wceq wa wa wa simpr ppmcp5d ex
        ralrimiva ralrimiva ralrimiva ralrimiva ralrimiva ralrimiva rgen2a $.
  $}
