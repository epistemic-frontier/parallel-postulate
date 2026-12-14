  ${
    ppma4coord.a $e |- ( ph -> A e. RR ) $.
    ppma4coord.b $e |- ( ph -> B e. RR ) $.
    $( The weights one and zero reproduce the first coordinate. $)
    ppma4coord $p |- ( ph -> ( ( 1 x. A ) + ( 0 x. B ) ) = A ) $=
      wph c1 cA cmul co cc0 cB cmul co caddc co cA cc0 caddc co cA wph c1 cA
        cmul co cA cc0 cB cmul co cc0 caddc wph cA wph cA ppma4coord.a recnd
        mullidd wph cB wph cB ppma4coord.b recnd mul02d oveq12d wph cA wph cA
        ppma4coord.a recnd addridd eqtrd $.
  $}

  ${
    $d Y i j k s t $.
    $d X i j k s t $.
    $d P i j k s t $.
    $d Y q r $.
    $d i j ph $.
    $d X q r $.
    ppma4endpoint.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2
      ) + ( q ^ 2 ) ) < 9 ) } $.
    ppma4endpoint.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t
      e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) )
      + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x.
      ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppma4endpoint.x $e |- ( ph -> X e. P ) $.
    ppma4endpoint.y $e |- ( ph -> Y e. P ) $.
    $( The left endpoint belongs to the affine interval on the radius-three
      disk. $)
    ppma4endpoint $p |- ( ph -> X e. ( X I Y ) ) $=
      wph vt cP c1 cc0 vi vj vk cI cX cY cX vs ppma4endpoint.i ppma4endpoint.x
        ppma4endpoint.y ppma4endpoint.x cP cvv wcel wph vr vq cP
        ppma4endpoint.p ppdiskex a1i c1 cr wcel wph 1re a1i cc0 cr wcel wph 0re
        a1i cc0 c1 cle wbr cc0 cc0 cle wbr c1 cc0 caddc co c1 wceq w3a wph cc0
        c1 cle wbr cc0 cc0 cle wbr c1 cc0 caddc co c1 wceq 0le1 0le0 1p0e1
        3pm3.2i a1i wph cX c1st cfv cY c1st cfv wph vr vq cX cP ppma4endpoint.p
        ppma4endpoint.x ppdisk1red wph vr vq cY cP ppma4endpoint.p
        ppma4endpoint.y ppdisk1red ppma4coord wph cX c2nd cfv cY c2nd cfv wph
        vr vq cX cP ppma4endpoint.p ppma4endpoint.x ppdisk2red wph vr vq cY cP
        ppma4endpoint.p ppma4endpoint.y ppdisk2red ppma4coord ppaschintro $.
  $}

  ${
    $d A x z $.
    $d A x y $.
    $d A b x $.
    $d A a x $.
    $d P x $.
    $d I x $.
    $d D x $.
    ppma4start.ext $e |- A. x e. P A. y e. P A. a e. P A. b e. P ( x =/= y ->
      E. z e. P ( y e. ( x I z ) /\ ( y D z ) = ( a D b ) ) ) $.
    ppma4start.start $e |- A e. P $.
    $( Specialize the nondegenerate extension law at any fixed starting point.
      $)
    ppma4start $p |- A. y e. P A. a e. P A. b e. P ( A =/= y -> E. z e. P ( y
      e. ( A I z ) /\ ( y D z ) = ( a D b ) ) ) $=
      vx cv vy cv wne vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb
        cv cD co wceq wa vz cP wrex wi vb cP wral va cP wral vy cP wral vx cP
        wral cA cP wcel cA vy cv wne vy cv cA vz cv cI co wcel vy cv vz cv cD
        co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral va cP wral vy cP
        wral ppma4start.ext ppma4start.start vx cv vy cv wne vy cv vx cv vz cv
        cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb
        cP wral va cP wral vy cP wral cA vy cv wne vy cv cA vz cv cI co wcel vy
        cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral va cP
        wral vy cP wral vx cA cP vx cv cA wceq vx cv vy cv wne vy cv vx cv vz
        cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi
        vb cP wral va cP wral cA vy cv wne vy cv cA vz cv cI co wcel vy cv vz
        cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral va cP wral
        vy cP vx cv cA wceq vx cv vy cv wne vy cv vx cv vz cv cI co wcel vy cv
        vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral cA vy cv
        wne vy cv cA vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq
        wa vz cP wrex wi vb cP wral va cP vx cv cA wceq vx cv vy cv wne vy cv
        vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz
        cP wrex wi cA vy cv wne vy cv cA vz cv cI co wcel vy cv vz cv cD co va
        cv vb cv cD co wceq wa vz cP wrex wi vb cP vx cv cA wceq vx cv vy cv
        wne cA vy cv wne vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv
        vb cv cD co wceq wa vz cP wrex vy cv cA vz cv cI co wcel vy cv vz cv cD
        co va cv vb cv cD co wceq wa vz cP wrex vx cv cA vy cv neeq1 vx cv cA
        wceq vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co
        wceq wa vy cv cA vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co
        wceq wa vz cP vx cv cA wceq vy cv vx cv vz cv cI co wcel vy cv cA vz cv
        cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq vx cv cA wceq vx cv
        vz cv cI co cA vz cv cI co vy cv vx cv cA vz cv cI oveq1 eleq2d anbi1d
        rexbidv imbi12d ralbidv ralbidv ralbidv rspccv mp2 $.
  $}

  ${
    $d i j k s t y z $.
    $d A b x z $.
    $d P i j k s t z $.
    $d q r y z $.
    $d a i j z $.
    $d b i j z $.
    $d A x y z $.
    $d A a x z $.
    $d I x $.
    $d D x $.
    $d P x z $.
    ppma4erase.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 )
      + ( q ^ 2 ) ) < 9 ) } $.
    ppma4erase.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
      RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
      ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
      2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppma4erase.ext $e |- A. x e. P A. y e. P A. a e. P A. b e. P ( x =/= y ->
      E. z e. P ( y e. ( x I z ) /\ ( y D z ) = ( a D b ) ) ) $.
    ppma4erase.start $e |- A e. P $.
    $( For a start distinct from the middle point, retain the copied distance
      and use interval endpoint membership. $)
    ppma4erase $p |- ( ( ( y e. P /\ a e. P ) /\ b e. P ) -> ( A =/= y -> E. z
      e. P ( y e. ( y I z ) /\ ( y D z ) = ( a D b ) ) ) ) $=
      vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa cA vy cv wne vy cv cA vz
        cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex vy
        cv vy cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa
        vz cP wrex vy cv cP wcel va cv cP wcel wa cA vy cv wne vy cv cA vz cv
        cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb
        cP vy cv cP wcel cA vy cv wne vy cv cA vz cv cI co wcel vy cv vz cv cD
        co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral va cP cA vy cv
        wne vy cv cA vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq
        wa vz cP wrex wi vb cP wral va cP wral vy cP vx vy vz cA cD cP cI va vb
        ppma4erase.ext ppma4erase.start ppma4start rspec r19.21bi r19.21bi vy
        cv cP wcel va cv cP wcel wa vb cv cP wcel wa vy cv cA vz cv cI co wcel
        vy cv vz cv cD co va cv vb cv cD co wceq wa vy cv vy cv vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP vy cv cP wcel va
        cv cP wcel wa vb cv cP wcel wa vz cv cP wcel wa vy cv cA vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vy cv vy cv vz cv cI
        co wcel vy cv vz cv cD co va cv vb cv cD co wceq vy cv cP wcel va cv cP
        wcel wa vb cv cP wcel wa vz cv cP wcel wa vy cv vy cv vz cv cI co wcel
        vy cv cA vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa
        vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa vz cv cP wcel wa vt cP
        vi vj vk cI vy cv vz cv vs vr vq ppma4erase.p ppma4erase.i vy cv cP
        wcel va cv cP wcel wa vb cv cP wcel wa vy cv cP wcel vz cv cP wcel vy
        cv cP wcel va cv cP wcel wa vy cv cP wcel vb cv cP wcel vy cv cP wcel
        va cv cP wcel simpl adantr adantr vy cv cP wcel va cv cP wcel wa vb cv
        cP wcel wa vz cv cP wcel simpr ppma4endpoint a1d vy cv cA vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vy cv vz cv cD co va
        cv vb cv cD co wceq wi vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa
        vz cv cP wcel wa vy cv cA vz cv cI co wcel vy cv vz cv cD co va cv vb
        cv cD co wceq simpr a1i jcad reximdva syld $.
  $}

  ${
    $d i j k s t y z $.
    $d P i j k s t z $.
    $d q r y z $.
    $d b x z $.
    $d a i j z $.
    $d b i j z $.
    $d I x $.
    $d D x $.
    $d x y z $.
    $d a x z $.
    $d P x z $.
    ppma4deg.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 ) +
      ( q ^ 2 ) ) < 9 ) } $.
    ppma4deg.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
      x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
      ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppma4deg.ext $e |- A. x e. P A. y e. P A. a e. P A. b e. P ( x =/= y -> E.
      z e. P ( y e. ( x I z ) /\ ( y D z ) = ( a D b ) ) ) $.
    $( For a degenerate ray use the marked corner as a starting point unless it
      equals y. In that case the centre suffices. $)
    ppma4deg $p |- ( ( ( y e. P /\ a e. P ) /\ b e. P ) -> E. z e. P ( y e. ( y
      I z ) /\ ( y D z ) = ( a D b ) ) ) $=
      vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa vy cv vy cv vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex c2 cneg c2
        cneg cop vy cv vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa c2 cneg
        c2 cneg cop vy cv wceq wa cc0 cc0 cop vy cv wne vy cv vy cv vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex vy cv cP
        wcel va cv cP wcel wa vb cv cP wcel wa c2 cneg c2 cneg cop vy cv wceq
        wa cc0 cc0 cop c2 cneg c2 cneg cop vy cv cc0 cc0 cop c2 cneg c2 cneg
        cop wne vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa c2 cneg c2 cneg
        cop vy cv wceq wa c2 cneg c2 cneg cop cc0 cc0 cop ppdiskxu necomi a1i
        vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa c2 cneg c2 cneg cop vy
        cv wceq simpr neeqtrd vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa
        cc0 cc0 cop vy cv wne vy cv vy cv vz cv cI co wcel vy cv vz cv cD co va
        cv vb cv cD co wceq wa vz cP wrex wi c2 cneg c2 cneg cop vy cv wceq vx
        vy vz vt cc0 cc0 cop cD cP vi vj vk cI vs vr vq va vb ppma4deg.p
        ppma4deg.i ppma4deg.ext vr vq cP ppma4deg.p ppdiskpu ppma4erase adantr
        mpd vy cv cP wcel va cv cP wcel wa vb cv cP wcel wa c2 cneg c2 cneg cop
        vy cv wne vy cv vy cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD
        co wceq wa vz cP wrex vx vy vz vt c2 cneg c2 cneg cop cD cP vi vj vk cI
        vs vr vq va vb ppma4deg.p ppma4deg.i ppma4deg.ext vr vq cP ppma4deg.p
        ppdiskpx ppma4erase imp pm2.61dane $.
  $}

  ${
    $d P i j k s t y z $.
    $d P a b x y z $.
    $d q r y z $.
    $d P a b i j y z $.
    $d I x $.
    $d D x $.
    ppma4.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 ) + ( q
      ^ 2 ) ) < 9 ) } $.
    ppma4.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
      ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
      x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
      ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppma4.ext $e |- A. x e. P A. y e. P A. a e. P A. b e. P ( x =/= y -> E. z
      e. P ( y e. ( x I z ) /\ ( y D z ) = ( a D b ) ) ) $.
    $( Derive unrestricted segment construction on the disk from construction
      along nondegenerate rays. The nondegenerate law is proved in ppma4safe. $)
    ppma4 $p |- A. x e. P A. y e. P A. a e. P A. b e. P E. z e. P ( y e. ( x I
      z ) /\ ( y D z ) = ( a D b ) ) $=
      vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa
        vz cP wrex vb cP wral va cP wral vx vy cP vx cv cP wcel vy cv cP wcel
        wa vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co
        wceq wa vz cP wrex vb cP wral va cP vx cv cP wcel vy cv cP wcel wa va
        cv cP wcel wa vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb
        cv cD co wceq wa vz cP wrex vb cP vx cv cP wcel vy cv cP wcel wa va cv
        cP wcel wa vb cv cP wcel wa vy cv vx cv vz cv cI co wcel vy cv vz cv cD
        co va cv vb cv cD co wceq wa vz cP wrex vy cv vy cv vz cv cI co wcel vy
        cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex vx cv vy cv vx cv
        vy cv wceq vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv
        cD co wceq wa vy cv vy cv vz cv cI co wcel vy cv vz cv cD co va cv vb
        cv cD co wceq wa vz cP vx cv vy cv wceq vy cv vx cv vz cv cI co wcel vy
        cv vy cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq vx
        cv vy cv wceq vx cv vz cv cI co vy cv vz cv cI co vy cv vx cv vy cv vz
        cv cI oveq1 eleq2d anbi1d rexbidv vx cv cP wcel vy cv cP wcel wa va cv
        cP wcel wa vb cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex vx cv cP
        wcel vy cv cP wcel wa va cv cP wcel wa vx cv vy cv wne vy cv vx cv vz
        cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi
        vb cP vx cv cP wcel vy cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv
        cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb
        cP wral va cP vx cv cP wcel vx cv vy cv wne vy cv vx cv vz cv cI co
        wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb cP
        wral va cP wral vy cP vx cv vy cv wne vy cv vx cv vz cv cI co wcel vy
        cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral va cP
        wral vy cP wral vx cP ppma4.ext rspec r19.21bi r19.21bi r19.21bi imp vx
        cv cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vy cv cP
        wcel va cv cP wcel wa vb cv cP wcel wa vy cv vy cv vz cv cI co wcel vy
        cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex vx cv cP wcel vy cv
        cP wcel wa va cv cP wcel wa vb cv cP wcel wa vy cv cP wcel va cv cP
        wcel wa vb cv cP wcel vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa
        vb cv cP wcel wa vy cv cP wcel va cv cP wcel vx cv cP wcel vy cv cP
        wcel wa va cv cP wcel wa vy cv cP wcel vb cv cP wcel vx cv cP wcel vy
        cv cP wcel wa vy cv cP wcel va cv cP wcel vx cv cP wcel vy cv cP wcel
        simpr adantr adantr vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa va
        cv cP wcel vb cv cP wcel vx cv cP wcel vy cv cP wcel wa va cv cP wcel
        simpr adantr jca vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv
        cP wcel simpr jca vx vy vz vt cD cP vi vj vk cI vs vr vq va vb ppma4.p
        ppma4.i ppma4.ext ppma4deg syl pm2.61ne ralrimiva ralrimiva rgen2a $.
  $}
