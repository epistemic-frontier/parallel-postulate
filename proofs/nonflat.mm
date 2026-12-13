  ${
    $d a b G $.  $d a b I $.  $d a b P $.  $d a b U $.
    $d a b V $.  $d a b X $.  $d a b Y $.  $d a b Z $.
    ppneg.p $e |- P = ( Base ` G ) $.
    ppneg.i $e |- I = ( Itv ` G ) $.
    ppneg.1 $e |- ( ph -> X e. P ) $.
    ppneg.2 $e |- ( ph -> Y e. P ) $.
    ppneg.3 $e |- ( ph -> Z e. P ) $.
    ppneg.4 $e |- ( ph -> U e. P ) $.
    ppneg.5 $e |- ( ph -> V e. P ) $.
    ppneg.6 $e |- ( ph -> U e. ( X I V ) ) $.
    ppneg.7 $e |- ( ph -> U e. ( Y I Z ) ) $.
    ppneg.8 $e |- ( ph -> X =/= U ) $.
    ppneg.no $e |- ( ph -> -. E. a e. P E. b e. P
      ( Y e. ( X I a ) /\ Z e. ( X I b ) /\ V e. ( a I b ) ) ) $.

    $( Five points violating the extension conclusion of ~ axtgeucl suffice
       to refute Euclid's axiom.  No neutral axiom is needed in this step. $)
    ppnegmt $p |- ( ph -> -. G e. TarskiGE ) $=
      wph cG cstrkge wcel
      cY cX va cv cI co wcel cZ cX vb cv cI co wcel
      cV va cv vb cv cI co wcel w3a vb cP wrex va cP wrex ppneg.no
      wph cG cstrkge wcel wa cP cU cG cI cG cds cfv cV cX cY cZ va vb
      ppneg.p cG cds cfv eqid ppneg.i wph cG cstrkge wcel simpr
      wph cX cP wcel cG cstrkge wcel ppneg.1 adantr
      wph cY cP wcel cG cstrkge wcel ppneg.2 adantr
      wph cZ cP wcel cG cstrkge wcel ppneg.3 adantr
      wph cU cP wcel cG cstrkge wcel ppneg.4 adantr
      wph cV cP wcel cG cstrkge wcel ppneg.5 adantr
      wph cU cX cV cI co wcel cG cstrkge wcel ppneg.6 adantr
      wph cU cY cZ cI co wcel cG cstrkge wcel ppneg.7 adantr
      wph cX cU wne cG cstrkge wcel ppneg.8 adantr axtgeucl mtand $.

    $( The nonmembership form of ~ ppnegmt . $)
    ppnegax $p |- ( ph -> G e/ TarskiGE ) $=
      wph cG cstrkge wcel wn cG cstrkge wnel
      wph cP cU cG cI cV cX cY cZ va vb ppneg.p ppneg.i
      ppneg.1 ppneg.2 ppneg.3 ppneg.4 ppneg.5 ppneg.6 ppneg.7 ppneg.8
      ppneg.no ppnegmt cG cstrkge df-nel sylibr $.

    ppneg.g $e |- ( ph -> G e. TarskiG ) $.
    $( A neutral geometry with the specified obstruction belongs to the
       class difference in set.mm issue 787. $)
    ppnegmem $p |- ( ph -> G e. ( TarskiG \ TarskiGE ) ) $=
      wph cG cstrkg cstrkge ppneg.g
      wph cP cU cG cI cV cX cY cZ va vb ppneg.p ppneg.i
      ppneg.1 ppneg.2 ppneg.3 ppneg.4 ppneg.5 ppneg.6 ppneg.7 ppneg.8
      ppneg.no ppnegmt eldifd $.

    $( Conditional reduction of the negative half of independence to the
       model and the five-point obstruction. $)
    ppnegdiff $p |- ( ph -> ( TarskiG \ TarskiGE ) =/= (/) ) $=
      wph cstrkg cstrkge cdif cG
      wph cP cU cG cI cV cX cY cZ va vb ppneg.p ppneg.i
      ppneg.1 ppneg.2 ppneg.3 ppneg.4 ppneg.5 ppneg.6 ppneg.7 ppneg.8
      ppneg.no ppneg.g ppnegmem ne0d $.
  $}
