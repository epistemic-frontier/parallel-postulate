  ${
    $d ph s t $.  $d ch s t $.
    pprex2.1 $e |- ( ( ph /\ s e. RR /\ t e. RR ) -> ( ps -> ch ) ) $.
    $( Eliminate the two real coefficients in an affine witness. $)
    pprex2 $p |- ( ph -> ( E. s e. RR E. t e. RR ps -> ch ) ) $=
      wph wps wch vs vt cr cr
      wph vs cv cr wcel vt cv cr wcel wps wch wi pprex2.1 3expb
      rexlimdvva $.
  $}

  ${
    $d a b ph $.  $d b P $.
    ppnex2.1 $e |- ( ( ph /\ a e. P /\ b e. P ) -> -. ps ) $.
    $( Quantify a pointwise contradiction over two candidate endpoints. $)
    ppnex2 $p |- ( ph -> -. E. a e. P E. b e. P ps ) $=
      wph wps wn vb cP wral va cP wral wps vb cP wrex va cP wrex wn
      wph wps wn va vb cP cP wph va cv cP wcel vb cv cP wcel wps wn
      ppnex2.1 3expb ralrimivva wps va vb cP cP ralnex2 sylib $.
  $}

  ${
    $d a b ph $.  $d a b P $.  $d a b I $.
    $d a b X $.   $d a b Y $.  $d a b Z $.  $d a b V $.
    ppnowit.1 $e |- ( ( ph /\ a e. P /\ b e. P ) ->
      -. ( Y e. ( X I a ) /\ Z e. ( X I b ) /\ V e. ( a I b ) ) ) $.
    $( From failure at every pair of endpoints to the precise negation of
       the existential consequent in ~ axtgeucl . $)
    ppnowit $p |- ( ph -> -. E. a e. P E. b e. P
      ( Y e. ( X I a ) /\ Z e. ( X I b ) /\ V e. ( a I b ) ) ) $=
      wph cY cX va cv cI co wcel cZ cX vb cv cI co wcel
      cV va cv vb cv cI co wcel w3a cP va vb ppnowit.1 ppnex2 $.
  $}
