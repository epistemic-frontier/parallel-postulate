  ${
    ppgramdiag.1 $e |- ( ph -> F e. RR ) $.
    ppgramdiag.2 $e |- ( ph -> 0 < F ) $.
    $( The diagonal value of the squared Lorentz quotient is one whenever the
       radial factor is positive. $)
    ppgramdiag $p |- ( ph -> ( ( F ^ 2 ) / ( F x. F ) ) = 1 ) $=
      wph cF c2 cexp co cF cF cmul co wph cF cF wph cF ppgramdiag.1 recnd wph
      cF ppgramdiag.1 recnd mulcld wph cF cF cmul co wph cF cF ppgramdiag.1
      ppgramdiag.1 ppgramdiag.2 ppgramdiag.2 mulgt0d gt0ne0d wph cF wph cF
      ppgramdiag.1 recnd sqvald diveq1bd $.
  $}

  ${
    ppgramle.1 $e |- ( ph -> F e. RR ) $.
    ppgramle.2 $e |- ( ph -> G e. RR ) $.
    ppgramle.3 $e |- ( ph -> H e. RR ) $.
    ppgramle.4 $e |- ( ph -> 0 < F ) $.
    ppgramle.5 $e |- ( ph -> 0 < G ) $.
    ppgramle.6 $e |- ( ph -> ( ( H ^ 2 ) / ( F x. G ) ) = 1 ) $.
    $( If the squared Lorentz quotient is one, substitute the product of the
       two radial factors for the square of H in the cross-term bound.
       Cancellation of the positive factor F gives the upper bound for twice
       H. $)
    ppgramle $p |- ( ph -> ( H + H ) <_ ( F + G ) ) $=
      wph cH cH caddc co cF cG caddc co cle wbr cF cH cH caddc co cmul co cF
      cF cG caddc co cmul co cle wbr wph cF cH cmul co cF cH cmul co caddc co
      cF cF cmul co cF cG cmul co caddc co cF cH cH caddc co cmul co cF cF cG
      caddc co cmul co cle wph cF cH cmul co cF cH cmul co caddc co cF cF cmul
      co cH cH cmul co caddc co cF cF cmul co cF cG cmul co caddc co cle wph
      cF cH ppgramle.1 ppgramle.3 ppdiskpol wph cH cH cmul co cF cG cmul co cF
      cF cmul co caddc wph cH c2 cexp co cH cH cmul co cF cG cmul co wph cH
      wph cH ppgramle.3 recnd sqvald wph cH c2 cexp co cF cG cmul co wph cH
      wph cH ppgramle.3 recnd sqcld wph cF cG wph cF ppgramle.1 recnd wph cG
      ppgramle.2 recnd mulcld wph cF cG cmul co wph cF cG ppgramle.1
      ppgramle.2 ppgramle.4 ppgramle.5 mulgt0d gt0ne0d ppgramle.6 diveq1d
      eqtr3d oveq2d breqtrd wph cF cH cH wph cF ppgramle.1 recnd wph cH
      ppgramle.3 recnd wph cH ppgramle.3 recnd adddid wph cF cF cG wph cF
      ppgramle.1 recnd wph cF ppgramle.1 recnd wph cG ppgramle.2 recnd adddid
      3brtr4d wph cH cH caddc co cF cG caddc co cF wph cH cH ppgramle.3
      ppgramle.3 readdcld wph cF cG ppgramle.1 ppgramle.2 readdcld wph cF
      ppgramle.1 ppgramle.4 elrpd lemul2d mpbird $.
  $}
