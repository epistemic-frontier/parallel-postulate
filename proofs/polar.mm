${
  pppolar.1 $e |- ( ph -> A e. RR ) $.
  pppolar.2 $e |- ( ph -> B e. RR ) $.
$( Scalar polarization inequality from the square of the difference. $)
  ppdiskpol $p |- ( ph -> ( ( A x. B ) + ( A x. B ) ) <_ ( ( A x. A ) + ( B
    x. B ) ) ) $=
    wph cc0 cA cA cmul co cB cB cmul co caddc co cA cB cmul co cA cB cmul co
      caddc co cmin co cle wbr cA cB cmul co cA cB cmul co caddc co cA cA
      cmul co cB cB cmul co caddc co cle wbr wph cc0 cA cB cmin co cA cB cmin
      co cmul co cA cA cmul co cB cB cmul co caddc co cA cB cmul co cA cB
      cmul co caddc co cmin co cle wph cA cB cmin co wph cA cB pppolar.1
      pppolar.2 resubcld msqge0d wph cA cB cA cB wph cA pppolar.1 recnd wph
      cB pppolar.2 recnd wph cA pppolar.1 recnd wph cB pppolar.2 recnd
      mulsubd breqtrd wph cA cA cmul co cB cB cmul co caddc co cA cB cmul co
      cA cB cmul co caddc co wph cA cA cmul co cB cB cmul co wph cA cA
      pppolar.1 pppolar.1 remulcld wph cB cB pppolar.2 pppolar.2 remulcld
      readdcld wph cA cB cmul co cA cB cmul co wph cA cB pppolar.1 pppolar.2
      remulcld wph cA cB pppolar.1 pppolar.2 remulcld readdcld subge0d mpbid
      $.
${
  pppolar.le $e |- ( ph -> ( ( A x. A ) + ( B x. B ) ) <_ ( ( A x. B ) + ( A
    x. B ) ) ) $.
$( The reverse inequality forces equality of the two scalars. $)
  ppdiskpoleq $p |- ( ph -> A = B ) $=
    wph cA cB wph cA pppolar.1 recnd wph cB pppolar.2 recnd wph cA cB cmin co
      wph cA cB cmin co wph cA cB pppolar.1 pppolar.2 resubcld recnd wph cA
      cB cmin co c2 cexp co cA cB cmin co cA cB cmin co cmul co cc0 wph cA cB
      cmin co wph cA cB cmin co wph cA cB pppolar.1 pppolar.2 resubcld recnd
      sqvald wph cA cB cmin co cA cB cmin co cmul co cA cA cmul co cB cB cmul
      co caddc co cA cB cmul co cA cB cmul co caddc co cmin co cc0 wph cA cB
      cA cB wph cA pppolar.1 recnd wph cB pppolar.2 recnd wph cA pppolar.1
      recnd wph cB pppolar.2 recnd mulsubd wph cA cA cmul co cB cB cmul co
      caddc co cA cB cmul co cA cB cmul co caddc co wceq cA cA cmul co cB cB
      cmul co caddc co cA cB cmul co cA cB cmul co caddc co cmin co cc0 wceq
      wph cA cA cmul co cB cB cmul co caddc co cA cB cmul co cA cB cmul co
      caddc co wceq cA cA cmul co cB cB cmul co caddc co cA cB cmul co cA cB
      cmul co caddc co cle wbr cA cB cmul co cA cB cmul co caddc co cA cA
      cmul co cB cB cmul co caddc co cle wbr pppolar.le wph cA cB pppolar.1
      pppolar.2 ppdiskpol wph cA cA cmul co cB cB cmul co caddc co cA cB cmul
      co cA cB cmul co caddc co wph cA cA cmul co cB cB cmul co wph cA cA
      pppolar.1 pppolar.1 remulcld wph cB cB pppolar.2 pppolar.2 remulcld
      readdcld wph cA cB cmul co cA cB cmul co wph cA cB pppolar.1 pppolar.2
      remulcld wph cA cB pppolar.1 pppolar.2 remulcld readdcld letri3d
      mpbir2and wph cA cA cmul co cB cB cmul co caddc co cA cB cmul co cA cB
      cmul co caddc co cmin co cc0 wceq cA cA cmul co cB cB cmul co caddc co
      cA cB cmul co cA cB cmul co caddc co wceq wph cA cA cmul co cB cB cmul
      co caddc co cA cB cmul co cA cB cmul co caddc co wph cA cA cmul co cB
      cB cmul co caddc co wph cA cA cmul co cB cB cmul co wph cA cA pppolar.1
      pppolar.1 remulcld wph cB cB pppolar.2 pppolar.2 remulcld readdcld
      recnd wph cA cB cmul co cA cB cmul co caddc co wph cA cB cmul co cA cB
      cmul co wph cA cB pppolar.1 pppolar.2 remulcld wph cA cB pppolar.1
      pppolar.2 remulcld readdcld recnd subeq0ad bicomd mpbid eqtrd eqtrd
      sqeq0d subeq0d $.
$}

$}

${
  ppdcanc.1 $e |- ( ph -> A e. RR ) $.
  ppdcanc.2 $e |- ( ph -> B e. RR ) $.
  ppdcanc.3 $e |- ( ph -> C e. RR ) $.
  ppdcanc.4 $e |- ( ph -> D e. RR ) $.
  ppdcanc.5 $e |- ( ph -> ( A + B ) <_ ( C + D ) ) $.
  ppdcanc.6 $e |- ( ph -> D <_ B ) $.
  ppdiskcancel $p |- ( ph -> A <_ C ) $=
    wph cA cC cle wbr cA cB caddc co cC cB caddc co cle wbr wph cA cB caddc
      co cC cD caddc co cC cB caddc co wph cA cB ppdcanc.1 ppdcanc.2 readdcld
      wph cC cD ppdcanc.3 ppdcanc.4 readdcld wph cC cB ppdcanc.3 ppdcanc.2
      readdcld ppdcanc.5 wph cD cB cC ppdcanc.4 ppdcanc.2 ppdcanc.3 ppdcanc.6
      leadd2dd letrd wph cA cC cB ppdcanc.1 ppdcanc.3 ppdcanc.2 leadd1d
      mpbird $.
$}

${
  ppddot.1 $e |- ( ph -> A e. RR ) $.
  ppddot.2 $e |- ( ph -> B e. RR ) $.
  ppddot.3 $e |- ( ph -> C e. RR ) $.
  ppddot.4 $e |- ( ph -> D e. RR ) $.
$( Twice the scalar product is bounded by the two squared norms. $)
  ppdiskdot $p |- ( ph -> ( ( ( A x. C ) + ( B x. D ) ) + ( ( A x. C ) + ( B
    x. D ) ) ) <_ ( ( ( A x. A ) + ( B x. B ) ) + ( ( C x. C ) + ( D x. D ) )
    ) ) $=
    wph cA cC cmul co cB cD cmul co caddc co cA cC cmul co cB cD cmul co
      caddc co caddc co cA cA cmul co cC cC cmul co caddc co cB cB cmul co cD
      cD cmul co caddc co caddc co cA cA cmul co cB cB cmul co caddc co cC cC
      cmul co cD cD cmul co caddc co caddc co cle wph cA cC cmul co cB cD
      cmul co caddc co cA cC cmul co cB cD cmul co caddc co caddc co cA cC
      cmul co cA cC cmul co caddc co cB cD cmul co cB cD cmul co caddc co
      caddc co cA cA cmul co cC cC cmul co caddc co cB cB cmul co cD cD cmul
      co caddc co caddc co cle wph cA cC cmul co cB cD cmul co cA cC cmul co
      cB cD cmul co wph cA cC cmul co wph cA cC ppddot.1 ppddot.3 remulcld
      recnd wph cB cD cmul co wph cB cD ppddot.2 ppddot.4 remulcld recnd wph
      cA cC cmul co wph cA cC ppddot.1 ppddot.3 remulcld recnd wph cB cD cmul
      co wph cB cD ppddot.2 ppddot.4 remulcld recnd add4d wph cA cC cmul co
      cA cC cmul co caddc co cB cD cmul co cB cD cmul co caddc co cA cA cmul
      co cC cC cmul co caddc co cB cB cmul co cD cD cmul co caddc co wph cA
      cC cmul co cA cC cmul co wph cA cC ppddot.1 ppddot.3 remulcld wph cA cC
      ppddot.1 ppddot.3 remulcld readdcld wph cB cD cmul co cB cD cmul co wph
      cB cD ppddot.2 ppddot.4 remulcld wph cB cD ppddot.2 ppddot.4 remulcld
      readdcld wph cA cA cmul co cC cC cmul co wph cA cA ppddot.1 ppddot.1
      remulcld wph cC cC ppddot.3 ppddot.3 remulcld readdcld wph cB cB cmul
      co cD cD cmul co wph cB cB ppddot.2 ppddot.2 remulcld wph cD cD
      ppddot.4 ppddot.4 remulcld readdcld wph cA cC ppddot.1 ppddot.3
      ppdiskpol wph cB cD ppddot.2 ppddot.4 ppdiskpol le2addd eqbrtrd wph cA
      cA cmul co cB cB cmul co cC cC cmul co cD cD cmul co wph cA cA cmul co
      wph cA cA ppddot.1 ppddot.1 remulcld recnd wph cB cB cmul co wph cB cB
      ppddot.2 ppddot.2 remulcld recnd wph cC cC cmul co wph cC cC ppddot.3
      ppddot.3 remulcld recnd wph cD cD cmul co wph cD cD ppddot.4 ppddot.4
      remulcld recnd add4d breqtrrd $.
${
  ppddot.le $e |- ( ph -> ( ( ( A x. A ) + ( B x. B ) ) + ( ( C x. C ) + ( D
    x. D ) ) ) <_ ( ( ( A x. C ) + ( B x. D ) ) + ( ( A x. C ) + ( B x. D ) )
    ) ) $.
  ppdiskpolsplit $p |- ( ph -> ( ( ( A x. A ) + ( C x. C ) ) + ( ( B x. B ) +
    ( D x. D ) ) ) <_ ( ( ( A x. C ) + ( A x. C ) ) + ( ( B x. D ) + ( B x. D
    ) ) ) ) $=
    wph cA cA cmul co cB cB cmul co caddc co cC cC cmul co cD cD cmul co
      caddc co caddc co cA cA cmul co cC cC cmul co caddc co cB cB cmul co cD
      cD cmul co caddc co caddc co cA cC cmul co cA cC cmul co caddc co cB cD
      cmul co cB cD cmul co caddc co caddc co cle wph cA cA cmul co cB cB
      cmul co cC cC cmul co cD cD cmul co wph cA cA cmul co wph cA cA
      ppddot.1 ppddot.1 remulcld recnd wph cB cB cmul co wph cB cB ppddot.2
      ppddot.2 remulcld recnd wph cC cC cmul co wph cC cC ppddot.3 ppddot.3
      remulcld recnd wph cD cD cmul co wph cD cD ppddot.4 ppddot.4 remulcld
      recnd add4d wph cA cA cmul co cB cB cmul co caddc co cC cC cmul co cD
      cD cmul co caddc co caddc co cA cC cmul co cB cD cmul co caddc co cA cC
      cmul co cB cD cmul co caddc co caddc co cA cC cmul co cA cC cmul co
      caddc co cB cD cmul co cB cD cmul co caddc co caddc co cle ppddot.le
      wph cA cC cmul co cB cD cmul co cA cC cmul co cB cD cmul co wph cA cC
      cmul co wph cA cC ppddot.1 ppddot.3 remulcld recnd wph cB cD cmul co
      wph cB cD ppddot.2 ppddot.4 remulcld recnd wph cA cC cmul co wph cA cC
      ppddot.1 ppddot.3 remulcld recnd wph cB cD cmul co wph cB cD ppddot.2
      ppddot.4 remulcld recnd add4d breqtrd eqbrtrrd $.
  ppdiskpol1 $p |- ( ph -> A = C ) $=
    wph cA cC ppddot.1 ppddot.3 wph cA cA cmul co cC cC cmul co caddc co cB
      cB cmul co cD cD cmul co caddc co cA cC cmul co cA cC cmul co caddc co
      cB cD cmul co cB cD cmul co caddc co wph cA cA cmul co cC cC cmul co
      wph cA cA ppddot.1 ppddot.1 remulcld wph cC cC ppddot.3 ppddot.3
      remulcld readdcld wph cB cB cmul co cD cD cmul co wph cB cB ppddot.2
      ppddot.2 remulcld wph cD cD ppddot.4 ppddot.4 remulcld readdcld wph cA
      cC cmul co cA cC cmul co wph cA cC ppddot.1 ppddot.3 remulcld wph cA cC
      ppddot.1 ppddot.3 remulcld readdcld wph cB cD cmul co cB cD cmul co wph
      cB cD ppddot.2 ppddot.4 remulcld wph cB cD ppddot.2 ppddot.4 remulcld
      readdcld wph cA cB cC cD ppddot.1 ppddot.2 ppddot.3 ppddot.4 ppddot.le
      ppdiskpolsplit wph cB cD ppddot.2 ppddot.4 ppdiskpol ppdiskcancel
      ppdiskpoleq $.
  ppdiskpol2 $p |- ( ph -> B = D ) $=
    wph cB cD ppddot.2 ppddot.4 wph cB cB cmul co cD cD cmul co caddc co cA
      cA cmul co cC cC cmul co caddc co cB cD cmul co cB cD cmul co caddc co
      cA cC cmul co cA cC cmul co caddc co wph cB cB cmul co cD cD cmul co
      wph cB cB ppddot.2 ppddot.2 remulcld wph cD cD ppddot.4 ppddot.4
      remulcld readdcld wph cA cA cmul co cC cC cmul co wph cA cA ppddot.1
      ppddot.1 remulcld wph cC cC ppddot.3 ppddot.3 remulcld readdcld wph cB
      cD cmul co cB cD cmul co wph cB cD ppddot.2 ppddot.4 remulcld wph cB cD
      ppddot.2 ppddot.4 remulcld readdcld wph cA cC cmul co cA cC cmul co wph
      cA cC ppddot.1 ppddot.3 remulcld wph cA cC ppddot.1 ppddot.3 remulcld
      readdcld wph cB cB cmul co cD cD cmul co caddc co cA cA cmul co cC cC
      cmul co caddc co caddc co cA cA cmul co cC cC cmul co caddc co cB cB
      cmul co cD cD cmul co caddc co caddc co cB cD cmul co cB cD cmul co
      caddc co cA cC cmul co cA cC cmul co caddc co caddc co cle wph cB cB
      cmul co cD cD cmul co caddc co cA cA cmul co cC cC cmul co caddc co wph
      cB cB cmul co cD cD cmul co caddc co wph cB cB cmul co cD cD cmul co
      wph cB cB ppddot.2 ppddot.2 remulcld wph cD cD ppddot.4 ppddot.4
      remulcld readdcld recnd wph cA cA cmul co cC cC cmul co caddc co wph cA
      cA cmul co cC cC cmul co wph cA cA ppddot.1 ppddot.1 remulcld wph cC cC
      ppddot.3 ppddot.3 remulcld readdcld recnd addcomd wph cA cA cmul co cC
      cC cmul co caddc co cB cB cmul co cD cD cmul co caddc co caddc co cA cC
      cmul co cA cC cmul co caddc co cB cD cmul co cB cD cmul co caddc co
      caddc co cB cD cmul co cB cD cmul co caddc co cA cC cmul co cA cC cmul
      co caddc co caddc co cle wph cA cB cC cD ppddot.1 ppddot.2 ppddot.3
      ppddot.4 ppddot.le ppdiskpolsplit wph cA cC cmul co cA cC cmul co caddc
      co cB cD cmul co cB cD cmul co caddc co wph cA cC cmul co cA cC cmul co
      caddc co wph cA cC cmul co cA cC cmul co wph cA cC ppddot.1 ppddot.3
      remulcld wph cA cC ppddot.1 ppddot.3 remulcld readdcld recnd wph cB cD
      cmul co cB cD cmul co caddc co wph cB cD cmul co cB cD cmul co wph cB
      cD ppddot.2 ppddot.4 remulcld wph cB cD ppddot.2 ppddot.4 remulcld
      readdcld recnd addcomd breqtrd eqbrtrd wph cA cC ppddot.1 ppddot.3
      ppdiskpol ppdiskcancel ppdiskpoleq $.
$}

$}

${
  ppdlift.1 $e |- ( ph -> A e. RR ) $.
  ppdlift.2 $e |- ( ph -> B e. RR ) $.
  ppdlift.3 $e |- ( ph -> C e. RR ) $.
  ppdlift.4 $e |- ( ph -> ( ( 9 - C ) + ( 9 - C ) ) <_ ( ( 9 - A ) + ( 9 - B
    ) ) ) $.
$( Subtract the two Gram factors from the same constant. $)
  ppdiskdual $p |- ( ph -> ( A + B ) <_ ( C + C ) ) $=
    wph cA cB caddc co cC cC caddc co cle wbr c9 c9 caddc co cC cC caddc co
      cmin co c9 c9 caddc co cA cB caddc co cmin co cle wbr wph c9 c9 caddc
      co cC cC caddc co cmin co c9 cA cmin co c9 cB cmin co caddc co c9 c9
      caddc co cA cB caddc co cmin co cle wph c9 c9 caddc co cC cC caddc co
      cmin co c9 cC cmin co c9 cC cmin co caddc co c9 cA cmin co c9 cB cmin
      co caddc co cle wph c9 c9 cC cC wph c9 c9 cr wcel wph 9re a1i recnd wph
      c9 c9 cr wcel wph 9re a1i recnd wph cC ppdlift.3 recnd wph cC ppdlift.3
      recnd addsub4d ppdlift.4 eqbrtrd wph c9 c9 cA cB wph c9 c9 cr wcel wph
      9re a1i recnd wph c9 c9 cr wcel wph 9re a1i recnd wph cA ppdlift.1
      recnd wph cB ppdlift.2 recnd addsub4d breqtrrd wph cA cB caddc co cC cC
      caddc co c9 c9 caddc co wph cA cB ppdlift.1 ppdlift.2 readdcld wph cC
      cC ppdlift.3 ppdlift.3 readdcld wph c9 c9 c9 cr wcel wph 9re a1i c9 cr
      wcel wph 9re a1i readdcld lesub2d mpbird $.
$}
