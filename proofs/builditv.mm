${
  ppbuildmul.1 $e |- ( ph -> A e. CC ) $.
  ppbuildmul.2 $e |- ( ph -> B e. CC ) $.
  ppbuildmul.3 $e |- ( ph -> C e. CC ) $.
  ppbuildmul.4 $e |- ( ph -> C =/= 0 ) $.
  $( Move the denominator of a barycentric weight outside a product. $)
  ppbuildmul $p |- ( ph -> ( ( A / C ) x. B ) = ( ( A x. B ) / C ) ) $=
    wph cA cC cdiv co cB cmul co cB cC cdiv co cA cmul co cA cB cC cdiv co
      cmul co cA cB cmul co cC cdiv co wph cA cC cB ppbuildmul.1 ppbuildmul.3
      ppbuildmul.2 ppbuildmul.4 div13d wph cB cC cdiv co cA wph cB cC
      ppbuildmul.2 ppbuildmul.3 ppbuildmul.4 divcld ppbuildmul.1 mulcomd wph
      cA cB cmul co cC cdiv co cA cB cC cdiv co cmul co wph cA cB cC
      ppbuildmul.1 ppbuildmul.2 ppbuildmul.3 ppbuildmul.4 divassd eqcomd
      3eqtrd $.
$}

${
  ppbuildscalar.1 $e |- ( ph -> X e. RR ) $.
  ppbuildscalar.2 $e |- ( ph -> Y e. RR ) $.
  ppbuildscalar.3 $e |- ( ph -> C e. RR ) $.
  ppbuildscalar.4 $e |- ( ph -> E e. RR ) $.
  ppbuildscalar.5 $e |- ( ph -> W e. RR ) $.
  ppbuildscalar.6 $e |- ( ph -> C =/= 0 ) $.
  ppbuildscalar.7 $e |- ( ph -> W =/= 0 ) $.
  ppbuildscalar.8 $e |- ( ph -> Z = ( ( ( C x. Y ) - ( E x. X ) ) / W ) ) $.
  $( Recover one affine coordinate of the middle point from the projected
    endpoint. $)
  ppbuildscalar $p |- ( ph -> ( ( ( E / C ) x. X ) + ( ( W / C ) x. Z ) ) = Y
    ) $=
    wph cE cC cdiv co cX cmul co cW cC cdiv co cZ cmul co caddc co cE cX cmul
      co cC cdiv co cC cY cmul co cE cX cmul co cmin co cC cdiv co caddc co cC
      cY cmul co cC cdiv co cY wph cE cC cdiv co cX cmul co cE cX cmul co cC
      cdiv co cW cC cdiv co cZ cmul co cC cY cmul co cE cX cmul co cmin co cC
      cdiv co caddc wph cE cX cC wph cE ppbuildscalar.4 recnd wph cX
      ppbuildscalar.1 recnd wph cC ppbuildscalar.3 recnd ppbuildscalar.6
      ppbuildmul wph cW cC cdiv co cZ cmul co cW cC cdiv co cC cY cmul co cE
      cX cmul co cmin co cW cdiv co cmul co cW cC cY cmul co cE cX cmul co
      cmin co cW cdiv co cmul co cC cdiv co cC cY cmul co cE cX cmul co cmin
      co cC cdiv co wph cZ cC cY cmul co cE cX cmul co cmin co cW cdiv co cW
      cC cdiv co cmul ppbuildscalar.8 oveq2d wph cW cC cY cmul co cE cX cmul
      co cmin co cW cdiv co cC wph cW ppbuildscalar.5 recnd wph cC cY cmul co
      cE cX cmul co cmin co cW wph cC cY cmul co cE cX cmul co wph cC cY wph
      cC ppbuildscalar.3 recnd wph cY ppbuildscalar.2 recnd mulcld wph cE cX
      wph cE ppbuildscalar.4 recnd wph cX ppbuildscalar.1 recnd mulcld subcld
      wph cW ppbuildscalar.5 recnd ppbuildscalar.7 divcld wph cC
      ppbuildscalar.3 recnd ppbuildscalar.6 ppbuildmul wph cW cC cY cmul co cE
      cX cmul co cmin co cW cdiv co cmul co cC cY cmul co cE cX cmul co cmin
      co cC cdiv wph cC cY cmul co cE cX cmul co cmin co cW wph cC cY cmul co
      cE cX cmul co wph cC cY wph cC ppbuildscalar.3 recnd wph cY
      ppbuildscalar.2 recnd mulcld wph cE cX wph cE ppbuildscalar.4 recnd wph
      cX ppbuildscalar.1 recnd mulcld subcld wph cW ppbuildscalar.5 recnd
      ppbuildscalar.7 divcan2d oveq1d 3eqtrd oveq12d wph cE cX cmul co cC cY
      cmul co cE cX cmul co cmin co caddc co cC cdiv co cE cX cmul co cC cdiv
      co cC cY cmul co cE cX cmul co cmin co cC cdiv co caddc co cC cY cmul co
      cC cdiv co wph cE cX cmul co cC cY cmul co cE cX cmul co cmin co cC wph
      cE cX wph cE ppbuildscalar.4 recnd wph cX ppbuildscalar.1 recnd mulcld
      wph cC cY cmul co cE cX cmul co wph cC cY wph cC ppbuildscalar.3 recnd
      wph cY ppbuildscalar.2 recnd mulcld wph cE cX wph cE ppbuildscalar.4
      recnd wph cX ppbuildscalar.1 recnd mulcld subcld wph cC ppbuildscalar.3
      recnd ppbuildscalar.6 divdird wph cE cX cmul co cC cY cmul co cE cX cmul
      co cmin co caddc co cC cY cmul co cC cdiv wph cE cX cmul co cC cY cmul
      co wph cE cX wph cE ppbuildscalar.4 recnd wph cX ppbuildscalar.1 recnd
      mulcld wph cC cY wph cC ppbuildscalar.3 recnd wph cY ppbuildscalar.2
      recnd mulcld pncan3d oveq1d eqtr3d wph cY cC wph cY ppbuildscalar.2
      recnd wph cC ppbuildscalar.3 recnd ppbuildscalar.6 divcan3d 3eqtrd $.
$}

${
  ppbuildwt.1 $e |- ( ph -> C e. RR ) $.
  ppbuildwt.2 $e |- ( ph -> E e. RR ) $.
  ppbuildwt.3 $e |- ( ph -> W e. RR ) $.
  ppbuildwt.4 $e |- ( ph -> 0 < C ) $.
  ppbuildwt.5 $e |- ( ph -> 0 <_ E ) $.
  ppbuildwt.6 $e |- ( ph -> 0 < W ) $.
  ppbuildwt.7 $e |- ( ph -> W = ( C - E ) ) $.
  $( The two affine weights are nonnegative and sum to one, including the
    zero-length extension. $)
  ppbuildwt $p |- ( ph -> ( 0 <_ ( E / C ) /\ 0 <_ ( W / C ) /\ ( ( E / C ) +
    ( W / C ) ) = 1 ) ) $=
    wph cc0 cE cC cdiv co cle wbr cc0 cW cC cdiv co cle wbr cE cC cdiv co cW
      cC cdiv co caddc co c1 wceq wph cE cC ppbuildwt.2 wph cC ppbuildwt.1
      ppbuildwt.4 elrpd ppbuildwt.5 divge0d wph cW cC cdiv co wph cW cC wph cW
      ppbuildwt.3 ppbuildwt.6 elrpd wph cC ppbuildwt.1 ppbuildwt.4 elrpd
      rpdivcld rpge0d wph cE cW caddc co cC cdiv co cE cC cdiv co cW cC cdiv
      co caddc co c1 wph cE cW cC wph cE ppbuildwt.2 recnd wph cW ppbuildwt.3
      recnd wph cC ppbuildwt.1 recnd wph cC wph cC ppbuildwt.1 ppbuildwt.4
      elrpd rpne0d divdird wph cE cW caddc co cC cdiv co cC cC cdiv co c1 wph
      cE cW caddc co cC cC cdiv wph cE cW caddc co cE cC cE cmin co caddc co
      cC wph cW cC cE cmin co cE caddc ppbuildwt.7 oveq2d wph cE cC wph cE
      ppbuildwt.2 recnd wph cC ppbuildwt.1 recnd pncan3d eqtrd oveq1d wph cC
      wph cC ppbuildwt.1 recnd wph cC wph cC ppbuildwt.1 ppbuildwt.4 elrpd
      rpne0d dividd eqtrd eqtr3d 3jca $.
$}

${
  $d C s $.  $d C t $.
  $d E s $.  $d E t $.
  $d P i $.  $d P j $.  $d P k $.  $d P s $.  $d P t $.
  $d W s $.  $d W t $.
  $d X i $.  $d X j $.  $d X k $.  $d X s $.  $d X t $.  $d X u $.  $d X v $.
  $d Y i $.  $d Y j $.  $d Y k $.  $d Y s $.  $d Y t $.  $d Y u $.  $d Y v $.
  $d Z i $.  $d Z j $.  $d Z k $.  $d Z s $.  $d Z t $.
  $d i j $.  $d i k $.  $d i ph $.  $d i s $.  $d i t $.
  $d j k $.  $d j ph $.  $d j s $.  $d j t $.
  $d k s $.  $d k t $.
  $d s t $.
  $d u v $.
  ppbuilditv.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppbuilditv.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + (
    t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppbuilditv.1 $e |- ( ph -> X e. P ) $.
  ppbuilditv.2 $e |- ( ph -> Y e. P ) $.
  ppbuilditv.3 $e |- ( ph -> Z e. P ) $.
  ppbuilditv.4 $e |- ( ph -> C e. RR ) $.
  ppbuilditv.5 $e |- ( ph -> E e. RR ) $.
  ppbuilditv.6 $e |- ( ph -> W e. RR ) $.
  ppbuilditv.7 $e |- ( ph -> 0 < C ) $.
  ppbuilditv.8 $e |- ( ph -> 0 <_ E ) $.
  ppbuilditv.9 $e |- ( ph -> 0 < W ) $.
  ppbuilditv.10 $e |- ( ph -> W = ( C - E ) ) $.
  ppbuilditv.11 $e |- ( ph -> Z = <. ( ( ( C x. ( 1st ` Y ) ) - ( E x. ( 1st `
    X ) ) ) / W ) , ( ( ( C x. ( 2nd ` Y ) ) - ( E x. ( 2nd ` X ) ) ) / W ) >.
    ) $.
  $( The original endpoint lies between the initial point and the projection
    of the extended ray. $)
  ppbuilditv $p |- ( ph -> Y e. ( X I Z ) ) $=
    wph vt cP cE cC cdiv co cW cC cdiv co vi vj vk cI cX cZ cY vs ppbuilditv.i
      ppbuilditv.1 ppbuilditv.3 ppbuilditv.2 cP cvv wcel wph vu vv cP
      ppbuilditv.p ppdiskex a1i wph cE cC ppbuilditv.5 ppbuilditv.4 wph cC wph
      cC ppbuilditv.4 ppbuilditv.7 elrpd rpne0d redivcld wph cW cC
      ppbuilditv.6 ppbuilditv.4 wph cC wph cC ppbuilditv.4 ppbuilditv.7 elrpd
      rpne0d redivcld wph cC cE cW ppbuilditv.4 ppbuilditv.5 ppbuilditv.6
      ppbuilditv.7 ppbuilditv.8 ppbuilditv.9 ppbuilditv.10 ppbuildwt wph cC cE
      cW cX c1st cfv cY c1st cfv cZ c1st cfv wph vu vv cX cP ppbuilditv.p
      ppbuilditv.1 ppdisk1red wph vu vv cY cP ppbuilditv.p ppbuilditv.2
      ppdisk1red ppbuilditv.4 ppbuilditv.5 ppbuilditv.6 wph cC wph cC
      ppbuilditv.4 ppbuilditv.7 elrpd rpne0d wph cW wph cW ppbuilditv.6
      ppbuilditv.9 elrpd rpne0d wph cC cY c1st cfv cmul co cE cX c1st cfv cmul
      co cmin co cC cY c2nd cfv cmul co cE cX c2nd cfv cmul co cmin co cW cZ
      ppbuilditv.11 ppproj1 ppbuildscalar wph cC cE cW cX c2nd cfv cY c2nd cfv
      cZ c2nd cfv wph vu vv cX cP ppbuilditv.p ppbuilditv.1 ppdisk2red wph vu
      vv cY cP ppbuilditv.p ppbuilditv.2 ppdisk2red ppbuilditv.4 ppbuilditv.5
      ppbuilditv.6 wph cC wph cC ppbuilditv.4 ppbuilditv.7 elrpd rpne0d wph cW
      wph cW ppbuilditv.6 ppbuilditv.9 elrpd rpne0d wph cC cY c1st cfv cmul co
      cE cX c1st cfv cmul co cmin co cC cY c2nd cfv cmul co cE cX c2nd cfv
      cmul co cmin co cW cZ ppbuilditv.11 ppproj2 ppbuildscalar ppaschintro $.
$}
