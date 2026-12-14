$( Project a unit vector from homogeneous coordinates onto the affine disk. $)

${
  ppprojxy.z $e |- ( ph -> Z = <. ( L / W ) , ( M / W ) >. ) $.
  ppproj1 $p |- ( ph -> ( 1st ` Z ) = ( L / W ) ) $=
    wph cZ cL cW cdiv co cM cW cdiv co cop wceq cZ c1st cfv cL cW cdiv co
      wceq ppprojxy.z cL cW cdiv co cM cW cdiv co cZ cL cW cdiv ovex cM cW
      cdiv ovex op1std syl $.
  ppproj2 $p |- ( ph -> ( 2nd ` Z ) = ( M / W ) ) $=
    wph cZ cL cW cdiv co cM cW cdiv co cop wceq cZ c2nd cfv cM cW cdiv co
      wceq ppprojxy.z cL cW cdiv co cM cW cdiv co cZ cL cW cdiv ovex cM cW
      cdiv ovex op2ndd syl $.
  ppprojpair $p |- ( ph -> Z = <. ( 1st ` Z ) , ( 2nd ` Z ) >. ) $=
    wph cZ cL cW cdiv co cM cW cdiv co cop cZ c1st cfv cZ c2nd cfv cop
      ppprojxy.z wph cZ c1st cfv cL cW cdiv co cZ c2nd cfv cM cW cdiv co wph
      cL cM cW cZ ppprojxy.z ppproj1 wph cL cM cW cZ ppprojxy.z ppproj2
      opeq12d eqtr4d $.
${
  ppprojxy.n $e |- ( ph -> ( 9 - ( ( ( L / W ) x. ( L / W ) ) + ( ( M / W )
    x. ( M / W ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $.
  ppprojmag $p |- ( ph -> ( 9 - ( ( ( 1st ` Z ) x. ( 1st ` Z ) ) + ( ( 2nd `
    Z ) x. ( 2nd ` Z ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $=
    wph c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co
      caddc co cmin co c9 cL cW cdiv co cL cW cdiv co cmul co cM cW cdiv co
      cM cW cdiv co cmul co caddc co cmin co c1 cW c2 cexp co cdiv co wph cZ
      c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv cmul co caddc co
      cL cW cdiv co cL cW cdiv co cmul co cM cW cdiv co cM cW cdiv co cmul co
      caddc co c9 cmin wph cZ c1st cfv cZ c1st cfv cmul co cL cW cdiv co cL
      cW cdiv co cmul co cZ c2nd cfv cZ c2nd cfv cmul co cM cW cdiv co cM cW
      cdiv co cmul co caddc wph cZ c1st cfv cL cW cdiv co cZ c1st cfv cL cW
      cdiv co cmul wph cL cM cW cZ ppprojxy.z ppproj1 wph cL cM cW cZ
      ppprojxy.z ppproj1 oveq12d wph cZ c2nd cfv cM cW cdiv co cZ c2nd cfv cM
      cW cdiv co cmul wph cL cM cW cZ ppprojxy.z ppproj2 wph cL cM cW cZ
      ppprojxy.z ppproj2 oveq12d oveq12d oveq2d ppprojxy.n eqtrd $.
$}

$}

${
  $d u v $.
  $d u Z $.
  $d v Z $.
  ppprojm.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppprojm.1 $e |- ( ph -> L e. RR ) $.
  ppprojm.2 $e |- ( ph -> M e. RR ) $.
  ppprojm.3 $e |- ( ph -> W e. RR ) $.
  ppprojm.w $e |- ( ph -> W =/= 0 ) $.
  ppprojm.z $e |- ( ph -> Z = <. ( L / W ) , ( M / W ) >. ) $.
  ppprojm.n $e |- ( ph -> ( 9 - ( ( ( L / W ) x. ( L / W ) ) + ( ( M / W ) x.
    ( M / W ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $.
$( The affine image lies strictly in the disk even before the sign of W is known. $)
  ppprojmem $p |- ( ph -> Z e. P ) $=
    wph cZ cZ c1st cfv cZ c2nd cfv cop cP wph cL cM cW cZ ppprojm.z
      ppprojpair wph cZ c1st cfv cr wcel cZ c2nd cfv cr wcel cZ c1st cfv c2
      cexp co cZ c2nd cfv c2 cexp co caddc co c9 clt wbr w3a cZ c1st cfv cZ
      c2nd cfv cop cP wcel wph cZ c1st cfv cr wcel cZ c2nd cfv cr wcel cZ
      c1st cfv c2 cexp co cZ c2nd cfv c2 cexp co caddc co c9 clt wbr wph cZ
      c1st cfv cL cW cdiv co cr wph cL cM cW cZ ppprojm.z ppproj1 wph cL cW
      ppprojm.1 ppprojm.3 ppprojm.w redivcld eqeltrd wph cZ c2nd cfv cM cW
      cdiv co cr wph cL cM cW cZ ppprojm.z ppproj2 wph cM cW ppprojm.2
      ppprojm.3 ppprojm.w redivcld eqeltrd wph cZ c1st cfv c2 cexp co cZ c2nd
      cfv c2 cexp co caddc co cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ
      c2nd cfv cmul co caddc co c9 clt wph cZ c1st cfv c2 cexp co cZ c1st cfv
      cZ c1st cfv cmul co cZ c2nd cfv c2 cexp co cZ c2nd cfv cZ c2nd cfv cmul
      co caddc wph cZ c1st cfv wph cZ c1st cfv wph cZ c1st cfv cL cW cdiv co
      cr wph cL cM cW cZ ppprojm.z ppproj1 wph cL cW ppprojm.1 ppprojm.3
      ppprojm.w redivcld eqeltrd recnd sqvald wph cZ c2nd cfv wph cZ c2nd cfv
      wph cZ c2nd cfv cM cW cdiv co cr wph cL cM cW cZ ppprojm.z ppproj2 wph
      cM cW ppprojm.2 ppprojm.3 ppprojm.w redivcld eqeltrd recnd sqvald
      oveq12d wph cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd cfv
      cmul co caddc co c9 clt wbr cc0 c9 cZ c1st cfv cZ c1st cfv cmul co cZ
      c2nd cfv cZ c2nd cfv cmul co caddc co cmin co clt wbr wph cc0 c1 cW c2
      cexp co cdiv co c9 cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ c2nd
      cfv cmul co caddc co cmin co clt wph c1 cW c2 cexp co c1 cr wcel wph
      1re a1i wph cW ppprojm.3 resqcld cc0 c1 clt wbr wph 0lt1 a1i wph cW
      ppprojm.3 ppprojm.w sqgt0d divgt0d wph cL cM cW cZ ppprojm.z ppprojm.n
      ppprojmag breqtrrd wph cZ c1st cfv cZ c1st cfv cmul co cZ c2nd cfv cZ
      c2nd cfv cmul co caddc co c9 wph cZ c1st cfv cZ c1st cfv cmul co cZ
      c2nd cfv cZ c2nd cfv cmul co wph cZ c1st cfv cZ c1st cfv wph cZ c1st
      cfv cL cW cdiv co cr wph cL cM cW cZ ppprojm.z ppproj1 wph cL cW
      ppprojm.1 ppprojm.3 ppprojm.w redivcld eqeltrd wph cZ c1st cfv cL cW
      cdiv co cr wph cL cM cW cZ ppprojm.z ppproj1 wph cL cW ppprojm.1
      ppprojm.3 ppprojm.w redivcld eqeltrd remulcld wph cZ c2nd cfv cZ c2nd
      cfv wph cZ c2nd cfv cM cW cdiv co cr wph cL cM cW cZ ppprojm.z ppproj2
      wph cM cW ppprojm.2 ppprojm.3 ppprojm.w redivcld eqeltrd wph cZ c2nd
      cfv cM cW cdiv co cr wph cL cM cW cZ ppprojm.z ppproj2 wph cM cW
      ppprojm.2 ppprojm.3 ppprojm.w redivcld eqeltrd remulcld readdcld c9 cr
      wcel wph 9re a1i posdifd mpbird eqbrtrd 3jca vu vv cZ c1st cfv cZ c2nd
      cfv cP ppprojm.p cZ c1st fvex cZ c2nd fvex ppdiskel sylibr eqeltrd $.
$}
