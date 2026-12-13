${
  ppgramrng.1 $e |- ( ph -> F e. RR ) $.
  ppgramrng.2 $e |- ( ph -> G e. RR ) $.
  ppgramrng.3 $e |- ( ph -> H e. RR ) $.
  ppgramrng.4 $e |- ( ph -> 0 < F ) $.
  ppgramrng.5 $e |- ( ph -> 0 < G ) $.
  ppgramreal $p |- ( ph -> ( ( H ^ 2 ) / ( F x. G ) ) e. RR ) $=
    wph cH c2 cexp co cF cG cmul co wph cH ppgramrng.3 resqcld wph cF cG
      ppgramrng.1 ppgramrng.2 remulcld wph cF cG cmul co wph cF cG
      ppgramrng.1 ppgramrng.2 ppgramrng.4 ppgramrng.5 mulgt0d gt0ne0d
      redivcld $.
  ppgramrng.6 $e |- ( ph -> ( F + G ) <_ ( H + H ) ) $.
$( A positive pair of radial factors bounds the mixed factor away from zero. $)
  ppgramhpos $p |- ( ph -> 0 < H ) $=
    wph cc0 cH clt wbr c2 cc0 cmul co c2 cH cmul co clt wbr wph cc0 cH cH
      caddc co c2 cc0 cmul co c2 cH cmul co clt wph cc0 cF cG caddc co cH cH
      caddc co cc0 cr wcel wph 0re a1i wph cF cG ppgramrng.1 ppgramrng.2
      readdcld wph cH cH ppgramrng.3 ppgramrng.3 readdcld wph cF cG
      ppgramrng.1 ppgramrng.2 ppgramrng.4 ppgramrng.5 addgt0d ppgramrng.6
      ltletrd wph c2 wph c2 c2 cr wcel wph 2re a1i recnd mul01d wph cH wph cH
      ppgramrng.3 recnd 2timesd 3brtr4d wph cc0 cH c2 cc0 cr wcel wph 0re a1i
      ppgramrng.3 c2 crp wcel wph 2rp a1i ltmul2d mpbird $.
$( Multiply by F, bound twice F H by F F + H H, then cancel F F. $)
  ppgramprod $p |- ( ph -> ( F x. G ) <_ ( H ^ 2 ) ) $=
    wph cF cG cmul co cH cH cmul co cH c2 cexp co cle wph cF cG cmul co cH cH
      cmul co cle wbr cF cF cmul co cF cG cmul co caddc co cF cF cmul co cH
      cH cmul co caddc co cle wbr wph cF cF cmul co cF cG cmul co caddc co cF
      cH cmul co cF cH cmul co caddc co cF cF cmul co cH cH cmul co caddc co
      wph cF cF cmul co cF cG cmul co wph cF cF ppgramrng.1 ppgramrng.1
      remulcld wph cF cG ppgramrng.1 ppgramrng.2 remulcld readdcld wph cF cH
      cmul co cF cH cmul co wph cF cH ppgramrng.1 ppgramrng.3 remulcld wph cF
      cH ppgramrng.1 ppgramrng.3 remulcld readdcld wph cF cF cmul co cH cH
      cmul co wph cF cF ppgramrng.1 ppgramrng.1 remulcld wph cH cH
      ppgramrng.3 ppgramrng.3 remulcld readdcld wph cF cF cG caddc co cmul co
      cF cH cH caddc co cmul co cF cF cmul co cF cG cmul co caddc co cF cH
      cmul co cF cH cmul co caddc co cle wph cF cG caddc co cH cH caddc co cF
      wph cF cG ppgramrng.1 ppgramrng.2 readdcld wph cH cH ppgramrng.3
      ppgramrng.3 readdcld ppgramrng.1 wph cc0 cF cc0 cr wcel wph 0re a1i
      ppgramrng.1 ppgramrng.4 ltled ppgramrng.6 lemul2ad wph cF cF cG wph cF
      ppgramrng.1 recnd wph cF ppgramrng.1 recnd wph cG ppgramrng.2 recnd
      adddid wph cF cH cH wph cF ppgramrng.1 recnd wph cH ppgramrng.3 recnd
      wph cH ppgramrng.3 recnd adddid 3brtr3d wph cF cH ppgramrng.1
      ppgramrng.3 ppdiskpol letrd wph cF cG cmul co cH cH cmul co cF cF cmul
      co wph cF cG ppgramrng.1 ppgramrng.2 remulcld wph cH cH ppgramrng.3
      ppgramrng.3 remulcld wph cF cF ppgramrng.1 ppgramrng.1 remulcld leadd2d
      mpbird wph cH wph cH ppgramrng.3 recnd sqvald breqtrrd $.
$( The squared quotient is at least one. $)
  ppgramge $p |- ( ph -> 1 <_ ( ( H ^ 2 ) / ( F x. G ) ) ) $=
    wph cF cG cmul co cF cG cmul co cdiv co c1 cH c2 cexp co cF cG cmul co
      cdiv co cle wph cF cG cmul co wph cF cG cmul co wph cF cG ppgramrng.1
      ppgramrng.2 remulcld recnd wph cF cG cmul co wph cF cG ppgramrng.1
      ppgramrng.2 ppgramrng.4 ppgramrng.5 mulgt0d gt0ne0d dividd wph cF cG
      cmul co cH c2 cexp co cle wbr cF cG cmul co cF cG cmul co cdiv co cH c2
      cexp co cF cG cmul co cdiv co cle wbr wph cF cG cH ppgramrng.1
      ppgramrng.2 ppgramrng.3 ppgramrng.4 ppgramrng.5 ppgramrng.6 ppgramprod
      wph cF cG cmul co cH c2 cexp co cF cG cmul co wph cF cG ppgramrng.1
      ppgramrng.2 remulcld wph cH ppgramrng.3 resqcld wph cF cG cmul co wph
      cF cG ppgramrng.1 ppgramrng.2 remulcld wph cF cG ppgramrng.1
      ppgramrng.2 ppgramrng.4 ppgramrng.5 mulgt0d elrpd lediv1d mpbid
      eqbrtrrd $.
$}

${
  ppddub.1 $e |- ( ph -> A e. RR ) $.
  ppddub.2 $e |- ( ph -> B e. RR ) $.
  ppddub.3 $e |- ( ph -> C e. RR ) $.
  ppddub.4 $e |- ( ph -> ( C + C ) <_ ( A + B ) ) $.
  ppdiskdual2 $p |- ( ph -> ( ( 9 - A ) + ( 9 - B ) ) <_ ( ( 9 - C ) + ( 9 -
    C ) ) ) $=
    wph c9 c9 caddc co cA cB caddc co cmin co c9 c9 caddc co cC cC caddc co
      cmin co c9 cA cmin co c9 cB cmin co caddc co c9 cC cmin co c9 cC cmin
      co caddc co cle wph cC cC caddc co cA cB caddc co cle wbr c9 c9 caddc
      co cA cB caddc co cmin co c9 c9 caddc co cC cC caddc co cmin co cle wbr
      ppddub.4 wph cC cC caddc co cA cB caddc co c9 c9 caddc co wph cC cC
      ppddub.3 ppddub.3 readdcld wph cA cB ppddub.1 ppddub.2 readdcld wph c9
      c9 c9 cr wcel wph 9re a1i c9 cr wcel wph 9re a1i readdcld lesub2d mpbid
      wph c9 c9 cA cB wph c9 c9 cr wcel wph 9re a1i recnd wph c9 c9 cr wcel
      wph 9re a1i recnd wph cA ppddub.1 recnd wph cB ppddub.2 recnd addsub4d
      wph c9 c9 cC cC wph c9 c9 cr wcel wph 9re a1i recnd wph c9 c9 cr wcel
      wph 9re a1i recnd wph cC ppddub.3 recnd wph cC ppddub.3 recnd addsub4d
      3brtr3d $.
$}

${
  $d u v $.
  $d u A $.
  $d u B $.
  $d v A $.
  $d v B $.
  ppma3.rP $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
    v ^ 2 ) ) < 9 ) } $.
  ppma3.ra $e |- ( ph -> A e. P ) $.
  ppma3.rb $e |- ( ph -> B e. P ) $.
$( Twice the mixed factor dominates the sum of the radial factors. $)
  ppdiskavg $p |- ( ph -> ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` A ) ) + ( ( 2nd
    ` A ) x. ( 2nd ` A ) ) ) ) + ( 9 - ( ( ( 1st ` B ) x. ( 1st ` B ) ) + ( (
    2nd ` B ) x. ( 2nd ` B ) ) ) ) ) <_ ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B
    ) ) + ( ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) + ( 9 - ( ( ( 1st ` A ) x. ( 1st
    ` B ) ) + ( ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) ) ) $=
    wph cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co
      caddc co cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul
      co caddc co wph cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv
      cmul co wph cA c1st cfv cA c1st cfv wph vu vv cA cP ppma3.rP ppma3.ra
      ppdisk1red wph vu vv cA cP ppma3.rP ppma3.ra ppdisk1red remulcld wph cA
      c2nd cfv cA c2nd cfv wph vu vv cA cP ppma3.rP ppma3.ra ppdisk2red wph
      vu vv cA cP ppma3.rP ppma3.ra ppdisk2red remulcld readdcld wph cB c1st
      cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co wph cB c1st cfv
      cB c1st cfv wph vu vv cB cP ppma3.rP ppma3.rb ppdisk1red wph vu vv cB
      cP ppma3.rP ppma3.rb ppdisk1red remulcld wph cB c2nd cfv cB c2nd cfv
      wph vu vv cB cP ppma3.rP ppma3.rb ppdisk2red wph vu vv cB cP ppma3.rP
      ppma3.rb ppdisk2red remulcld readdcld wph cA c1st cfv cB c1st cfv cmul
      co cA c2nd cfv cB c2nd cfv cmul co wph cA c1st cfv cB c1st cfv wph vu
      vv cA cP ppma3.rP ppma3.ra ppdisk1red wph vu vv cB cP ppma3.rP ppma3.rb
      ppdisk1red remulcld wph cA c2nd cfv cB c2nd cfv wph vu vv cA cP
      ppma3.rP ppma3.ra ppdisk2red wph vu vv cB cP ppma3.rP ppma3.rb
      ppdisk2red remulcld readdcld wph cA c1st cfv cA c2nd cfv cB c1st cfv cB
      c2nd cfv wph vu vv cA cP ppma3.rP ppma3.ra ppdisk1red wph vu vv cA cP
      ppma3.rP ppma3.ra ppdisk2red wph vu vv cB cP ppma3.rP ppma3.rb
      ppdisk1red wph vu vv cB cP ppma3.rP ppma3.rb ppdisk2red ppdiskdot
      ppdiskdual2 $.
  ppdiskmixpos $p |- ( ph -> 0 < ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( (
    2nd ` A ) x. ( 2nd ` B ) ) ) ) ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd
      cfv cmul co caddc co cmin co c9 cA c1st cfv cB c1st cfv cmul co cA c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co wph vv vu cA cP ppma3.rP
      ppma3.ra ppdisknd wph vv vu cB cP ppma3.rP ppma3.rb ppdisknd wph vv vu
      cA cB cP ppma3.rP ppma3.ra ppma3.rb ppdisknred wph vv vu cA cP ppma3.rP
      ppma3.ra ppdisknposd wph vv vu cB cP ppma3.rP ppma3.rb ppdisknposd wph
      vv vu cA cB cP ppma3.rP ppma3.ra ppma3.rb ppdiskavg ppgramhpos $.
  ppdiskqre $p |- ( ph -> ( ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + ( (
    2nd ` A ) x. ( 2nd ` B ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` A ) x. ( 1st `
    A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. ( 9 - ( ( ( 1st ` B ) x. (
    1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd ` B ) ) ) ) ) ) e. RR ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd
      cfv cmul co caddc co cmin co c9 cA c1st cfv cB c1st cfv cmul co cA c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co wph vv vu cA cP ppma3.rP
      ppma3.ra ppdisknd wph vv vu cB cP ppma3.rP ppma3.rb ppdisknd wph vv vu
      cA cB cP ppma3.rP ppma3.ra ppma3.rb ppdisknred wph vv vu cA cP ppma3.rP
      ppma3.ra ppdisknposd wph vv vu cB cP ppma3.rP ppma3.rb ppdisknposd
      ppgramreal $.
  ppdiskqge $p |- ( ph -> 1 <_ ( ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + (
    ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` A ) x. ( 1st
    ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. ( 9 - ( ( ( 1st ` B ) x.
    ( 1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd ` B ) ) ) ) ) ) ) $=
    wph c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co
      caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd
      cfv cmul co caddc co cmin co c9 cA c1st cfv cB c1st cfv cmul co cA c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co wph vv vu cA cP ppma3.rP
      ppma3.ra ppdisknd wph vv vu cB cP ppma3.rP ppma3.rb ppdisknd wph vv vu
      cA cB cP ppma3.rP ppma3.ra ppma3.rb ppdisknred wph vv vu cA cP ppma3.rP
      ppma3.ra ppdisknposd wph vv vu cB cP ppma3.rP ppma3.rb ppdisknposd wph
      vv vu cA cB cP ppma3.rP ppma3.ra ppma3.rb ppdiskavg ppgramge $.
  ppma3.rne $e |- ( ph -> A =/= B ) $.
  ppdiskqgt $p |- ( ph -> 1 < ( ( ( 9 - ( ( ( 1st ` A ) x. ( 1st ` B ) ) + (
    ( 2nd ` A ) x. ( 2nd ` B ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` A ) x. ( 1st
    ` A ) ) + ( ( 2nd ` A ) x. ( 2nd ` A ) ) ) ) x. ( 9 - ( ( ( 1st ` B ) x.
    ( 1st ` B ) ) + ( ( 2nd ` B ) x. ( 2nd ` B ) ) ) ) ) ) ) $=
    wph c1 c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv
      cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul co cdiv
      co clt wbr c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv
      cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co
      cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st
      cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul co
      cdiv co c1 wne wph cA cB wne c9 cA c1st cfv cB c1st cfv cmul co cA c2nd
      cfv cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA
      c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB
      c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co
      cmin co cmul co cdiv co c1 wne ppma3.rne wph c9 cA c1st cfv cB c1st cfv
      cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9
      cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv
      cmul co caddc co cmin co cmul co cdiv co c1 cA cB wph c9 cA c1st cfv cB
      c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2
      cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul
      co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co cmul co cdiv co c1 wceq cA cB wceq
      wph c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv
      cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul co cdiv
      co c1 wceq wa vv vu cA cB cP ppma3.rP wph cA cP wcel c9 cA c1st cfv cB
      c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2
      cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul
      co caddc co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co cmul co cdiv co c1 wceq ppma3.ra
      adantr wph cB cP wcel c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv
      cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv
      cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co
      cmul co cdiv co c1 wceq ppma3.rb adantr wph c9 cA c1st cfv cB c1st cfv
      cmul co cA c2nd cfv cB c2nd cfv cmul co caddc co cmin co c2 cexp co c9
      cA c1st cfv cA c1st cfv cmul co cA c2nd cfv cA c2nd cfv cmul co caddc
      co cmin co c9 cB c1st cfv cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv
      cmul co caddc co cmin co cmul co cdiv co c1 wceq simpr ppdisksame ex
      necon3d mpd wph c1 c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB
      c2nd cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv
      cmul co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv
      cB c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co
      cmul co cdiv co c1 cr wcel wph 1re a1i wph vv vu cA cB cP ppma3.rP
      ppma3.ra ppma3.rb ppdiskqre wph vv vu cA cB cP ppma3.rP ppma3.ra
      ppma3.rb ppdiskqge leltned mpbird $.
$}

${
  $d u v $.
  $d i j $.
  $d i P $.
  $d j P $.
  $d i A $.
  $d j A $.
  $d i B $.
  $d j B $.
  $d u A $.
  $d v A $.
  $d u B $.
  $d v B $.
  ppma3.valP $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) +
    ( v ^ 2 ) ) < 9 ) } $.
  ppma3.valD $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
    1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
    1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
    ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
    ) $.
  ppma3.va $e |- ( ph -> A e. P ) $.
  ppma3.vb $e |- ( ph -> B e. P ) $.
  ppdiskdre $p |- ( ph -> ( A D B ) e. RR ) $=
    wph cA cB cD co c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd
      cfv cmul co caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul
      co cA c2nd cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB
      c1st cfv cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul
      co cdiv co cr wph vv vu cA cB cD cP vi vj ppma3.valP ppma3.valD
      ppma3.va ppma3.vb ppdiskdval wph vv vu cA cB cP ppma3.valP ppma3.va
      ppma3.vb ppdiskqre eqeltrd $.
  ppdiskdge $p |- ( ph -> 1 <_ ( A D B ) ) $=
    wph c1 c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv
      cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul co cdiv
      co cA cB cD co cle wph vv vu cA cB cP ppma3.valP ppma3.va ppma3.vb
      ppdiskqge wph vv vu cA cB cD cP vi vj ppma3.valP ppma3.valD ppma3.va
      ppma3.vb ppdiskdval breqtrrd $.
  ppma3.vne $e |- ( ph -> A =/= B ) $.
$( Strict inequality for distinct points of the disk. $)
  ppdiskdgt $p |- ( ph -> 1 < ( A D B ) ) $=
    wph c1 c9 cA c1st cfv cB c1st cfv cmul co cA c2nd cfv cB c2nd cfv cmul co
      caddc co cmin co c2 cexp co c9 cA c1st cfv cA c1st cfv cmul co cA c2nd
      cfv cA c2nd cfv cmul co caddc co cmin co c9 cB c1st cfv cB c1st cfv
      cmul co cB c2nd cfv cB c2nd cfv cmul co caddc co cmin co cmul co cdiv
      co cA cB cD co clt wph vv vu cA cB cP ppma3.valP ppma3.va ppma3.vb
      ppma3.vne ppdiskqgt wph vv vu cA cB cD cP vi vj ppma3.valP ppma3.valD
      ppma3.va ppma3.vb ppdiskdval breqtrrd $.
$}
