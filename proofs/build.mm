  ${
    $d Z z $.
    $d Y z $.
    $d X z $.
    $d P z $.
    $d I z $.
    $d G z $.
    $d F z $.
    $d D z $.
    ppmbuildwit.1 $e |- ( ph -> Z e. P ) $.
    ppmbuildwit.2 $e |- ( ph -> Y e. ( X I Z ) ) $.
    ppmbuildwit.3 $e |- ( ph -> ( Y D Z ) = ( F D G ) ) $.
    $( Bind the constructed point in the conclusion of segment construction. $)
    ppmbuildwit $p |- ( ph -> E. z e. P ( Y e. ( X I z ) /\ ( Y D z ) = ( F D G
      ) ) ) $=
      wph cZ cP wcel cY cX cZ cI co wcel cY cZ cD co cF cG cD co wceq wa cY cX
        vz cv cI co wcel cY vz cv cD co cF cG cD co wceq wa vz cP wrex
        ppmbuildwit.1 wph cY cX cZ cI co wcel cY cZ cD co cF cG cD co wceq
        ppmbuildwit.2 ppmbuildwit.3 jca cY cX vz cv cI co wcel cY vz cv cD co
        cF cG cD co wceq wa cY cX cZ cI co wcel cY cZ cD co cF cG cD co wceq wa
        vz cZ cP vz cv cZ wceq cY cX vz cv cI co wcel cY cX cZ cI co wcel cY vz
        cv cD co cF cG cD co wceq cY cZ cD co cF cG cD co wceq vz cv cZ wceq cX
        vz cv cI co cX cZ cI co cY vz cv cZ cX cI oveq2 eleq2d vz cv cZ wceq cY
        vz cv cD co cY cZ cD co cF cG cD co vz cv cZ cY cD oveq2 eqeq1d anbi12d
        rspcev syl2anc $.
  $}

  ${
    $d Z i j k s t $.
    $d Y i j k s t $.
    $d X i j k s t $.
    $d P i j k s t $.
    $d Z u v $.
    $d i j ph $.
    $d Y u v $.
    $d X u v $.
    $d W s t $.
    $d E s t $.
    $d C s t $.
    $d Z z $.
    $d Y z $.
    $d X z $.
    $d P z $.
    $d I z $.
    $d G z $.
    $d F z $.
    $d D z $.
    ppmbuildproj.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2
      ) + ( v ^ 2 ) ) < 9 ) } $.
    ppmbuildproj.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x.
      ( 1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
      1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
      ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
      ) $.
    ppmbuildproj.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t
      e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) )
      + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x.
      ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppmbuildproj.1 $e |- ( ph -> X e. P ) $.
    ppmbuildproj.2 $e |- ( ph -> Y e. P ) $.
    ppmbuildproj.3 $e |- ( ph -> A e. RR ) $.
    ppmbuildproj.4 $e |- ( ph -> B e. RR ) $.
    ppmbuildproj.5 $e |- ( ph -> 0 < A ) $.
    ppmbuildproj.6 $e |- ( ph -> 0 <_ B ) $.
    ppmbuildproj.7 $e |- ( ph -> S e. RR ) $.
    ppmbuildproj.8 $e |- ( ph -> 0 < S ) $.
    ppmbuildproj.9 $e |- ( ph -> ( S ^ 2 ) = ( F D G ) ) $.
    ppmbuildproj.10 $e |- ( ph -> ( A - ( B x. ( sqrt ` ( X D Y ) ) ) ) = S )
      $.
    ppmbuildproj.11 $e |- ( ph -> C = ( A / ( sqrt ` ( 9 - ( ( ( 1st ` Y ) x. (
      1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) ) ) $.
    ppmbuildproj.12 $e |- ( ph -> E = ( B / ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. (
      1st ` X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) ) $.
    ppmbuildproj.13 $e |- ( ph -> W = ( C - E ) ) $.
    ppmbuildproj.14 $e |- ( ph -> L = ( ( C x. ( 1st ` Y ) ) - ( E x. ( 1st ` X
      ) ) ) ) $.
    ppmbuildproj.15 $e |- ( ph -> M = ( ( C x. ( 2nd ` Y ) ) - ( E x. ( 2nd ` X
      ) ) ) ) $.
    ppmbuildproj.16 $e |- ( ph -> C e. RR ) $.
    ppmbuildproj.17 $e |- ( ph -> E e. RR ) $.
    ppmbuildproj.18 $e |- ( ph -> L e. RR ) $.
    ppmbuildproj.19 $e |- ( ph -> M e. RR ) $.
    ppmbuildproj.20 $e |- ( ph -> W e. RR ) $.
    ppmbuildproj.21 $e |- ( ph -> W =/= 0 ) $.
    ppmbuildproj.22 $e |- ( ph -> Z = <. ( L / W ) , ( M / W ) >. ) $.
    ppmbuildproj.23 $e |- ( ph -> ( 9 - ( ( ( L / W ) x. ( L / W ) ) + ( ( M /
      W ) x. ( M / W ) ) ) ) = ( 1 / ( W ^ 2 ) ) ) $.
    $( Project the normalized point, use positive projective weight to obtain
      betweenness and transfer the prescribed squared distance. $)
    ppmbuildproj $p |- ( ph -> E. z e. P ( Y e. ( X I z ) /\ ( Y D z ) = ( F D
      G ) ) ) $=
      wph vz cD cP cF cG cI cX cY cZ wph vv vu cP cL cM cW cZ ppmbuildproj.p
        ppmbuildproj.18 ppmbuildproj.19 ppmbuildproj.20 ppmbuildproj.21
        ppmbuildproj.22 ppmbuildproj.23 ppprojmem wph vv vu vt cC cP vi vj vk
        cE cI cW cX cY cZ vs ppmbuildproj.p ppmbuildproj.i ppmbuildproj.1
        ppmbuildproj.2 wph vv vu cP cL cM cW cZ ppmbuildproj.p ppmbuildproj.18
        ppmbuildproj.19 ppmbuildproj.20 ppmbuildproj.21 ppmbuildproj.22
        ppmbuildproj.23 ppprojmem ppmbuildproj.16 ppmbuildproj.17
        ppmbuildproj.20 wph cc0 cA c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
        cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co cC clt wph
        cA c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
        caddc co cmin co csqrt cfv ppmbuildproj.3 wph vv vu cY cP
        ppmbuildproj.p ppmbuildproj.2 pplifthre ppmbuildproj.5 wph vv vu cY cP
        ppmbuildproj.p ppmbuildproj.2 pplifthpos divgt0d ppmbuildproj.11
        breqtrrd wph cc0 cB c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX
        c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co cE cle wph cB c9 cX
        c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co
        cmin co csqrt cfv ppmbuildproj.4 wph c9 cX c1st cfv cX c1st cfv cmul co
        cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv wph vv vu cX
        cP ppmbuildproj.p ppmbuildproj.1 pplifthre wph vv vu cX cP
        ppmbuildproj.p ppmbuildproj.1 pplifthpos elrpd ppmbuildproj.6 divge0d
        ppmbuildproj.12 breqtrrd wph vv vu cA cB cC cD cP cS vi vj cE cL cM cW
        cX cY cZ ppmbuildproj.p ppmbuildproj.d ppmbuildproj.1 ppmbuildproj.2
        ppmbuildproj.3 ppmbuildproj.4 ppmbuildproj.16 ppmbuildproj.17
        ppmbuildproj.18 ppmbuildproj.19 ppmbuildproj.20 ppmbuildproj.7
        ppmbuildproj.8 ppmbuildproj.10 ppmbuildproj.11 ppmbuildproj.12
        ppmbuildproj.13 ppmbuildproj.14 ppmbuildproj.15 ppmbuildproj.21
        ppmbuildproj.22 ppmbuildproj.23 ppprojpos ppmbuildproj.13 wph cZ cL cW
        cdiv co cM cW cdiv co cop cC cY c1st cfv cmul co cE cX c1st cfv cmul co
        cmin co cW cdiv co cC cY c2nd cfv cmul co cE cX c2nd cfv cmul co cmin
        co cW cdiv co cop ppmbuildproj.22 wph cL cW cdiv co cC cY c1st cfv cmul
        co cE cX c1st cfv cmul co cmin co cW cdiv co cM cW cdiv co cC cY c2nd
        cfv cmul co cE cX c2nd cfv cmul co cmin co cW cdiv co wph cL cC cY c1st
        cfv cmul co cE cX c1st cfv cmul co cmin co cW cdiv ppmbuildproj.14
        oveq1d wph cM cC cY c2nd cfv cmul co cE cX c2nd cfv cmul co cmin co cW
        cdiv ppmbuildproj.15 oveq1d opeq12d eqtrd ppbuilditv wph cY cZ cD co cS
        c2 cexp co cF cG cD co wph vv vu cA cB cC cD cP cS vi vj cE cL cM cW cX
        cY cZ ppmbuildproj.p ppmbuildproj.d ppmbuildproj.1 ppmbuildproj.2
        ppmbuildproj.3 ppmbuildproj.4 ppmbuildproj.16 ppmbuildproj.17
        ppmbuildproj.18 ppmbuildproj.19 ppmbuildproj.20 ppmbuildproj.7
        ppmbuildproj.8 ppmbuildproj.10 ppmbuildproj.11 ppmbuildproj.12
        ppmbuildproj.13 ppmbuildproj.14 ppmbuildproj.15 ppmbuildproj.21
        ppmbuildproj.22 ppmbuildproj.23 ppprojdist ppmbuildproj.9 eqtrd
        ppmbuildwit $.
  $}

  ${
    $d Y i j k s t $.
    $d X i j k s t $.
    $d W i j k s t $.
    $d P i j k s t $.
    $d M i j k s t $.
    $d L i j k s t $.
    $d Y u v $.
    $d i j ph $.
    $d X u v $.
    $d W u v $.
    $d M u v $.
    $d L u v $.
    $d E s t $.
    $d C s t $.
    $d Y z $.
    $d X z $.
    $d W z $.
    $d P z $.
    $d M z $.
    $d L z $.
    $d I z $.
    $d G z $.
    $d F z $.
    $d D z $.
    ppmbuildalg.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 )
      + ( v ^ 2 ) ) < 9 ) } $.
    ppmbuildalg.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x.
      ( 1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
      1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
      ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
      ) $.
    ppmbuildalg.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
      RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
      ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
      2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppmbuildalg.1 $e |- ( ph -> X e. P ) $.
    ppmbuildalg.2 $e |- ( ph -> Y e. P ) $.
    ppmbuildalg.3 $e |- ( ph -> A e. RR ) $.
    ppmbuildalg.4 $e |- ( ph -> B e. RR ) $.
    ppmbuildalg.5 $e |- ( ph -> 0 < A ) $.
    ppmbuildalg.6 $e |- ( ph -> 0 <_ B ) $.
    ppmbuildalg.7 $e |- ( ph -> S e. RR ) $.
    ppmbuildalg.8 $e |- ( ph -> 0 < S ) $.
    ppmbuildalg.9 $e |- ( ph -> ( S ^ 2 ) = ( F D G ) ) $.
    ppmbuildalg.10 $e |- ( ph -> ( A - ( B x. ( sqrt ` ( X D Y ) ) ) ) = S ) $.
    ppmbuildalg.11 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x.
      B ) ) x. ( sqrt ` ( X D Y ) ) ) ) = 1 ) $.
    ppmbuildalg.12 $e |- ( ph -> C = ( A / ( sqrt ` ( 9 - ( ( ( 1st ` Y ) x. (
      1st ` Y ) ) + ( ( 2nd ` Y ) x. ( 2nd ` Y ) ) ) ) ) ) ) $.
    ppmbuildalg.13 $e |- ( ph -> E = ( B / ( sqrt ` ( 9 - ( ( ( 1st ` X ) x. (
      1st ` X ) ) + ( ( 2nd ` X ) x. ( 2nd ` X ) ) ) ) ) ) ) $.
    ppmbuildalg.14 $e |- ( ph -> W = ( C - E ) ) $.
    ppmbuildalg.15 $e |- ( ph -> L = ( ( C x. ( 1st ` Y ) ) - ( E x. ( 1st ` X
      ) ) ) ) $.
    ppmbuildalg.16 $e |- ( ph -> M = ( ( C x. ( 2nd ` Y ) ) - ( E x. ( 2nd ` X
      ) ) ) ) $.
    $( Use the Lorentz norm equation and the disk pairings to establish the
      projection identity and the nonvanishing denominator. $)
    ppmbuildalg $p |- ( ph -> E. z e. P ( Y e. ( X I z ) /\ ( Y D z ) = ( F D G
      ) ) ) $=
      wph vz vv vu vt cA cB cC cD cP cS vi vj vk cE cF cG cI cL cM cW cX cY cL
        cW cdiv co cM cW cdiv co cop vs ppmbuildalg.p ppmbuildalg.d
        ppmbuildalg.i ppmbuildalg.1 ppmbuildalg.2 ppmbuildalg.3 ppmbuildalg.4
        ppmbuildalg.5 ppmbuildalg.6 ppmbuildalg.7 ppmbuildalg.8 ppmbuildalg.9
        ppmbuildalg.10 ppmbuildalg.12 ppmbuildalg.13 ppmbuildalg.14
        ppmbuildalg.15 ppmbuildalg.16 wph cA cB cC cX cY cD co csqrt cfv cX
        c2nd cfv cE c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv
        cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co
        cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cL cM cY
        c2nd cfv cW cX c1st cfv cY c1st cfv ppmbuildalg.3 ppmbuildalg.4 wph vv
        vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d ppmbuildalg.1
        ppmbuildalg.2 ppliftmre wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1
        pplifthre wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthre wph vu
        vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk1red wph vu vv cX cP
        ppmbuildalg.p ppmbuildalg.1 ppdisk2red wph vu vv cY cP ppmbuildalg.p
        ppmbuildalg.2 ppdisk1red wph vu vv cY cP ppmbuildalg.p ppmbuildalg.2
        ppdisk2red wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifthpos wph
        vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthpos ppmbuildalg.11 wph
        c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
        caddc co cmin co csqrt cfv c2 cexp co c9 cX c1st cfv cX c1st cfv cmul
        co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co wph vv vu cX cP
        ppmbuildalg.p ppmbuildalg.1 pplifths eqcomd wph c9 cY c1st cfv cY c1st
        cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv
        c2 cexp co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
        cmul co caddc co cmin co wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2
        pplifths eqcomd wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d
        ppmbuildalg.1 ppmbuildalg.2 ppliftpair ppmbuildalg.12 ppmbuildalg.13
        ppmbuildalg.14 ppmbuildalg.15 ppmbuildalg.16 ppjcre wph cA cB cC cX cY
        cD co csqrt cfv cX c2nd cfv cE c9 cX c1st cfv cX c1st cfv cmul co cX
        c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv
        cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co
        csqrt cfv cL cM cY c2nd cfv cW cX c1st cfv cY c1st cfv ppmbuildalg.3
        ppmbuildalg.4 wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d
        ppmbuildalg.1 ppmbuildalg.2 ppliftmre wph vv vu cX cP ppmbuildalg.p
        ppmbuildalg.1 pplifthre wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2
        pplifthre wph vu vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk1red wph vu
        vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk2red wph vu vv cY cP
        ppmbuildalg.p ppmbuildalg.2 ppdisk1red wph vu vv cY cP ppmbuildalg.p
        ppmbuildalg.2 ppdisk2red wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1
        pplifthpos wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthpos
        ppmbuildalg.11 wph c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX
        c2nd cfv cmul co caddc co cmin co csqrt cfv c2 cexp co c9 cX c1st cfv
        cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co
        wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifths eqcomd wph c9 cY
        c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
        cmin co csqrt cfv c2 cexp co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
        cfv cY c2nd cfv cmul co caddc co cmin co wph vv vu cY cP ppmbuildalg.p
        ppmbuildalg.2 pplifths eqcomd wph vv vu cX cY cD cP vi vj ppmbuildalg.p
        ppmbuildalg.d ppmbuildalg.1 ppmbuildalg.2 ppliftpair ppmbuildalg.12
        ppmbuildalg.13 ppmbuildalg.14 ppmbuildalg.15 ppmbuildalg.16 ppjere wph
        cA cB cC cX cY cD co csqrt cfv cX c2nd cfv cE c9 cX c1st cfv cX c1st
        cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv
        c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
        caddc co cmin co csqrt cfv cL cM cY c2nd cfv cW cX c1st cfv cY c1st cfv
        ppmbuildalg.3 ppmbuildalg.4 wph vv vu cX cY cD cP vi vj ppmbuildalg.p
        ppmbuildalg.d ppmbuildalg.1 ppmbuildalg.2 ppliftmre wph vv vu cX cP
        ppmbuildalg.p ppmbuildalg.1 pplifthre wph vv vu cY cP ppmbuildalg.p
        ppmbuildalg.2 pplifthre wph vu vv cX cP ppmbuildalg.p ppmbuildalg.1
        ppdisk1red wph vu vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk2red wph
        vu vv cY cP ppmbuildalg.p ppmbuildalg.2 ppdisk1red wph vu vv cY cP
        ppmbuildalg.p ppmbuildalg.2 ppdisk2red wph vv vu cX cP ppmbuildalg.p
        ppmbuildalg.1 pplifthpos wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2
        pplifthpos ppmbuildalg.11 wph c9 cX c1st cfv cX c1st cfv cmul co cX
        c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv c2 cexp co c9
        cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc
        co cmin co wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifths eqcomd
        wph c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
        caddc co cmin co csqrt cfv c2 cexp co c9 cY c1st cfv cY c1st cfv cmul
        co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co wph vv vu cY cP
        ppmbuildalg.p ppmbuildalg.2 pplifths eqcomd wph vv vu cX cY cD cP vi vj
        ppmbuildalg.p ppmbuildalg.d ppmbuildalg.1 ppmbuildalg.2 ppliftpair
        ppmbuildalg.12 ppmbuildalg.13 ppmbuildalg.14 ppmbuildalg.15
        ppmbuildalg.16 ppjlre wph cA cB cC cX cY cD co csqrt cfv cX c2nd cfv cE
        c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
        caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
        cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cL cM cY c2nd cfv cW
        cX c1st cfv cY c1st cfv ppmbuildalg.3 ppmbuildalg.4 wph vv vu cX cY cD
        cP vi vj ppmbuildalg.p ppmbuildalg.d ppmbuildalg.1 ppmbuildalg.2
        ppliftmre wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifthre wph vv
        vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthre wph vu vv cX cP
        ppmbuildalg.p ppmbuildalg.1 ppdisk1red wph vu vv cX cP ppmbuildalg.p
        ppmbuildalg.1 ppdisk2red wph vu vv cY cP ppmbuildalg.p ppmbuildalg.2
        ppdisk1red wph vu vv cY cP ppmbuildalg.p ppmbuildalg.2 ppdisk2red wph
        vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifthpos wph vv vu cY cP
        ppmbuildalg.p ppmbuildalg.2 pplifthpos ppmbuildalg.11 wph c9 cX c1st
        cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin
        co csqrt cfv c2 cexp co c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv
        cX c2nd cfv cmul co caddc co cmin co wph vv vu cX cP ppmbuildalg.p
        ppmbuildalg.1 pplifths eqcomd wph c9 cY c1st cfv cY c1st cfv cmul co cY
        c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv c2 cexp co c9
        cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc
        co cmin co wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifths eqcomd
        wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d ppmbuildalg.1
        ppmbuildalg.2 ppliftpair ppmbuildalg.12 ppmbuildalg.13 ppmbuildalg.14
        ppmbuildalg.15 ppmbuildalg.16 ppjmre wph cA cB cC cX cY cD co csqrt cfv
        cX c2nd cfv cE c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd
        cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv cmul
        co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cL cM cY
        c2nd cfv cW cX c1st cfv cY c1st cfv ppmbuildalg.3 ppmbuildalg.4 wph vv
        vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d ppmbuildalg.1
        ppmbuildalg.2 ppliftmre wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1
        pplifthre wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthre wph vu
        vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk1red wph vu vv cX cP
        ppmbuildalg.p ppmbuildalg.1 ppdisk2red wph vu vv cY cP ppmbuildalg.p
        ppmbuildalg.2 ppdisk1red wph vu vv cY cP ppmbuildalg.p ppmbuildalg.2
        ppdisk2red wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifthpos wph
        vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthpos ppmbuildalg.11 wph
        c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
        caddc co cmin co csqrt cfv c2 cexp co c9 cX c1st cfv cX c1st cfv cmul
        co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co wph vv vu cX cP
        ppmbuildalg.p ppmbuildalg.1 pplifths eqcomd wph c9 cY c1st cfv cY c1st
        cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv
        c2 cexp co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
        cmul co caddc co cmin co wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2
        pplifths eqcomd wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d
        ppmbuildalg.1 ppmbuildalg.2 ppliftpair ppmbuildalg.12 ppmbuildalg.13
        ppmbuildalg.14 ppmbuildalg.15 ppmbuildalg.16 ppjwre wph cA cB cC cX cY
        cD co csqrt cfv cX c2nd cfv cE c9 cX c1st cfv cX c1st cfv cmul co cX
        c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv
        cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co
        csqrt cfv cL cM cY c2nd cfv cW cX c1st cfv cY c1st cfv ppmbuildalg.3
        ppmbuildalg.4 wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d
        ppmbuildalg.1 ppmbuildalg.2 ppliftmre wph vv vu cX cP ppmbuildalg.p
        ppmbuildalg.1 pplifthre wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2
        pplifthre wph vu vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk1red wph vu
        vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk2red wph vu vv cY cP
        ppmbuildalg.p ppmbuildalg.2 ppdisk1red wph vu vv cY cP ppmbuildalg.p
        ppmbuildalg.2 ppdisk2red wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1
        pplifthpos wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthpos
        ppmbuildalg.11 wph c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX
        c2nd cfv cmul co caddc co cmin co csqrt cfv c2 cexp co c9 cX c1st cfv
        cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co
        wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifths eqcomd wph c9 cY
        c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co
        cmin co csqrt cfv c2 cexp co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
        cfv cY c2nd cfv cmul co caddc co cmin co wph vv vu cY cP ppmbuildalg.p
        ppmbuildalg.2 pplifths eqcomd wph vv vu cX cY cD cP vi vj ppmbuildalg.p
        ppmbuildalg.d ppmbuildalg.1 ppmbuildalg.2 ppliftpair ppmbuildalg.12
        ppmbuildalg.13 ppmbuildalg.14 ppmbuildalg.15 ppmbuildalg.16 ppjwnz wph
        cL cW cdiv co cM cW cdiv co cop eqidd wph cA cB cC cX cY cD co csqrt
        cfv cX c2nd cfv cE c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX
        c2nd cfv cmul co caddc co cmin co csqrt cfv c9 cY c1st cfv cY c1st cfv
        cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cL
        cM cY c2nd cfv cW cX c1st cfv cY c1st cfv ppmbuildalg.3 ppmbuildalg.4
        wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d ppmbuildalg.1
        ppmbuildalg.2 ppliftmre wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1
        pplifthre wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthre wph vu
        vv cX cP ppmbuildalg.p ppmbuildalg.1 ppdisk1red wph vu vv cX cP
        ppmbuildalg.p ppmbuildalg.1 ppdisk2red wph vu vv cY cP ppmbuildalg.p
        ppmbuildalg.2 ppdisk1red wph vu vv cY cP ppmbuildalg.p ppmbuildalg.2
        ppdisk2red wph vv vu cX cP ppmbuildalg.p ppmbuildalg.1 pplifthpos wph
        vv vu cY cP ppmbuildalg.p ppmbuildalg.2 pplifthpos ppmbuildalg.11 wph
        c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
        caddc co cmin co csqrt cfv c2 cexp co c9 cX c1st cfv cX c1st cfv cmul
        co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co wph vv vu cX cP
        ppmbuildalg.p ppmbuildalg.1 pplifths eqcomd wph c9 cY c1st cfv cY c1st
        cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv
        c2 cexp co c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv
        cmul co caddc co cmin co wph vv vu cY cP ppmbuildalg.p ppmbuildalg.2
        pplifths eqcomd wph vv vu cX cY cD cP vi vj ppmbuildalg.p ppmbuildalg.d
        ppmbuildalg.1 ppmbuildalg.2 ppliftpair ppmbuildalg.12 ppmbuildalg.13
        ppmbuildalg.14 ppmbuildalg.15 ppmbuildalg.16 ppjproj ppmbuildproj $.
  $}

  ${
    $d Y i j k s t $.
    $d X i j k s t $.
    $d P i j k s t $.
    $d B i j k s t $.
    $d A i j k s t $.
    $d Y u v $.
    $d i j ph $.
    $d X u v $.
    $d B u v $.
    $d A u v $.
    $d Y z $.
    $d X z $.
    $d P z $.
    $d I z $.
    $d G z $.
    $d F z $.
    $d D z $.
    $d B z $.
    $d A z $.
    ppmbuildray.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 )
      + ( v ^ 2 ) ) < 9 ) } $.
    ppmbuildray.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x.
      ( 1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
      1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
      ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
      ) $.
    ppmbuildray.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
      RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
      ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
      2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppmbuildray.1 $e |- ( ph -> X e. P ) $.
    ppmbuildray.2 $e |- ( ph -> Y e. P ) $.
    ppmbuildray.3 $e |- ( ph -> A e. RR ) $.
    ppmbuildray.4 $e |- ( ph -> B e. RR ) $.
    ppmbuildray.5 $e |- ( ph -> 0 < A ) $.
    ppmbuildray.6 $e |- ( ph -> 0 <_ B ) $.
    ppmbuildray.7 $e |- ( ph -> S e. RR ) $.
    ppmbuildray.8 $e |- ( ph -> 0 < S ) $.
    ppmbuildray.9 $e |- ( ph -> ( S ^ 2 ) = ( F D G ) ) $.
    ppmbuildray.10 $e |- ( ph -> ( A - ( B x. ( sqrt ` ( X D Y ) ) ) ) = S ) $.
    ppmbuildray.11 $e |- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( ( 2 x. ( A x.
      B ) ) x. ( sqrt ` ( X D Y ) ) ) ) = 1 ) $.
    $( Instantiate the projective coefficients and the two coordinate
      numerators of the new point on the ray. $)
    ppmbuildray $p |- ( ph -> E. z e. P ( Y e. ( X I z ) /\ ( Y D z ) = ( F D G
      ) ) ) $=
      wph vz vv vu vt cA cB cA c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv
        cY c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co cD cP cS vi vj
        vk cB c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul
        co caddc co cmin co csqrt cfv cdiv co cF cG cI cA c9 cY c1st cfv cY
        c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt
        cfv cdiv co cY c1st cfv cmul co cB c9 cX c1st cfv cX c1st cfv cmul co
        cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co cX
        c1st cfv cmul co cmin co cA c9 cY c1st cfv cY c1st cfv cmul co cY c2nd
        cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co cY c2nd cfv
        cmul co cB c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv
        cmul co caddc co cmin co csqrt cfv cdiv co cX c2nd cfv cmul co cmin co
        cA c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co
        caddc co cmin co csqrt cfv cdiv co cB c9 cX c1st cfv cX c1st cfv cmul
        co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co
        cmin co cX cY vs ppmbuildray.p ppmbuildray.d ppmbuildray.i
        ppmbuildray.1 ppmbuildray.2 ppmbuildray.3 ppmbuildray.4 ppmbuildray.5
        ppmbuildray.6 ppmbuildray.7 ppmbuildray.8 ppmbuildray.9 ppmbuildray.10
        ppmbuildray.11 wph cA c9 cY c1st cfv cY c1st cfv cmul co cY c2nd cfv cY
        c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co eqidd wph cB c9 cX
        c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co
        cmin co csqrt cfv cdiv co eqidd wph cA c9 cY c1st cfv cY c1st cfv cmul
        co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co
        cB c9 cX c1st cfv cX c1st cfv cmul co cX c2nd cfv cX c2nd cfv cmul co
        caddc co cmin co csqrt cfv cdiv co cmin co eqidd wph cA c9 cY c1st cfv
        cY c1st cfv cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co
        csqrt cfv cdiv co cY c1st cfv cmul co cB c9 cX c1st cfv cX c1st cfv
        cmul co cX c2nd cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv
        co cX c1st cfv cmul co cmin co eqidd wph cA c9 cY c1st cfv cY c1st cfv
        cmul co cY c2nd cfv cY c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv
        co cY c2nd cfv cmul co cB c9 cX c1st cfv cX c1st cfv cmul co cX c2nd
        cfv cX c2nd cfv cmul co caddc co cmin co csqrt cfv cdiv co cX c2nd cfv
        cmul co cmin co eqidd ppmbuildalg $.
  $}

  ${
    $d Y i j k s t $.
    $d X i j k s t $.
    $d P i j k s t $.
    $d G i j k s t $.
    $d F i j k s t $.
    $d D i j k s t $.
    $d Y u v $.
    $d i j ph $.
    $d X u v $.
    $d G u v $.
    $d F u v $.
    $d D u v $.
    $d Y z $.
    $d X z $.
    $d P z $.
    $d I z $.
    $d G z $.
    $d F z $.
    $d D z $.
    ppbuild.p $e |- P = { <. u , v >. | ( u e. RR /\ v e. RR /\ ( ( u ^ 2 ) + (
      v ^ 2 ) ) < 9 ) } $.
    ppbuild.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
      1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
      1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
      ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
      ) $.
    ppbuild.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
      x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
      ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppbuild.1 $e |- ( ph -> X e. P ) $.
    ppbuild.2 $e |- ( ph -> Y e. P ) $.
    ppbuild.3 $e |- ( ph -> F e. P ) $.
    ppbuild.4 $e |- ( ph -> G e. P ) $.
    ppbuild.5 $e |- ( ph -> X =/= Y ) $.
    $( Segment construction on a nondegenerate ray in the open disk. The copied
      segment may have coinciding endpoints. $)
    ppbuild $p |- ( ph -> E. z e. P ( Y e. ( X I z ) /\ ( Y D z ) = ( F D G ) )
      ) $=
      wph vz vv vu vt cF cG cD co csqrt cfv cX cY cD co csqrt cfv cF cG cD co
        c1 cmin co cX cY cD co c1 cmin co cdiv co csqrt cfv cmul co caddc co cF
        cG cD co c1 cmin co cX cY cD co c1 cmin co cdiv co csqrt cfv cD cP cF
        cG cD co csqrt cfv vi vj vk cF cG cI cX cY vs ppbuild.p ppbuild.d
        ppbuild.i ppbuild.1 ppbuild.2 wph cX cY cD co cF cG cD co wph vv vu cX
        cY cD cP vi vj ppbuild.p ppbuild.d ppbuild.1 ppbuild.2 ppdiskdre wph vv
        vu cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppdiskdre
        wph vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d ppbuild.1 ppbuild.2
        ppbuild.5 ppdiskdgt wph vv vu cF cG cD cP vi vj ppbuild.p ppbuild.d
        ppbuild.3 ppbuild.4 ppdiskdge ppxdacl wph cX cY cD co cF cG cD co wph
        vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d ppbuild.1 ppbuild.2
        ppdiskdre wph vv vu cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3
        ppbuild.4 ppdiskdre wph vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d
        ppbuild.1 ppbuild.2 ppbuild.5 ppdiskdgt wph vv vu cF cG cD cP vi vj
        ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppdiskdge ppxdtcl wph cX cY cD
        co cF cG cD co wph vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d
        ppbuild.1 ppbuild.2 ppdiskdre wph vv vu cF cG cD cP vi vj ppbuild.p
        ppbuild.d ppbuild.3 ppbuild.4 ppdiskdre wph vv vu cX cY cD cP vi vj
        ppbuild.p ppbuild.d ppbuild.1 ppbuild.2 ppbuild.5 ppdiskdgt wph vv vu
        cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppdiskdge
        ppxdapos wph cX cY cD co cF cG cD co wph vv vu cX cY cD cP vi vj
        ppbuild.p ppbuild.d ppbuild.1 ppbuild.2 ppdiskdre wph vv vu cF cG cD cP
        vi vj ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppdiskdre wph vv vu cX cY
        cD cP vi vj ppbuild.p ppbuild.d ppbuild.1 ppbuild.2 ppbuild.5 ppdiskdgt
        wph vv vu cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3 ppbuild.4
        ppdiskdge ppxdtge wph vv vu cF cG cD cP vi vj ppbuild.p ppbuild.d
        ppbuild.3 ppbuild.4 ppliftmre wph cc0 c1 cF cG cD co csqrt cfv cc0 cr
        wcel wph 0re a1i c1 cr wcel wph 1re a1i wph vv vu cF cG cD cP vi vj
        ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppliftmre cc0 c1 clt wbr wph
        0lt1 a1i wph vv vu cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3
        ppbuild.4 ppliftmge ltletrd wph vv vu cF cG cD cP vi vj ppbuild.p
        ppbuild.d ppbuild.3 ppbuild.4 ppliftms wph cX cY cD co cF cG cD co wph
        vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d ppbuild.1 ppbuild.2
        ppdiskdre wph vv vu cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3
        ppbuild.4 ppdiskdre wph vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d
        ppbuild.1 ppbuild.2 ppbuild.5 ppdiskdgt wph vv vu cF cG cD cP vi vj
        ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppdiskdge ppxdpair wph cX cY cD
        co cF cG cD co wph vv vu cX cY cD cP vi vj ppbuild.p ppbuild.d
        ppbuild.1 ppbuild.2 ppdiskdre wph vv vu cF cG cD cP vi vj ppbuild.p
        ppbuild.d ppbuild.3 ppbuild.4 ppdiskdre wph vv vu cX cY cD cP vi vj
        ppbuild.p ppbuild.d ppbuild.1 ppbuild.2 ppbuild.5 ppdiskdgt wph vv vu
        cF cG cD cP vi vj ppbuild.p ppbuild.d ppbuild.3 ppbuild.4 ppdiskdge
        ppxdnorm ppmbuildray $.
  $}

  ${
    $d P a b i j k s t y $.
    $d a b q r x $.
    $d D i j k s t $.
    $d a b i j k s t x $.
    $d P a b y z $.
    $d D q r $.
    $d a b q r y $.
    $d I z $.
    $d D z $.
    $d a b x z $.
    ppma4ext.p $e |- P = { <. r , q >. | ( r e. RR /\ q e. RR /\ ( ( r ^ 2 ) +
      ( q ^ 2 ) ) < 9 ) } $.
    ppma4ext.d $e |- D = ( i e. P , j e. P |-> ( ( ( 9 - ( ( ( 1st ` i ) x. (
      1st ` j ) ) + ( ( 2nd ` i ) x. ( 2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( (
      1st ` i ) x. ( 1st ` i ) ) + ( ( 2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 -
      ( ( ( 1st ` j ) x. ( 1st ` j ) ) + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) )
      ) $.
    ppma4ext.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
      x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
      ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    $( Construct a segment of prescribed congruence class on every
      nondegenerate directed line in the disk. $)
    ppma4ext $p |- A. x e. P A. y e. P A. a e. P A. b e. P ( x =/= y -> E. z e.
      P ( y e. ( x I z ) /\ ( y D z ) = ( a D b ) ) ) $=
      vx cv vy cv wne vy cv vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb
        cv cD co wceq wa vz cP wrex wi vb cP wral va cP wral vx vy cP vx cv cP
        wcel vy cv cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel vy
        cv vz cv cD co va cv vb cv cD co wceq wa vz cP wrex wi vb cP wral va cP
        vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa vx cv vy cv wne vy cv
        vx cv vz cv cI co wcel vy cv vz cv cD co va cv vb cv cD co wceq wa vz
        cP wrex wi vb cP vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv
        cP wcel wa vx cv vy cv wne vy cv vx cv vz cv cI co wcel vy cv vz cv cD
        co va cv vb cv cD co wceq wa vz cP wrex vx cv cP wcel vy cv cP wcel wa
        va cv cP wcel wa vb cv cP wcel wa vx cv vy cv wne wa vz vq vr vt cD cP
        vi vj vk va cv vb cv cI vx cv vy cv vs ppma4ext.p ppma4ext.d ppma4ext.i
        vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vx cv
        cP wcel vx cv vy cv wne vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa
        vx cv cP wcel vb cv cP wcel vx cv cP wcel vy cv cP wcel wa vx cv cP
        wcel va cv cP wcel vx cv cP wcel vy cv cP wcel simpl adantr adantr
        adantr vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa
        vy cv cP wcel vx cv vy cv wne vx cv cP wcel vy cv cP wcel wa va cv cP
        wcel wa vy cv cP wcel vb cv cP wcel vx cv cP wcel vy cv cP wcel wa vy
        cv cP wcel va cv cP wcel vx cv cP wcel vy cv cP wcel simpr adantr
        adantr adantr vx cv cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv cP
        wcel wa va cv cP wcel vx cv vy cv wne vx cv cP wcel vy cv cP wcel wa va
        cv cP wcel wa va cv cP wcel vb cv cP wcel vx cv cP wcel vy cv cP wcel
        wa va cv cP wcel simpr adantr adantr vx cv cP wcel vy cv cP wcel wa va
        cv cP wcel wa vb cv cP wcel wa vb cv cP wcel vx cv vy cv wne vx cv cP
        wcel vy cv cP wcel wa va cv cP wcel wa vb cv cP wcel simpr adantr vx cv
        cP wcel vy cv cP wcel wa va cv cP wcel wa vb cv cP wcel wa vx cv vy cv
        wne simpr ppbuild ex ralrimiva ralrimiva rgen2a $.
  $}
