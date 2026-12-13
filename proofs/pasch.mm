${
  ppaschw.1 $e |- ( ph -> A e. RR ) $.
  ppaschw.2 $e |- ( ph -> B e. RR ) $.
  ppaschw.3 $e |- ( ph -> 0 <_ A ) $.
  ppaschw.4 $e |- ( ph -> 0 <_ B ) $.
  ppaschw.5 $e |- ( ph -> ( A + B ) = 1 ) $.
$( An affine weight belongs to the unit interval. $)
  ppaschw $p |- ( ph -> B e. ( 0 [,] 1 ) ) $=
    wph cB cr wcel cc0 cB cle wbr cB c1 cle wbr w3a cB cc0 c1 cicc co wcel
      wph cB cr wcel cc0 cB cle wbr cB c1 cle wbr ppaschw.2 ppaschw.4 wph cB
      cA cB caddc co c1 cle wph cc0 cA cle wbr cB cA cB caddc co cle wbr
      ppaschw.3 wph cB cA ppaschw.2 ppaschw.1 addge02d mpbid ppaschw.5
      breqtrd 3jca cB elicc01 sylibr $.
$( Eliminate the complementary coefficient. $)
  ppaschsub $p |- ( ph -> A = ( 1 - B ) ) $=
    wph cA cB caddc co cB cmin co cA c1 cB cmin co wph cA cB wph cA ppaschw.1
      recnd wph cB ppaschw.2 recnd pncand wph cA cB caddc co c1 cB cmin
      ppaschw.5 oveq1d eqtr3d $.
$}

${
  ppaschunit.1 $e |- ( ph -> R e. ( 0 [,] 1 ) ) $.
$( Every unit-interval parameter gives two admissible affine weights. $)
  ppaschunit $p |- ( ph -> ( 0 <_ ( 1 - R ) /\ 0 <_ R /\ ( ( 1 - R ) + R ) =
    1 ) ) $=
    wph cc0 c1 cR cmin co cle wbr cc0 cR cle wbr c1 cR cmin co cR caddc co c1
      wceq wph cc0 c1 cR cmin co cle wbr cR c1 cle wbr wph cR cr wcel cc0 cR
      cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle
      wbr cR c1 cle wbr w3a ppaschunit.1 cR elicc01 sylib simp3d wph c1 cR
      wph 1red wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc
      co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschunit.1 cR
      elicc01 sylib simp1d subge0d mpbird wph cR cr wcel cc0 cR cle wbr cR c1
      cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle
      wbr w3a ppaschunit.1 cR elicc01 sylib simp2d wph c1 cR wph 1cnd wph cR
      wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel
      cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschunit.1 cR elicc01
      sylib simp1d recnd npcand 3jca $.
$}

${
  $d T p r $.
  $d N p r $.
  ppaschcoef.1 $e |- ( ph -> S e. RR ) $.
  ppaschcoef.2 $e |- ( ph -> T e. RR ) $.
  ppaschcoef.3 $e |- ( ph -> M e. RR ) $.
  ppaschcoef.4 $e |- ( ph -> N e. RR ) $.
  ppaschcoef.5 $e |- ( ph -> 0 <_ S ) $.
  ppaschcoef.6 $e |- ( ph -> 0 <_ T ) $.
  ppaschcoef.7 $e |- ( ph -> ( S + T ) = 1 ) $.
  ppaschcoef.8 $e |- ( ph -> 0 <_ M ) $.
  ppaschcoef.9 $e |- ( ph -> 0 <_ N ) $.
  ppaschcoef.10 $e |- ( ph -> ( M + N ) = 1 ) $.
$( Use the existing inner Pasch coefficients, including degenerate cases. $)
  ppaschcoef $p |- ( ph -> E. r e. ( 0 [,] 1 ) E. p e. ( 0 [,] 1 ) ( p = ( (
    1 - r ) x. ( 1 - T ) ) /\ r = ( ( 1 - p ) x. ( 1 - N ) ) /\ ( ( 1 - r )
    x. T ) = ( ( 1 - p ) x. N ) ) ) $=
    wph cT cc0 c1 cicc co wcel cN cc0 c1 cicc co wcel vp cv c1 vr cv cmin co
      c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co
      wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a
      vp cc0 c1 cicc co wrex vr cc0 c1 cicc co wrex wph cS cT ppaschcoef.1
      ppaschcoef.2 ppaschcoef.5 ppaschcoef.6 ppaschcoef.7 ppaschw wph cM cN
      ppaschcoef.3 ppaschcoef.4 ppaschcoef.8 ppaschcoef.9 ppaschcoef.10
      ppaschw cN cT vr vp axpaschlem syl2anc $.
$}

${
  ppaschcoord.1 $e |- ( ph -> X e. RR ) $.
  ppaschcoord.2 $e |- ( ph -> Y e. RR ) $.
  ppaschcoord.3 $e |- ( ph -> Z e. RR ) $.
  ppaschcoord.4 $e |- ( ph -> S e. RR ) $.
  ppaschcoord.5 $e |- ( ph -> T e. RR ) $.
  ppaschcoord.6 $e |- ( ph -> M e. RR ) $.
  ppaschcoord.7 $e |- ( ph -> N e. RR ) $.
  ppaschcoord.8 $e |- ( ph -> 0 <_ S ) $.
  ppaschcoord.9 $e |- ( ph -> 0 <_ T ) $.
  ppaschcoord.10 $e |- ( ph -> ( S + T ) = 1 ) $.
  ppaschcoord.11 $e |- ( ph -> 0 <_ M ) $.
  ppaschcoord.12 $e |- ( ph -> 0 <_ N ) $.
  ppaschcoord.13 $e |- ( ph -> ( M + N ) = 1 ) $.
  ppaschcoord.14 $e |- ( ph -> R e. ( 0 [,] 1 ) ) $.
  ppaschcoord.15 $e |- ( ph -> Q e. ( 0 [,] 1 ) ) $.
  ppaschcoord.16 $e |- ( ph -> U = ( ( S x. X ) + ( T x. Z ) ) ) $.
  ppaschcoord.17 $e |- ( ph -> V = ( ( M x. Y ) + ( N x. Z ) ) ) $.
  ppaschcoord.18 $e |- ( ph -> Q = ( ( 1 - R ) x. ( 1 - T ) ) ) $.
  ppaschcoord.19 $e |- ( ph -> R = ( ( 1 - Q ) x. ( 1 - N ) ) ) $.
  ppaschcoord.20 $e |- ( ph -> ( ( 1 - R ) x. T ) = ( ( 1 - Q ) x. N ) ) $.
$( The two affine expressions for the intersection agree in each coordinate. $)
  ppaschcoord $p |- ( ph -> ( ( ( 1 - R ) x. U ) + ( R x. Y ) ) = ( ( ( 1 - Q
    ) x. V ) + ( Q x. X ) ) ) $=
    wph cQ cX cmul co c1 cR cmin co cT cmul co cZ cmul co caddc co cR cY cmul
      co caddc co cR cY cmul co c1 cR cmin co cT cmul co cZ cmul co caddc co
      cQ cX cmul co caddc co c1 cR cmin co cU cmul co cR cY cmul co caddc co
      c1 cQ cmin co cV cmul co cQ cX cmul co caddc co wph cQ cX cmul co c1 cR
      cmin co cT cmul co cZ cmul co caddc co cR cY cmul co caddc co cQ cX
      cmul co cR cY cmul co caddc co c1 cR cmin co cT cmul co cZ cmul co
      caddc co cR cY cmul co cQ cX cmul co caddc co c1 cR cmin co cT cmul co
      cZ cmul co caddc co cR cY cmul co c1 cR cmin co cT cmul co cZ cmul co
      caddc co cQ cX cmul co caddc co wph cQ cX cmul co c1 cR cmin co cT cmul
      co cZ cmul co cR cY cmul co wph cQ cX wph cQ wph cQ cr wcel cc0 cQ cle
      wbr cQ c1 cle wbr wph cQ cc0 c1 cicc co wcel cQ cr wcel cc0 cQ cle wbr
      cQ c1 cle wbr w3a ppaschcoord.15 cQ elicc01 sylib simp1d recnd wph cX
      ppaschcoord.1 recnd mulcld wph c1 cR cmin co cT cmul co cZ wph c1 cR
      cmin co cT wph c1 cR cmin co wph c1 cR wph 1red wph cR cr wcel cc0 cR
      cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle
      wbr cR c1 cle wbr w3a ppaschcoord.14 cR elicc01 sylib simp1d resubcld
      recnd wph cT ppaschcoord.5 recnd mulcld wph cZ ppaschcoord.3 recnd
      mulcld wph cR cY wph cR wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph
      cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a
      ppaschcoord.14 cR elicc01 sylib simp1d recnd wph cY ppaschcoord.2 recnd
      mulcld add32d wph cQ cX cmul co cR cY cmul co caddc co cR cY cmul co cQ
      cX cmul co caddc co c1 cR cmin co cT cmul co cZ cmul co caddc wph cQ cX
      cmul co cR cY cmul co wph cQ cX wph cQ wph cQ cr wcel cc0 cQ cle wbr cQ
      c1 cle wbr wph cQ cc0 c1 cicc co wcel cQ cr wcel cc0 cQ cle wbr cQ c1
      cle wbr w3a ppaschcoord.15 cQ elicc01 sylib simp1d recnd wph cX
      ppaschcoord.1 recnd mulcld wph cR cY wph cR wph cR cr wcel cc0 cR cle
      wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr
      cR c1 cle wbr w3a ppaschcoord.14 cR elicc01 sylib simp1d recnd wph cY
      ppaschcoord.2 recnd mulcld addcomd oveq1d wph cR cY cmul co cQ cX cmul
      co c1 cR cmin co cT cmul co cZ cmul co wph cR cY wph cR wph cR cr wcel
      cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0
      cR cle wbr cR c1 cle wbr w3a ppaschcoord.14 cR elicc01 sylib simp1d
      recnd wph cY ppaschcoord.2 recnd mulcld wph cQ cX wph cQ wph cQ cr wcel
      cc0 cQ cle wbr cQ c1 cle wbr wph cQ cc0 c1 cicc co wcel cQ cr wcel cc0
      cQ cle wbr cQ c1 cle wbr w3a ppaschcoord.15 cQ elicc01 sylib simp1d
      recnd wph cX ppaschcoord.1 recnd mulcld wph c1 cR cmin co cT cmul co cZ
      wph c1 cR cmin co cT wph c1 cR cmin co wph c1 cR wph 1red wph cR cr
      wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel
      cc0 cR cle wbr cR c1 cle wbr w3a ppaschcoord.14 cR elicc01 sylib simp1d
      resubcld recnd wph cT ppaschcoord.5 recnd mulcld wph cZ ppaschcoord.3
      recnd mulcld add32d 3eqtrd wph c1 cR cmin co cU cmul co cQ cX cmul co
      c1 cR cmin co cT cmul co cZ cmul co caddc co cR cY cmul co caddc wph c1
      cR cmin co cU cmul co c1 cR cmin co cS cX cmul co cT cZ cmul co caddc
      co cmul co c1 cR cmin co cS cX cmul co cmul co c1 cR cmin co cT cZ cmul
      co cmul co caddc co cQ cX cmul co c1 cR cmin co cT cmul co cZ cmul co
      caddc co wph cU cS cX cmul co cT cZ cmul co caddc co c1 cR cmin co cmul
      ppaschcoord.16 oveq2d wph c1 cR cmin co cS cX cmul co cT cZ cmul co wph
      c1 cR cmin co wph c1 cR wph 1red wph cR cr wcel cc0 cR cle wbr cR c1
      cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle
      wbr w3a ppaschcoord.14 cR elicc01 sylib simp1d resubcld recnd wph cS cX
      wph cS ppaschcoord.4 recnd wph cX ppaschcoord.1 recnd mulcld wph cT cZ
      wph cT ppaschcoord.5 recnd wph cZ ppaschcoord.3 recnd mulcld adddid wph
      c1 cR cmin co cS cX cmul co cmul co cQ cX cmul co c1 cR cmin co cT cZ
      cmul co cmul co c1 cR cmin co cT cmul co cZ cmul co caddc wph c1 cR
      cmin co cS cmul co cX cmul co c1 cR cmin co cS cX cmul co cmul co cQ cX
      cmul co wph c1 cR cmin co cS cX wph c1 cR cmin co wph c1 cR wph 1red
      wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel
      cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschcoord.14 cR elicc01
      sylib simp1d resubcld recnd wph cS ppaschcoord.4 recnd wph cX
      ppaschcoord.1 recnd mulassd wph c1 cR cmin co cS cmul co cQ cX cmul wph
      c1 cR cmin co cS cmul co c1 cR cmin co c1 cT cmin co cmul co cQ wph cS
      c1 cT cmin co c1 cR cmin co cmul wph cS cT ppaschcoord.4 ppaschcoord.5
      ppaschcoord.8 ppaschcoord.9 ppaschcoord.10 ppaschsub oveq2d
      ppaschcoord.18 eqtr4d oveq1d eqtr3d wph c1 cR cmin co cT cmul co cZ
      cmul co c1 cR cmin co cT cZ cmul co cmul co wph c1 cR cmin co cT cZ wph
      c1 cR cmin co wph c1 cR wph 1red wph cR cr wcel cc0 cR cle wbr cR c1
      cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle
      wbr w3a ppaschcoord.14 cR elicc01 sylib simp1d resubcld recnd wph cT
      ppaschcoord.5 recnd wph cZ ppaschcoord.3 recnd mulassd eqcomd oveq12d
      3eqtrd oveq1d wph c1 cQ cmin co cV cmul co cR cY cmul co c1 cR cmin co
      cT cmul co cZ cmul co caddc co cQ cX cmul co caddc wph c1 cQ cmin co cV
      cmul co cR cY cmul co c1 cQ cmin co cN cmul co cZ cmul co caddc co cR
      cY cmul co c1 cR cmin co cT cmul co cZ cmul co caddc co wph c1 cQ cmin
      co cV cmul co c1 cQ cmin co cM cY cmul co cN cZ cmul co caddc co cmul
      co c1 cQ cmin co cM cY cmul co cmul co c1 cQ cmin co cN cZ cmul co cmul
      co caddc co cR cY cmul co c1 cQ cmin co cN cmul co cZ cmul co caddc co
      wph cV cM cY cmul co cN cZ cmul co caddc co c1 cQ cmin co cmul
      ppaschcoord.17 oveq2d wph c1 cQ cmin co cM cY cmul co cN cZ cmul co wph
      c1 cQ cmin co wph c1 cQ wph 1red wph cQ cr wcel cc0 cQ cle wbr cQ c1
      cle wbr wph cQ cc0 c1 cicc co wcel cQ cr wcel cc0 cQ cle wbr cQ c1 cle
      wbr w3a ppaschcoord.15 cQ elicc01 sylib simp1d resubcld recnd wph cM cY
      wph cM ppaschcoord.6 recnd wph cY ppaschcoord.2 recnd mulcld wph cN cZ
      wph cN ppaschcoord.7 recnd wph cZ ppaschcoord.3 recnd mulcld adddid wph
      c1 cQ cmin co cM cY cmul co cmul co cR cY cmul co c1 cQ cmin co cN cZ
      cmul co cmul co c1 cQ cmin co cN cmul co cZ cmul co caddc wph c1 cQ
      cmin co cM cmul co cY cmul co c1 cQ cmin co cM cY cmul co cmul co cR cY
      cmul co wph c1 cQ cmin co cM cY wph c1 cQ cmin co wph c1 cQ wph 1red
      wph cQ cr wcel cc0 cQ cle wbr cQ c1 cle wbr wph cQ cc0 c1 cicc co wcel
      cQ cr wcel cc0 cQ cle wbr cQ c1 cle wbr w3a ppaschcoord.15 cQ elicc01
      sylib simp1d resubcld recnd wph cM ppaschcoord.6 recnd wph cY
      ppaschcoord.2 recnd mulassd wph c1 cQ cmin co cM cmul co cR cY cmul wph
      c1 cQ cmin co cM cmul co c1 cQ cmin co c1 cN cmin co cmul co cR wph cM
      c1 cN cmin co c1 cQ cmin co cmul wph cM cN ppaschcoord.6 ppaschcoord.7
      ppaschcoord.11 ppaschcoord.12 ppaschcoord.13 ppaschsub oveq2d
      ppaschcoord.19 eqtr4d oveq1d eqtr3d wph c1 cQ cmin co cN cmul co cZ
      cmul co c1 cQ cmin co cN cZ cmul co cmul co wph c1 cQ cmin co cN cZ wph
      c1 cQ cmin co wph c1 cQ wph 1red wph cQ cr wcel cc0 cQ cle wbr cQ c1
      cle wbr wph cQ cc0 c1 cicc co wcel cQ cr wcel cc0 cQ cle wbr cQ c1 cle
      wbr w3a ppaschcoord.15 cQ elicc01 sylib simp1d resubcld recnd wph cN
      ppaschcoord.7 recnd wph cZ ppaschcoord.3 recnd mulassd eqcomd oveq12d
      3eqtrd wph c1 cR cmin co cT cmul co cZ cmul co c1 cQ cmin co cN cmul co
      cZ cmul co cR cY cmul co caddc wph c1 cR cmin co cT cmul co c1 cQ cmin
      co cN cmul co cZ cmul ppaschcoord.20 oveq1d oveq2d eqtr4d oveq1d
      3eqtr4d $.
$}
