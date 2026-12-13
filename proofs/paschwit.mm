${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j k s t U $.
  $d i j k s t V $.
  $d i j k s t Q $.
  $d i j k s t R $.
  $d x y X $.
  $d x y Y $.
  $d x y Z $.
  $d x y U $.
  $d x y V $.
  $d x y Q $.
  $d x y R $.
  $d i j ph $.
  $d a I $.
  $d a P $.
  $d a X $.
  $d a Y $.
  $d a U $.
  $d a V $.
  $d a R $.
  ppaschwit.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } $.
  ppaschwit.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
    ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppaschwit.1 $e |- ( ph -> X e. P ) $.
  ppaschwit.2 $e |- ( ph -> Y e. P ) $.
  ppaschwit.3 $e |- ( ph -> Z e. P ) $.
  ppaschwit.4 $e |- ( ph -> U e. P ) $.
  ppaschwit.5 $e |- ( ph -> V e. P ) $.
  ppaschwit.6 $e |- ( ph -> S e. RR ) $.
  ppaschwit.7 $e |- ( ph -> T e. RR ) $.
  ppaschwit.8 $e |- ( ph -> M e. RR ) $.
  ppaschwit.9 $e |- ( ph -> N e. RR ) $.
  ppaschwit.10 $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( (
    S x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` U ) /\ ( ( S x. (
    2nd ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` U ) ) ) ) $.
  ppaschwit.11 $e |- ( ph -> ( ( 0 <_ M /\ 0 <_ N /\ ( M + N ) = 1 ) /\ ( ( (
    M x. ( 1st ` Y ) ) + ( N x. ( 1st ` Z ) ) ) = ( 1st ` V ) /\ ( ( M x. (
    2nd ` Y ) ) + ( N x. ( 2nd ` Z ) ) ) = ( 2nd ` V ) ) ) ) $.
  ppaschwit.12 $e |- ( ph -> R e. ( 0 [,] 1 ) ) $.
  ppaschwit.13 $e |- ( ph -> Q e. ( 0 [,] 1 ) ) $.
  ppaschwit.14 $e |- ( ph -> ( Q = ( ( 1 - R ) x. ( 1 - T ) ) /\ R = ( ( 1 -
    Q ) x. ( 1 - N ) ) /\ ( ( 1 - R ) x. T ) = ( ( 1 - Q ) x. N ) ) ) $.
  ppaschwit.15 $e |- ( ph -> <. ( ( ( 1 - R ) x. ( 1st ` U ) ) + ( R x. ( 1st
    ` Y ) ) ) , ( ( ( 1 - R ) x. ( 2nd ` U ) ) + ( R x. ( 2nd ` Y ) ) ) >. e.
    P ) $.
$( Given an admissible convex combination, exhibit the inner Pasch witness. $)
  ppaschwit $p |- ( ph -> E. a e. P ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) $=
    wph c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1
      cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop cP
      wcel c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co
      c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop
      cU cY cI co wcel c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul
      co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co
      caddc co cop cV cX cI co wcel wa va cv cU cY cI co wcel va cv cV cX cI
      co wcel wa va cP wrex ppaschwit.15 wph c1 cR cmin co cU c1st cfv cmul
      co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR
      cY c2nd cfv cmul co caddc co cop cU cY cI co wcel c1 cR cmin co cU c1st
      cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv
      cmul co cR cY c2nd cfv cmul co caddc co cop cV cX cI co wcel wph vt cP
      c1 cR cmin co cR vi vj vk cI cU cY c1 cR cmin co cU c1st cfv cmul co cR
      cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY
      c2nd cfv cmul co caddc co cop vs ppaschwit.i ppaschwit.4 ppaschwit.2
      ppaschwit.15 cP cvv wcel wph vx vy cP ppaschwit.p ppdiskex a1i wph c1
      cR wph 1red wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1
      cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12
      cR elicc01 sylib simp1d resubcld wph cR cr wcel cc0 cR cle wbr cR c1
      cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle
      wbr w3a ppaschwit.12 cR elicc01 sylib simp1d wph cR ppaschwit.12
      ppaschunit wph c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co
      caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc
      co cop c1st cfv c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul
      co caddc co wph c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul
      co caddc co cr wcel c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv
      cmul co caddc co cr wcel c1 cR cmin co cU c1st cfv cmul co cR cY c1st
      cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv
      cmul co caddc co cop c1st cfv c1 cR cmin co cU c1st cfv cmul co cR cY
      c1st cfv cmul co caddc co wceq wph c1 cR cmin co cU c1st cfv cmul co cR
      cY c1st cfv cmul co wph c1 cR cmin co cU c1st cfv wph c1 cR wph 1red
      wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel
      cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01
      sylib simp1d resubcld wph vx vy cU cP ppaschwit.p ppaschwit.4
      ppdisk1red remulcld wph cR cY c1st cfv wph cR cr wcel cc0 cR cle wbr cR
      c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1
      cle wbr w3a ppaschwit.12 cR elicc01 sylib simp1d wph vx vy cY cP
      ppaschwit.p ppaschwit.2 ppdisk1red remulcld readdcld wph c1 cR cmin co
      cU c2nd cfv cmul co cR cY c2nd cfv cmul co wph c1 cR cmin co cU c2nd
      cfv wph c1 cR wph 1red wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph
      cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a
      ppaschwit.12 cR elicc01 sylib simp1d resubcld wph vx vy cU cP
      ppaschwit.p ppaschwit.4 ppdisk2red remulcld wph cR cY c2nd cfv wph cR
      cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr
      wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib
      simp1d wph vx vy cY cP ppaschwit.p ppaschwit.2 ppdisk2red remulcld
      readdcld c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc
      co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cr
      cr op1stg syl2anc eqcomd wph c1 cR cmin co cU c1st cfv cmul co cR cY
      c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd
      cfv cmul co caddc co cop c2nd cfv c1 cR cmin co cU c2nd cfv cmul co cR
      cY c2nd cfv cmul co caddc co wph c1 cR cmin co cU c1st cfv cmul co cR
      cY c1st cfv cmul co caddc co cr wcel c1 cR cmin co cU c2nd cfv cmul co
      cR cY c2nd cfv cmul co caddc co cr wcel c1 cR cmin co cU c1st cfv cmul
      co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR
      cY c2nd cfv cmul co caddc co cop c2nd cfv c1 cR cmin co cU c2nd cfv
      cmul co cR cY c2nd cfv cmul co caddc co wceq wph c1 cR cmin co cU c1st
      cfv cmul co cR cY c1st cfv cmul co wph c1 cR cmin co cU c1st cfv wph c1
      cR wph 1red wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1
      cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12
      cR elicc01 sylib simp1d resubcld wph vx vy cU cP ppaschwit.p
      ppaschwit.4 ppdisk1red remulcld wph cR cY c1st cfv wph cR cr wcel cc0
      cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR
      cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib simp1d wph vx
      vy cY cP ppaschwit.p ppaschwit.2 ppdisk1red remulcld readdcld wph c1 cR
      cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co wph c1 cR cmin co cU
      c2nd cfv wph c1 cR wph 1red wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr
      wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a
      ppaschwit.12 cR elicc01 sylib simp1d resubcld wph vx vy cU cP
      ppaschwit.p ppaschwit.4 ppdisk2red remulcld wph cR cY c2nd cfv wph cR
      cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr
      wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib
      simp1d wph vx vy cY cP ppaschwit.p ppaschwit.2 ppdisk2red remulcld
      readdcld c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc
      co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cr
      cr op2ndg syl2anc eqcomd ppaschintro wph vt cP c1 cQ cmin co cQ vi vj
      vk cI cV cX c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co
      caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc
      co cop vs ppaschwit.i ppaschwit.5 ppaschwit.1 ppaschwit.15 cP cvv wcel
      wph vx vy cP ppaschwit.p ppdiskex a1i wph c1 cQ wph 1red wph cQ cr wcel
      cc0 cQ cle wbr cQ c1 cle wbr wph cQ cc0 c1 cicc co wcel cQ cr wcel cc0
      cQ cle wbr cQ c1 cle wbr w3a ppaschwit.13 cQ elicc01 sylib simp1d
      resubcld wph cQ cr wcel cc0 cQ cle wbr cQ c1 cle wbr wph cQ cc0 c1 cicc
      co wcel cQ cr wcel cc0 cQ cle wbr cQ c1 cle wbr w3a ppaschwit.13 cQ
      elicc01 sylib simp1d wph cQ ppaschwit.13 ppaschunit wph c1 cR cmin co
      cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cQ cmin co cV
      c1st cfv cmul co cQ cX c1st cfv cmul co caddc co c1 cR cmin co cU c1st
      cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv
      cmul co cR cY c2nd cfv cmul co caddc co cop c1st cfv wph cQ cR cS cT cU
      c1st cfv cM cN cV c1st cfv cX c1st cfv cY c1st cfv cZ c1st cfv wph vx
      vy cX cP ppaschwit.p ppaschwit.1 ppdisk1red wph vx vy cY cP ppaschwit.p
      ppaschwit.2 ppdisk1red wph vx vy cZ cP ppaschwit.p ppaschwit.3
      ppdisk1red ppaschwit.6 ppaschwit.7 ppaschwit.8 ppaschwit.9 wph cc0 cS
      cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0 cT
      cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st
      cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd
      cfv cmul co caddc co cU c2nd cfv wceq wa ppaschwit.10 simpld simp1d wph
      cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr
      cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ
      c1st cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ
      c2nd cfv cmul co caddc co cU c2nd cfv wceq wa ppaschwit.10 simpld
      simp2d wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0
      cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv
      cmul co cT cZ c1st cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv
      cmul co cT cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa
      ppaschwit.10 simpld simp3d wph cc0 cM cle wbr cc0 cN cle wbr cM cN
      caddc co c1 wceq wph cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1
      wceq w3a cM cY c1st cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st
      cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd
      cfv wceq wa ppaschwit.11 simpld simp1d wph cc0 cM cle wbr cc0 cN cle
      wbr cM cN caddc co c1 wceq wph cc0 cM cle wbr cc0 cN cle wbr cM cN
      caddc co c1 wceq w3a cM cY c1st cfv cmul co cN cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa ppaschwit.11 simpld simp2d wph cc0 cM cle
      wbr cc0 cN cle wbr cM cN caddc co c1 wceq wph cc0 cM cle wbr cc0 cN cle
      wbr cM cN caddc co c1 wceq w3a cM cY c1st cfv cmul co cN cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa ppaschwit.11 simpld simp3d
      ppaschwit.12 ppaschwit.13 wph cS cX c1st cfv cmul co cT cZ c1st cfv
      cmul co caddc co cU c1st cfv wph cS cX c1st cfv cmul co cT cZ c1st cfv
      cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv
      cmul co caddc co cU c2nd cfv wceq wph cc0 cS cle wbr cc0 cT cle wbr cS
      cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa ppaschwit.10 simprd simpld eqcomd wph cM
      cY c1st cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st cfv wph cM
      cY c1st cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st cfv wceq cM
      cY c2nd cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq
      wph cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq w3a cM cY c1st
      cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st cfv wceq cM cY c2nd
      cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa
      ppaschwit.11 simprd simpld eqcomd wph cQ c1 cR cmin co c1 cT cmin co
      cmul co wceq cR c1 cQ cmin co c1 cN cmin co cmul co wceq c1 cR cmin co
      cT cmul co c1 cQ cmin co cN cmul co wceq ppaschwit.14 simp1d wph cQ c1
      cR cmin co c1 cT cmin co cmul co wceq cR c1 cQ cmin co c1 cN cmin co
      cmul co wceq c1 cR cmin co cT cmul co c1 cQ cmin co cN cmul co wceq
      ppaschwit.14 simp2d wph cQ c1 cR cmin co c1 cT cmin co cmul co wceq cR
      c1 cQ cmin co c1 cN cmin co cmul co wceq c1 cR cmin co cT cmul co c1 cQ
      cmin co cN cmul co wceq ppaschwit.14 simp3d ppaschcoord wph c1 cR cmin
      co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU
      c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop c1st cfv c1 cR
      cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co wph c1 cR
      cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co cr wcel c1
      cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cr wcel
      c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR
      cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop c1st
      cfv c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co
      wceq wph c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co wph
      c1 cR cmin co cU c1st cfv wph c1 cR wph 1red wph cR cr wcel cc0 cR cle
      wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr
      cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib simp1d resubcld wph vx
      vy cU cP ppaschwit.p ppaschwit.4 ppdisk1red remulcld wph cR cY c1st cfv
      wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel
      cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01
      sylib simp1d wph vx vy cY cP ppaschwit.p ppaschwit.2 ppdisk1red
      remulcld readdcld wph c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv
      cmul co wph c1 cR cmin co cU c2nd cfv wph c1 cR wph 1red wph cR cr wcel
      cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0
      cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib simp1d
      resubcld wph vx vy cU cP ppaschwit.p ppaschwit.4 ppdisk2red remulcld
      wph cR cY c2nd cfv wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR
      cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a
      ppaschwit.12 cR elicc01 sylib simp1d wph vx vy cY cP ppaschwit.p
      ppaschwit.2 ppdisk2red remulcld readdcld c1 cR cmin co cU c1st cfv cmul
      co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR
      cY c2nd cfv cmul co caddc co cr cr op1stg syl2anc eqcomd eqtr3d wph c1
      cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co c1 cQ
      cmin co cV c2nd cfv cmul co cQ cX c2nd cfv cmul co caddc co c1 cR cmin
      co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU
      c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop c2nd cfv wph cQ cR
      cS cT cU c2nd cfv cM cN cV c2nd cfv cX c2nd cfv cY c2nd cfv cZ c2nd cfv
      wph vx vy cX cP ppaschwit.p ppaschwit.1 ppdisk2red wph vx vy cY cP
      ppaschwit.p ppaschwit.2 ppdisk2red wph vx vy cZ cP ppaschwit.p
      ppaschwit.3 ppdisk2red ppaschwit.6 ppaschwit.7 ppaschwit.8 ppaschwit.9
      wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle
      wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT
      cZ c1st cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT
      cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa ppaschwit.10 simpld
      simp1d wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0
      cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv
      cmul co cT cZ c1st cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv
      cmul co cT cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa
      ppaschwit.10 simpld simp2d wph cc0 cS cle wbr cc0 cT cle wbr cS cT
      caddc co c1 wceq wph cc0 cS cle wbr cc0 cT cle wbr cS cT caddc co c1
      wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co caddc co cU c1st
      cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co caddc co cU c2nd
      cfv wceq wa ppaschwit.10 simpld simp3d wph cc0 cM cle wbr cc0 cN cle
      wbr cM cN caddc co c1 wceq wph cc0 cM cle wbr cc0 cN cle wbr cM cN
      caddc co c1 wceq w3a cM cY c1st cfv cmul co cN cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa ppaschwit.11 simpld simp1d wph cc0 cM cle
      wbr cc0 cN cle wbr cM cN caddc co c1 wceq wph cc0 cM cle wbr cc0 cN cle
      wbr cM cN caddc co c1 wceq w3a cM cY c1st cfv cmul co cN cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa ppaschwit.11 simpld simp2d wph cc0
      cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq wph cc0 cM cle wbr cc0
      cN cle wbr cM cN caddc co c1 wceq w3a cM cY c1st cfv cmul co cN cZ c1st
      cfv cmul co caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd
      cfv cmul co caddc co cV c2nd cfv wceq wa ppaschwit.11 simpld simp3d
      ppaschwit.12 ppaschwit.13 wph cS cX c2nd cfv cmul co cT cZ c2nd cfv
      cmul co caddc co cU c2nd cfv wph cS cX c1st cfv cmul co cT cZ c1st cfv
      cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv
      cmul co caddc co cU c2nd cfv wceq wph cc0 cS cle wbr cc0 cT cle wbr cS
      cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa ppaschwit.10 simprd simprd eqcomd wph cM
      cY c2nd cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd cfv wph cM
      cY c1st cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st cfv wceq cM
      cY c2nd cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq
      wph cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq w3a cM cY c1st
      cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st cfv wceq cM cY c2nd
      cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa
      ppaschwit.11 simprd simprd eqcomd wph cQ c1 cR cmin co c1 cT cmin co
      cmul co wceq cR c1 cQ cmin co c1 cN cmin co cmul co wceq c1 cR cmin co
      cT cmul co c1 cQ cmin co cN cmul co wceq ppaschwit.14 simp1d wph cQ c1
      cR cmin co c1 cT cmin co cmul co wceq cR c1 cQ cmin co c1 cN cmin co
      cmul co wceq c1 cR cmin co cT cmul co c1 cQ cmin co cN cmul co wceq
      ppaschwit.14 simp2d wph cQ c1 cR cmin co c1 cT cmin co cmul co wceq cR
      c1 cQ cmin co c1 cN cmin co cmul co wceq c1 cR cmin co cT cmul co c1 cQ
      cmin co cN cmul co wceq ppaschwit.14 simp3d ppaschcoord wph c1 cR cmin
      co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU
      c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop c2nd cfv c1 cR
      cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co wph c1 cR
      cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co cr wcel c1
      cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cr wcel
      c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR
      cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop c2nd
      cfv c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co
      wceq wph c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co wph
      c1 cR cmin co cU c1st cfv wph c1 cR wph 1red wph cR cr wcel cc0 cR cle
      wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr
      cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib simp1d resubcld wph vx
      vy cU cP ppaschwit.p ppaschwit.4 ppdisk1red remulcld wph cR cY c1st cfv
      wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel
      cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01
      sylib simp1d wph vx vy cY cP ppaschwit.p ppaschwit.2 ppdisk1red
      remulcld readdcld wph c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv
      cmul co wph c1 cR cmin co cU c2nd cfv wph c1 cR wph 1red wph cR cr wcel
      cc0 cR cle wbr cR c1 cle wbr wph cR cc0 c1 cicc co wcel cR cr wcel cc0
      cR cle wbr cR c1 cle wbr w3a ppaschwit.12 cR elicc01 sylib simp1d
      resubcld wph vx vy cU cP ppaschwit.p ppaschwit.4 ppdisk2red remulcld
      wph cR cY c2nd cfv wph cR cr wcel cc0 cR cle wbr cR c1 cle wbr wph cR
      cc0 c1 cicc co wcel cR cr wcel cc0 cR cle wbr cR c1 cle wbr w3a
      ppaschwit.12 cR elicc01 sylib simp1d wph vx vy cY cP ppaschwit.p
      ppaschwit.2 ppdisk2red remulcld readdcld c1 cR cmin co cU c1st cfv cmul
      co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR
      cY c2nd cfv cmul co caddc co cr cr op2ndg syl2anc eqcomd eqtr3d
      ppaschintro jca va cv cU cY cI co wcel va cv cV cX cI co wcel wa c1 cR
      cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin
      co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop cU cY cI co
      wcel c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co caddc co
      c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc co cop
      cV cX cI co wcel wa va c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv
      cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul
      co caddc co cop cP va cv c1 cR cmin co cU c1st cfv cmul co cR cY c1st
      cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv
      cmul co caddc co cop wceq va cv cU cY cI co wcel c1 cR cmin co cU c1st
      cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv
      cmul co cR cY c2nd cfv cmul co caddc co cop cU cY cI co wcel va cv cV
      cX cI co wcel c1 cR cmin co cU c1st cfv cmul co cR cY c1st cfv cmul co
      caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd cfv cmul co caddc
      co cop cV cX cI co wcel va cv c1 cR cmin co cU c1st cfv cmul co cR cY
      c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv cmul co cR cY c2nd
      cfv cmul co caddc co cop cU cY cI co eleq1 va cv c1 cR cmin co cU c1st
      cfv cmul co cR cY c1st cfv cmul co caddc co c1 cR cmin co cU c2nd cfv
      cmul co cR cY c2nd cfv cmul co caddc co cop cV cX cI co eleq1 anbi12d
      rspcev syl2anc $.
$}
