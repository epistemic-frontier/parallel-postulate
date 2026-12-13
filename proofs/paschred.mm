${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j k s t U $.
  $d i j k s t V $.
  $d x y X $.
  $d x y Y $.
  $d x y Z $.
  $d x y U $.
  $d x y V $.
  $d i j ph $.
  $d a I $.
  $d a P $.
  $d a X $.
  $d a Y $.
  $d a U $.
  $d a V $.
  $d r p X $.
  $d r p Y $.
  $d r p Z $.
  $d r p U $.
  $d r p V $.
  $d r p I $.
  $d r p P $.
  $d r p a $.
  $d r p ph $.
  $d r p i $.
  $d r p j $.
  $d r p k $.
  $d r p s $.
  $d r p t $.
  $d r p x $.
  $d r p y $.
  $d r p S $.
  $d r p T $.
  $d r p M $.
  $d r p N $.
  $d i j S $.
  $d i j T $.
  $d i j M $.
  $d i j N $.
  ppaschr.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppaschr.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppaschr.cvx $e |- ( ( ph /\ r e. ( 0 [,] 1 ) ) -> <. ( ( ( 1 - r ) x. ( 1st
    ` U ) ) + ( r x. ( 1st ` Y ) ) ) , ( ( ( 1 - r ) x. ( 2nd ` U ) ) + ( r
    x. ( 2nd ` Y ) ) ) >. e. P ) $.
  ppaschr.1 $e |- ( ph -> X e. P ) $.
  ppaschr.2 $e |- ( ph -> Y e. P ) $.
  ppaschr.3 $e |- ( ph -> Z e. P ) $.
  ppaschr.4 $e |- ( ph -> U e. P ) $.
  ppaschr.5 $e |- ( ph -> V e. P ) $.
  ppaschr.6 $e |- ( ph -> S e. RR ) $.
  ppaschr.7 $e |- ( ph -> T e. RR ) $.
  ppaschr.8 $e |- ( ph -> M e. RR ) $.
  ppaschr.9 $e |- ( ph -> N e. RR ) $.
  ppaschr.10 $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( ( S
    x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` U ) /\ ( ( S x. ( 2nd
    ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` U ) ) ) ) $.
  ppaschr.11 $e |- ( ph -> ( ( 0 <_ M /\ 0 <_ N /\ ( M + N ) = 1 ) /\ ( ( ( M
    x. ( 1st ` Y ) ) + ( N x. ( 1st ` Z ) ) ) = ( 1st ` V ) /\ ( ( M x. ( 2nd
    ` Y ) ) + ( N x. ( 2nd ` Z ) ) ) = ( 2nd ` V ) ) ) ) $.
$( Discharge both auxiliary coefficients using the Pasch coefficient lemma. $)
  ppaschr $p |- ( ph -> E. a e. P ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) $=
    wph vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin
      co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin
      co cN cmul co wceq w3a vp cc0 c1 cicc co wrex vr cc0 c1 cicc co wrex va
      cv cU cY cI co wcel va cv cV cX cI co wcel wa va cP wrex wph cS cT cM
      cN vr vp ppaschr.6 ppaschr.7 ppaschr.8 ppaschr.9 wph cc0 cS cle wbr cc0
      cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0 cT cle wbr cS
      cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv cmul co
      caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa ppaschr.10 simpld simp1d wph cc0 cS cle
      wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0 cT cle
      wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st cfv
      cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd cfv
      cmul co caddc co cU c2nd cfv wceq wa ppaschr.10 simpld simp2d wph cc0
      cS cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq wph cc0 cS cle wbr cc0
      cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ c1st
      cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ c2nd
      cfv cmul co caddc co cU c2nd cfv wceq wa ppaschr.10 simpld simp3d wph
      cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq wph cc0 cM cle wbr
      cc0 cN cle wbr cM cN caddc co c1 wceq w3a cM cY c1st cfv cmul co cN cZ
      c1st cfv cmul co caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN cZ
      c2nd cfv cmul co caddc co cV c2nd cfv wceq wa ppaschr.11 simpld simp1d
      wph cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq wph cc0 cM cle
      wbr cc0 cN cle wbr cM cN caddc co c1 wceq w3a cM cY c1st cfv cmul co cN
      cZ c1st cfv cmul co caddc co cV c1st cfv wceq cM cY c2nd cfv cmul co cN
      cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa ppaschr.11 simpld
      simp2d wph cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq wph cc0
      cM cle wbr cc0 cN cle wbr cM cN caddc co c1 wceq w3a cM cY c1st cfv
      cmul co cN cZ c1st cfv cmul co caddc co cV c1st cfv wceq cM cY c2nd cfv
      cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa ppaschr.11
      simpld simp3d ppaschcoef wph vp cv c1 vr cv cmin co c1 cT cmin co cmul
      co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin
      co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a va cv cU cY cI co
      wcel va cv cV cX cI co wcel wa va cP wrex vr vp cc0 c1 cicc co cc0 c1
      cicc co wph vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa wa
      vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin
      co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin
      co cN cmul co wceq w3a va cv cU cY cI co wcel va cv cV cX cI co wcel wa
      va cP wrex wph vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa
      wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv
      cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv
      cmin co cN cmul co wceq w3a wa vx vy vt cP vp cv vr cv cS cT cU vi vj
      vk cI cM cN cV cX cY cZ vs va ppaschr.p ppaschr.i wph cX cP wcel vr cv
      cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa vp cv c1 vr cv cmin co
      c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co
      wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a
      ppaschr.1 ad2antrr wph cY cP wcel vr cv cc0 c1 cicc co wcel vp cv cc0
      c1 cicc co wcel wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr
      cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul
      co c1 vp cv cmin co cN cmul co wceq w3a ppaschr.2 ad2antrr wph cZ cP
      wcel vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa vp cv c1 vr
      cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin
      co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN cmul co
      wceq w3a ppaschr.3 ad2antrr wph cU cP wcel vr cv cc0 c1 cicc co wcel vp
      cv cc0 c1 cicc co wcel wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co
      wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co
      cT cmul co c1 vp cv cmin co cN cmul co wceq w3a ppaschr.4 ad2antrr wph
      cV cP wcel vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa vp cv
      c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin co c1
      cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN
      cmul co wceq w3a ppaschr.5 ad2antrr wph cS cr wcel vr cv cc0 c1 cicc co
      wcel vp cv cc0 c1 cicc co wcel wa vp cv c1 vr cv cmin co c1 cT cmin co
      cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv
      cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a ppaschr.6
      ad2antrr wph cT cr wcel vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co
      wcel wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp
      cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp
      cv cmin co cN cmul co wceq w3a ppaschr.7 ad2antrr wph cM cr wcel vr cv
      cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa vp cv c1 vr cv cmin co
      c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co
      wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a
      ppaschr.8 ad2antrr wph cN cr wcel vr cv cc0 c1 cicc co wcel vp cv cc0
      c1 cicc co wcel wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr
      cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul
      co c1 vp cv cmin co cN cmul co wceq w3a ppaschr.9 ad2antrr wph cc0 cS
      cle wbr cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul
      co cT cZ c1st cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul
      co cT cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vr cv cc0 c1
      cicc co wcel vp cv cc0 c1 cicc co wcel wa vp cv c1 vr cv cmin co c1 cT
      cmin co cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co wceq
      c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a
      ppaschr.10 ad2antrr wph cc0 cM cle wbr cc0 cN cle wbr cM cN caddc co c1
      wceq w3a cM cY c1st cfv cmul co cN cZ c1st cfv cmul co caddc co cV c1st
      cfv wceq cM cY c2nd cfv cmul co cN cZ c2nd cfv cmul co caddc co cV c2nd
      cfv wceq wa wa vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa
      vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin
      co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin
      co cN cmul co wceq w3a ppaschr.11 ad2antrr wph vr cv cc0 c1 cicc co
      wcel vp cv cc0 c1 cicc co wcel vp cv c1 vr cv cmin co c1 cT cmin co
      cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv
      cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a simplrl wph vr
      cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel vp cv c1 vr cv cmin co
      c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co
      wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin co cN cmul co wceq w3a
      simplrr wph vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co wcel wa wa
      vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp cv cmin
      co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp cv cmin
      co cN cmul co wceq w3a simpr wph vr cv cc0 c1 cicc co wcel vp cv cc0 c1
      cicc co wcel wa wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr
      cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul
      co c1 vp cv cmin co cN cmul co wceq w3a wa wph vr cv cc0 c1 cicc co
      wcel c1 vr cv cmin co cU c1st cfv cmul co vr cv cY c1st cfv cmul co
      caddc co c1 vr cv cmin co cU c2nd cfv cmul co vr cv cY c2nd cfv cmul co
      caddc co cop cP wcel wph vr cv cc0 c1 cicc co wcel vp cv cc0 c1 cicc co
      wcel wa vp cv c1 vr cv cmin co c1 cT cmin co cmul co wceq vr cv c1 vp
      cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co cT cmul co c1 vp
      cv cmin co cN cmul co wceq w3a simpll wph vr cv cc0 c1 cicc co wcel vp
      cv cc0 c1 cicc co wcel vp cv c1 vr cv cmin co c1 cT cmin co cmul co
      wceq vr cv c1 vp cv cmin co c1 cN cmin co cmul co wceq c1 vr cv cmin co
      cT cmul co c1 vp cv cmin co cN cmul co wceq w3a simplrl ppaschr.cvx
      syl2anc ppaschwit ex rexlimdvva mpd $.
$}

${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j k s t U $.
  $d i j k s t V $.
  $d x y X $.
  $d x y Y $.
  $d x y Z $.
  $d x y U $.
  $d x y V $.
  $d i j ph $.
  $d a I $.
  $d a P $.
  $d a X $.
  $d a Y $.
  $d a U $.
  $d a V $.
  $d r p X $.
  $d r p Y $.
  $d r p Z $.
  $d r p U $.
  $d r p V $.
  $d r p I $.
  $d r p P $.
  $d r p a $.
  $d r p ph $.
  $d r p i $.
  $d r p j $.
  $d r p k $.
  $d r p s $.
  $d r p t $.
  $d r p x $.
  $d r p y $.
  $d r p S $.
  $d r p T $.
  $d r p m $.
  $d r p n $.
  $d m n X $.
  $d m n Y $.
  $d m n U $.
  $d m n V $.
  $d m n Z $.
  $d m n I $.
  $d m n P $.
  $d m n a $.
  $d m n i $.
  $d m n j $.
  $d m n k $.
  $d m n s $.
  $d m n t $.
  $d m n S $.
  $d m n T $.
  $d m n ph $.
  $d i j S $.
  $d i j T $.
  ppaschm.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppaschm.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppaschm.cvx $e |- ( ( ph /\ r e. ( 0 [,] 1 ) ) -> <. ( ( ( 1 - r ) x. ( 1st
    ` U ) ) + ( r x. ( 1st ` Y ) ) ) , ( ( ( 1 - r ) x. ( 2nd ` U ) ) + ( r
    x. ( 2nd ` Y ) ) ) >. e. P ) $.
  ppaschm.1 $e |- ( ph -> X e. P ) $.
  ppaschm.2 $e |- ( ph -> Y e. P ) $.
  ppaschm.3 $e |- ( ph -> Z e. P ) $.
  ppaschm.4 $e |- ( ph -> U e. P ) $.
  ppaschm.5 $e |- ( ph -> V e. P ) $.
  ppaschm.6 $e |- ( ph -> S e. RR ) $.
  ppaschm.7 $e |- ( ph -> T e. RR ) $.
  ppaschm.8 $e |- ( ph -> ( ( 0 <_ S /\ 0 <_ T /\ ( S + T ) = 1 ) /\ ( ( ( S
    x. ( 1st ` X ) ) + ( T x. ( 1st ` Z ) ) ) = ( 1st ` U ) /\ ( ( S x. ( 2nd
    ` X ) ) + ( T x. ( 2nd ` Z ) ) ) = ( 2nd ` U ) ) ) ) $.
  ppaschm.9 $e |- ( ph -> E. m e. RR E. n e. RR ( ( 0 <_ m /\ 0 <_ n /\ ( m +
    n ) = 1 ) /\ ( ( ( m x. ( 1st ` Y ) ) + ( n x. ( 1st ` Z ) ) ) = ( 1st `
    V ) /\ ( ( m x. ( 2nd ` Y ) ) + ( n x. ( 2nd ` Z ) ) ) = ( 2nd ` V ) ) )
    ) $.
$( Eliminate the two real weights for the second incidence. $)
  ppaschm $p |- ( ph -> E. a e. P ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) $=
    wph cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1 wceq w3a
      vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc co cV c1st
      cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co caddc co
      cV c2nd cfv wceq wa wa vn cr wrex vm cr wrex va cv cU cY cI co wcel va
      cv cV cX cI co wcel wa va cP wrex ppaschm.9 wph cc0 vm cv cle wbr cc0
      vn cv cle wbr vm cv vn cv caddc co c1 wceq w3a vm cv cY c1st cfv cmul
      co vn cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vm cv cY c2nd
      cfv cmul co vn cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa
      va cv cU cY cI co wcel va cv cV cX cI co wcel wa va cP wrex vm vn cr cr
      wph vm cv cr wcel vn cv cr wcel wa wa cc0 vm cv cle wbr cc0 vn cv cle
      wbr vm cv vn cv caddc co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ
      c1st cfv cmul co caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn
      cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa va cv cU cY cI
      co wcel va cv cV cX cI co wcel wa va cP wrex wph vm cv cr wcel vn cv cr
      wcel wa wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1
      wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc co
      cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa wa wa vx vy vt cP cS cT cU vi vj vk cI vm
      cv vn cv cV cX cY cZ vs vr va ppaschm.p ppaschm.i wph vm cv cr wcel vn
      cv cr wcel wa wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc
      co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa wa wa wph vr cv cc0 c1 cicc co
      wcel c1 vr cv cmin co cU c1st cfv cmul co vr cv cY c1st cfv cmul co
      caddc co c1 vr cv cmin co cU c2nd cfv cmul co vr cv cY c2nd cfv cmul co
      caddc co cop cP wcel wph vm cv cr wcel vn cv cr wcel wa cc0 vm cv cle
      wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1 wceq w3a vm cv cY c1st
      cfv cmul co vn cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vm cv
      cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq
      wa wa simpll ppaschm.cvx sylan wph cX cP wcel vm cv cr wcel vn cv cr
      wcel wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1
      wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc co
      cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa wa ppaschm.1 ad2antrr wph cY cP wcel vm cv
      cr wcel vn cv cr wcel wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn
      cv caddc co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ
      c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa ppaschm.2 ad2antrr wph
      cZ cP wcel vm cv cr wcel vn cv cr wcel wa cc0 vm cv cle wbr cc0 vn cv
      cle wbr vm cv vn cv caddc co c1 wceq w3a vm cv cY c1st cfv cmul co vn
      cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul
      co vn cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa ppaschm.3
      ad2antrr wph cU cP wcel vm cv cr wcel vn cv cr wcel wa cc0 vm cv cle
      wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1 wceq w3a vm cv cY c1st
      cfv cmul co vn cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vm cv
      cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq
      wa wa ppaschm.4 ad2antrr wph cV cP wcel vm cv cr wcel vn cv cr wcel wa
      cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1 wceq w3a vm
      cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc co cV c1st cfv
      wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co caddc co cV
      c2nd cfv wceq wa wa ppaschm.5 ad2antrr wph cS cr wcel vm cv cr wcel vn
      cv cr wcel wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co
      c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc
      co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa wa ppaschm.6 ad2antrr wph cT cr wcel vm cv
      cr wcel vn cv cr wcel wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn
      cv caddc co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ
      c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa ppaschm.7 ad2antrr wph
      vm cv cr wcel vn cv cr wcel cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv
      vn cv caddc co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ
      c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa simplrl wph vm cv cr
      wcel vn cv cr wcel cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv
      caddc co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul
      co caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd
      cfv cmul co caddc co cV c2nd cfv wceq wa wa simplrr wph cc0 cS cle wbr
      cc0 cT cle wbr cS cT caddc co c1 wceq w3a cS cX c1st cfv cmul co cT cZ
      c1st cfv cmul co caddc co cU c1st cfv wceq cS cX c2nd cfv cmul co cT cZ
      c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vm cv cr wcel vn cv cr
      wcel wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1
      wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc co
      cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa wa ppaschm.8 ad2antrr wph vm cv cr wcel vn
      cv cr wcel wa wa cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc
      co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa wa simpr ppaschr ex rexlimdvva mpd
      $.
$}

${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j k s t U $.
  $d i j k s t V $.
  $d x y X $.
  $d x y Y $.
  $d x y Z $.
  $d x y U $.
  $d x y V $.
  $d i j ph $.
  $d a I $.
  $d a P $.
  $d a X $.
  $d a Y $.
  $d a U $.
  $d a V $.
  $d r p X $.
  $d r p Y $.
  $d r p Z $.
  $d r p U $.
  $d r p V $.
  $d r p I $.
  $d r p P $.
  $d r p a $.
  $d r p ph $.
  $d r p i $.
  $d r p j $.
  $d r p k $.
  $d r p s $.
  $d r p t $.
  $d r p x $.
  $d r p y $.
  $d r p h $.
  $d r p l $.
  $d r p m $.
  $d r p n $.
  $d h l X $.
  $d h l Y $.
  $d h l U $.
  $d h l V $.
  $d h l Z $.
  $d h l I $.
  $d h l P $.
  $d h l a $.
  $d h l i $.
  $d h l j $.
  $d h l k $.
  $d h l s $.
  $d h l t $.
  $d h l m $.
  $d h l n $.
  $d h l ph $.
  $d m n X $.
  $d m n Y $.
  $d m n U $.
  $d m n V $.
  $d m n Z $.
  $d m n I $.
  $d m n P $.
  $d m n a $.
  $d m n i $.
  $d m n j $.
  $d m n k $.
  $d m n s $.
  $d m n t $.
  $d m n ph $.
  ppaschh.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppaschh.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppaschh.cvx $e |- ( ( ph /\ r e. ( 0 [,] 1 ) ) -> <. ( ( ( 1 - r ) x. ( 1st
    ` U ) ) + ( r x. ( 1st ` Y ) ) ) , ( ( ( 1 - r ) x. ( 2nd ` U ) ) + ( r
    x. ( 2nd ` Y ) ) ) >. e. P ) $.
  ppaschh.1 $e |- ( ph -> X e. P ) $.
  ppaschh.2 $e |- ( ph -> Y e. P ) $.
  ppaschh.3 $e |- ( ph -> Z e. P ) $.
  ppaschh.4 $e |- ( ph -> U e. P ) $.
  ppaschh.5 $e |- ( ph -> V e. P ) $.
  ppaschh.6 $e |- ( ph -> E. h e. RR E. l e. RR ( ( 0 <_ h /\ 0 <_ l /\ ( h +
    l ) = 1 ) /\ ( ( ( h x. ( 1st ` X ) ) + ( l x. ( 1st ` Z ) ) ) = ( 1st `
    U ) /\ ( ( h x. ( 2nd ` X ) ) + ( l x. ( 2nd ` Z ) ) ) = ( 2nd ` U ) ) )
    ) $.
  ppaschh.7 $e |- ( ph -> E. m e. RR E. n e. RR ( ( 0 <_ m /\ 0 <_ n /\ ( m +
    n ) = 1 ) /\ ( ( ( m x. ( 1st ` Y ) ) + ( n x. ( 1st ` Z ) ) ) = ( 1st `
    V ) /\ ( ( m x. ( 2nd ` Y ) ) + ( n x. ( 2nd ` Z ) ) ) = ( 2nd ` V ) ) )
    ) $.
$( Eliminate the two real weights for the first incidence. $)
  ppaschh $p |- ( ph -> E. a e. P ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) $=
    wph cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a
      vh cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st
      cfv wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co
      cU c2nd cfv wceq wa wa vl cr wrex vh cr wrex va cv cU cY cI co wcel va
      cv cV cX cI co wcel wa va cP wrex ppaschh.6 wph cc0 vh cv cle wbr cc0
      vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st cfv cmul
      co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh cv cX c2nd
      cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa
      va cv cU cY cI co wcel va cv cV cX cI co wcel wa va cP wrex vh vl cr cr
      wph vh cv cr wcel vl cv cr wcel wa wa cc0 vh cv cle wbr cc0 vl cv cle
      wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st cfv cmul co vl cv cZ
      c1st cfv cmul co caddc co cU c1st cfv wceq vh cv cX c2nd cfv cmul co vl
      cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa va cv cU cY cI
      co wcel va cv cV cX cI co wcel wa va cP wrex wph vh cv cr wcel vl cv cr
      wcel wa wa cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1
      wceq w3a vh cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul co caddc co
      cU c1st cfv wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa wa wa vx vy vt cP vh cv vl cv cU vi vj vk
      vm vn cI cV cX cY cZ vs vr va ppaschh.p ppaschh.i wph vh cv cr wcel vl
      cv cr wcel wa wa cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv caddc
      co c1 wceq w3a vh cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul co
      caddc co cU c1st cfv wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd cfv
      cmul co caddc co cU c2nd cfv wceq wa wa wa wph vr cv cc0 c1 cicc co
      wcel c1 vr cv cmin co cU c1st cfv cmul co vr cv cY c1st cfv cmul co
      caddc co c1 vr cv cmin co cU c2nd cfv cmul co vr cv cY c2nd cfv cmul co
      caddc co cop cP wcel wph vh cv cr wcel vl cv cr wcel wa cc0 vh cv cle
      wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st
      cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh cv
      cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq
      wa wa simpll ppaschh.cvx sylan wph cX cP wcel vh cv cr wcel vl cv cr
      wcel wa cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1
      wceq w3a vh cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul co caddc co
      cU c1st cfv wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa wa ppaschh.1 ad2antrr wph cY cP wcel vh cv
      cr wcel vl cv cr wcel wa cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl
      cv caddc co c1 wceq w3a vh cv cX c1st cfv cmul co vl cv cZ c1st cfv
      cmul co caddc co cU c1st cfv wceq vh cv cX c2nd cfv cmul co vl cv cZ
      c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa ppaschh.2 ad2antrr wph
      cZ cP wcel vh cv cr wcel vl cv cr wcel wa cc0 vh cv cle wbr cc0 vl cv
      cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st cfv cmul co vl
      cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh cv cX c2nd cfv cmul
      co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa ppaschh.3
      ad2antrr wph cU cP wcel vh cv cr wcel vl cv cr wcel wa cc0 vh cv cle
      wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st
      cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh cv
      cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq
      wa wa ppaschh.4 ad2antrr wph cV cP wcel vh cv cr wcel vl cv cr wcel wa
      cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh
      cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv
      wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU
      c2nd cfv wceq wa wa ppaschh.5 ad2antrr wph vh cv cr wcel vl cv cr wcel
      cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh
      cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv
      wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU
      c2nd cfv wceq wa wa simplrl wph vh cv cr wcel vl cv cr wcel cc0 vh cv
      cle wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX
      c1st cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh
      cv cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv
      wceq wa wa simplrr wph vh cv cr wcel vl cv cr wcel wa wa cc0 vh cv cle
      wbr cc0 vl cv cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st
      cfv cmul co vl cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh cv
      cX c2nd cfv cmul co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq
      wa wa simpr wph cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc
      co c1 wceq w3a vm cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa wa vn cr wrex vm cr wrex vh cv cr
      wcel vl cv cr wcel wa cc0 vh cv cle wbr cc0 vl cv cle wbr vh cv vl cv
      caddc co c1 wceq w3a vh cv cX c1st cfv cmul co vl cv cZ c1st cfv cmul
      co caddc co cU c1st cfv wceq vh cv cX c2nd cfv cmul co vl cv cZ c2nd
      cfv cmul co caddc co cU c2nd cfv wceq wa wa ppaschh.7 ad2antrr ppaschm
      ex rexlimdvva mpd $.
$}

${
  $d i j k s t P $.
  $d i j k s t X $.
  $d i j k s t Y $.
  $d i j k s t Z $.
  $d i j k s t U $.
  $d i j k s t V $.
  $d x y X $.
  $d x y Y $.
  $d x y Z $.
  $d x y U $.
  $d x y V $.
  $d i j ph $.
  $d a I $.
  $d a P $.
  $d a X $.
  $d a Y $.
  $d a U $.
  $d a V $.
  $d r p X $.
  $d r p Y $.
  $d r p Z $.
  $d r p U $.
  $d r p V $.
  $d r p I $.
  $d r p P $.
  $d r p a $.
  $d r p ph $.
  $d r p i $.
  $d r p j $.
  $d r p k $.
  $d r p s $.
  $d r p t $.
  $d r p x $.
  $d r p y $.
  $d r p h $.
  $d r p l $.
  $d r p m $.
  $d r p n $.
  $d h l X $.
  $d h l Y $.
  $d h l U $.
  $d h l V $.
  $d h l Z $.
  $d h l I $.
  $d h l P $.
  $d h l a $.
  $d h l i $.
  $d h l j $.
  $d h l k $.
  $d h l s $.
  $d h l t $.
  $d h l m $.
  $d h l n $.
  $d h l ph $.
  $d m n X $.
  $d m n Y $.
  $d m n U $.
  $d m n V $.
  $d m n Z $.
  $d m n I $.
  $d m n P $.
  $d m n a $.
  $d m n i $.
  $d m n j $.
  $d m n k $.
  $d m n s $.
  $d m n t $.
  $d m n ph $.
  ppaschred.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } $.
  ppaschred.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
    RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
    ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
    2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppaschred.cvx $e |- ( ( ph /\ r e. ( 0 [,] 1 ) ) -> <. ( ( ( 1 - r ) x. (
    1st ` U ) ) + ( r x. ( 1st ` Y ) ) ) , ( ( ( 1 - r ) x. ( 2nd ` U ) ) + (
    r x. ( 2nd ` Y ) ) ) >. e. P ) $.
  ppaschred.1 $e |- ( ph -> X e. P ) $.
  ppaschred.2 $e |- ( ph -> Y e. P ) $.
  ppaschred.3 $e |- ( ph -> Z e. P ) $.
  ppaschred.4 $e |- ( ph -> U e. P ) $.
  ppaschred.5 $e |- ( ph -> V e. P ) $.
$( Only combinations of U and Y must stay in the disk for this instance of Pasch. $)
  ppaschred $p |- ( ph -> ( ( U e. ( X I Z ) /\ V e. ( Y I Z ) ) -> E. a e. P
    ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) ) $=
    wph cU cX cZ cI co wcel cV cY cZ cI co wcel wa cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co
      vt cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vs cv cX c2nd cfv
      cmul co vt cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vt cr
      wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex wa va cv
      cU cY cI co wcel va cv cV cX cI co wcel wa va cP wrex wph cU cX cZ cI
      co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co
      cU c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex cV cY cZ cI co
      wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cV
      c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc
      co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex wph vt cP vi vj vk cI
      cX cZ cU vs ppaschred.i ppaschred.1 ppaschred.3 ppaschred.4 cP cvv wcel
      wph vx vy cP ppaschred.p ppdiskex a1i ppitv wph vt cP vi vj vk cI cY cZ
      cV vs ppaschred.i ppaschred.2 ppaschred.3 ppaschred.5 cP cvv wcel wph
      vx vy cP ppaschred.p ppdiskex a1i ppitv anbi12d wph cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv
      cmul co vt cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa
      wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
      cv caddc co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ
      c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex
      wa va cv cU cY cI co wcel va cv cV cX cI co wcel wa va cP wrex wph cc0
      vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv
      cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq
      vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cU c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ
      c1st cfv cmul co caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt
      cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex wa wa vx vy vt cP cU vh vi vj vk vm vn cI cV cX cY cZ vs vr va vl
      ppaschred.p ppaschred.i wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv
      vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv
      cmul co caddc co cU c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ
      c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv
      wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex wa wa wph vr cv cc0 c1 cicc
      co wcel c1 vr cv cmin co cU c1st cfv cmul co vr cv cY c1st cfv cmul co
      caddc co c1 vr cv cmin co cU c2nd cfv cmul co vr cv cY c2nd cfv cmul co
      caddc co cop cP wcel wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt
      cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv
      cmul co caddc co cU c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ
      c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv
      wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex wa simpl ppaschred.cvx sylan
      wph cX cP wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc
      co cU c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cY c1st cfv
      cmul co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vs cv cY
      c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa
      wa vt cr wrex vs cr wrex wa ppaschred.1 adantr wph cY cP wcel cc0 vs cv
      cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX
      c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vs
      cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cU c2nd cfv
      wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs
      cv vt cv caddc co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st
      cfv cmul co caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv
      cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex wa ppaschred.2 adantr wph cZ cP wcel cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt
      cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vs cv cX c2nd cfv cmul
      co vt cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vt cr wrex
      vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co
      cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv cmul co
      caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex wa ppaschred.3
      adantr wph cU cP wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul
      co caddc co cU c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd
      cfv cmul co caddc co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0
      vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv
      cY c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq
      vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV c2nd
      cfv wceq wa wa vt cr wrex vs cr wrex wa ppaschred.4 adantr wph cV cP
      wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cU
      c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc
      co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0
      vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cY c1st cfv cmul
      co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vs cv cY c2nd
      cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex wa ppaschred.5 adantr wph cc0 vs cv cle wbr cc0
      vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul
      co vt cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vs cv cX c2nd
      cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul
      co caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd
      cfv cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex wa wa
      cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs
      cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cU c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cU
      c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0 vh cv cle wbr cc0 vl cv
      cle wbr vh cv vl cv caddc co c1 wceq w3a vh cv cX c1st cfv cmul co vl
      cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vh cv cX c2nd cfv cmul
      co vl cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vl cr wrex
      vh cr wrex wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc
      co cU c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co
      caddc co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cY c1st cfv
      cmul co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vs cv cY
      c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa
      wa vt cr wrex vs cr wrex simprl vt vh vl cX cZ cU vs ppaschren sylib
      wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cX c1st cfv cmul co vt cv cZ c1st cfv cmul co caddc co cU
      c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cZ c2nd cfv cmul co caddc
      co cU c2nd cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0
      vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cY c1st cfv cmul
      co vt cv cZ c1st cfv cmul co caddc co cV c1st cfv wceq vs cv cY c2nd
      cfv cmul co vt cv cZ c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv
      vt cv caddc co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv
      cmul co caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ
      c2nd cfv cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex
      cc0 vm cv cle wbr cc0 vn cv cle wbr vm cv vn cv caddc co c1 wceq w3a vm
      cv cY c1st cfv cmul co vn cv cZ c1st cfv cmul co caddc co cV c1st cfv
      wceq vm cv cY c2nd cfv cmul co vn cv cZ c2nd cfv cmul co caddc co cV
      c2nd cfv wceq wa wa vn cr wrex vm cr wrex wph cc0 vs cv cle wbr cc0 vt
      cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co
      vt cv cZ c1st cfv cmul co caddc co cU c1st cfv wceq vs cv cX c2nd cfv
      cmul co vt cv cZ c2nd cfv cmul co caddc co cU c2nd cfv wceq wa wa vt cr
      wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a vs cv cY c1st cfv cmul co vt cv cZ c1st cfv cmul co
      caddc co cV c1st cfv wceq vs cv cY c2nd cfv cmul co vt cv cZ c2nd cfv
      cmul co caddc co cV c2nd cfv wceq wa wa vt cr wrex vs cr wrex simprr vt
      vm vn cY cZ cV vs ppaschren sylib ppaschh ex sylbid $.
$}
