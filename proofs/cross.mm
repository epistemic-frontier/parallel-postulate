${
  ppcrosslogic.1 $e |- ( ph -> ( ps -> ta ) ) $.
  ppcrosslogic.2 $e |- ( ph -> ( ch -> et ) ) $.
  ppcrosslogic.3 $e |- ( ph -> ( ( ta /\ et ) -> -. th ) ) $.
  $( Extract each ray condition separately.  Their two consequences exclude
     the third conjunct.  The shared external premise stays outside the
     three predicates so it has no new free or bound variables. $)
  ppcrosslogic $p |- ( ph -> -. ( ps /\ ch /\ th ) ) $=
    wph wps wch wth w3a wth
    wps wch wth w3a wth wi wph wps wch wth simp3 a1i
    wps wch wth w3a wps wch wa wph wth wn wps wch wth 3simpa
    wph wps wta wch wet wth wn ppcrosslogic.1 ppcrosslogic.2
    ppcrosslogic.3 syl2and syl5 pm2.65d $.
$}

${
  $d s t ph $.  $d s t B $.  $d s t C $.  $d s t D $.  $d s t E $.
  ppcross.b $e |- ( ph -> B e. RR ) $.
  ppcross.d $e |- ( ph -> D e. RR ) $.
  ppcross.e $e |- ( ph -> E e. RR ) $.
  ppcross.c $e |- ( ph -> C e. RR ) $.
  ppcross.bcap $e |- ( ph -> B < 3 ) $.
  ppcross.ccap $e |- ( ph -> C < 3 ) $.
  $( For candidate endpoints ( B , D ) and ( E , C ) the three segment
     conditions of A10 are incompatible when B and C are below 3. The ray
     inversions fix D and E, then the separating functional excludes the last
     segment. $)
  ppcross $p |- ( ph -> -. ( E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ (
      s + t ) = 1 ) /\ ( ( ( s x. -u 2 ) + ( t x. B ) ) = 2 /\ ( ( s x. -u 2
      ) + ( t x. D ) ) = -u 2 ) ) /\ E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_
      t /\ ( s + t ) = 1 ) /\ ( ( ( s x. -u 2 ) + ( t x. E ) ) = -u 2 /\ ( (
      s x. -u 2 ) + ( t x. C ) ) = 2 ) ) /\ E. s e. RR E. t e. RR ( ( 0 <_ s
      /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. B ) + ( t x. E ) ) = 2 /\ (
      ( s x. D ) + ( t x. C ) ) = 2 ) ) ) ) $=
    wph cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cB cmul co caddc co c2 wceq vs cv c2 cneg
    cmul co vt cv cD cmul co caddc co c2 cneg wceq wa wa vt cr wrex vs cr
    wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv c2 cneg cmul co vt cv cE cmul co caddc co c2 cneg wceq vs cv c2
    cneg cmul co vt cv cC cmul co caddc co c2 wceq wa wa vt cr wrex vs cr
    wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
    vs cv cB cmul co vt cv cE cmul co caddc co c2 wceq vs cv cD cmul co vt cv
    cC cmul co caddc co c2 wceq wa wa vt cr wrex vs cr wrex cD c2 cneg wceq
    cE c2 cneg wceq wph vt cB cD vs ppcross.b ppcross.d pprayimp wph vt cC cE
    vs ppcross.c ppcross.e pprayimp2 wph vt cB cC cD cE vs ppcross.b
    ppcross.c ppcross.bcap ppcross.ccap ppsepx ppcrosslogic $.
$}
