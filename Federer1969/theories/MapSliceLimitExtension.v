(** Federer (1969), 4.3.1, p. 437: the extension of the limit from a
    countable F_K dense set to all test forms.

    "Then L^n almost all points y have the property that the above limit
    exists for every psi in C, and also Theta^n(mu,y) < infinity; for
    each such y we apply the estimate F_K(T restricted f^# [B(y,rho) ^
    Omega]/[alpha(n) rho^n]) <= Lip(f|K)^n mu B(y,rho)/[alpha(n)
    rho^n] to infer that the limit in question exists for every psi,
    and that F_K <T,f,y> <= Lip(f|K)^n Theta^n(mu,y)."

    This file isolates the real-analytic part of that inference: if
    linear functionals q(rho) on a seminormed space satisfy |q(rho)(psi)|
    <= b m(rho) F(psi), m(rho) -> theta as rho -> 0+, and the limits of
    q(rho)(chi) exist for chi in an F dense set, then the limits exist
    for all psi (Cauchy's criterion) and form a linear functional Lambda
    with |Lambda(psi)| <= b theta F(psi). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import Hom RealMetricBackground
  RealMetricCompleteness RealCurveDerivativeUP PuncturedRealCauchy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [map_slice_radial_limit]: "lim_(rho -> 0+)", Federer
    4.3.1, p. 437.  Definition: l is the limit of g(rho) as rho -> 0+
    (epsilon-delta form). *)
Definition map_slice_radial_limit (R:realType) (g:R->R) (l:R):Prop:=
  forall e:R,0<e->exists d:R,0<d /\ forall r:R,0<r->r<d->`|g r-l|<e.

(** Source for [map_slice_radial_limit_unique]: the limit as rho -> 0+
    is unique, Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_radial_limit_unique (R:realType) (g:R->R) (l l':R):
  map_slice_radial_limit g l->map_slice_radial_limit g l'->l=l'.
Proof.
move=>hl hl';apply/eqP;rewrite -subr_eq0 -normr_eq0;apply/eqP.
apply:le_anti;rewrite normr_ge0 andbT.
apply/ler_addgt0Pr=>e he;rewrite add0r.
have he2:0<e/2 by rewrite divr_gt0// ltr0n.
have[d [hd hD]]:=hl _ he2;have[d' [hd' hD']]:=hl' _ he2.
pose r:=Num.min d d'/2.
have hm:0<Num.min d d' by rewrite lt_min hd hd'.
have hr:0<r by rewrite divr_gt0// ltr0n.
have hrm:r<Num.min d d' by rewrite /r ltr_pdivrMr ?ltr0n// ltr_pMr// ltr1n.
have hrd:r<d by apply:lt_le_trans hrm _;rewrite ge_min lexx.
have hrd':r<d' by apply:lt_le_trans hrm _;rewrite ge_min lexx orbT.
have h1:=hD r hr hrd;have h2:=hD' r hr hrd'.
have->:l-l'=(g r-l')-(g r-l) by lra.
apply:(le_trans (ler_normB _ _));apply:ltW.
by rewrite (splitr e);apply:ltrD.
Qed.

(** Source for [map_slice_radial_cauchy]: Cauchy's criterion for limits
    as rho -> 0+, used to "infer that the limit in question exists",
    Federer 4.3.1, p. 437.  Supporting lemma, from the punctured real
    criterion. *)
Lemma map_slice_radial_cauchy (R:realType) (g:R->R):
  (forall e:R,0<e->exists d:R,0<d /\
    forall r s:R,0<r->r<d->0<s->s<d->`|g r-g s|<e)->
  exists l:R,map_slice_radial_limit g l.
Proof.
move=>hc.
have[v hv]:=@punctured_real_cauchy_limit R (fun h=>g `|h|)
  (fun e he=>let:ex_intro d (conj hd hD):=hc e he in
    ex_intro _ d (conj hd (fun h k hh hk=>
      hD `|h| `|k| (andP hh).1 (andP hh).2 (andP hk).1 (andP hk).2))).
exists v=>e he;have[d [hd hD]]:=hv e he.
exists d;split=>// r hr hrd.
have h:=hD r;rewrite gtr0_norm// in h;apply:h.
by rewrite hr hrd.
Qed.

Section MapSliceLimitExtension.
Variable R:realType.
Variable D:lmodType R.
Variable F:D->R.
Hypothesis hF:forall psi,0<=F psi.
Variable Cd:set D.
Hypothesis hCd:forall (psi:D) (eps:R),0<eps->
  exists chi,Cd chi /\ F (psi-chi)<eps.
Variable q:R->Hom D R^o.
Variable dens:R->R.
Variables b theta:R.
Hypothesis hb:0<=b.
Hypothesis hq:forall r:R,0<r->forall psi,`|q r psi|<=b*dens r*F psi.
Hypothesis hm:map_slice_radial_limit dens theta.
Hypothesis hC:forall chi,Cd chi->
  exists l,map_slice_radial_limit (fun r=>q r chi) l.

(** Source for [map_slice_limit_extension_exists]: "to infer that the
    limit in question exists for every psi", Federer 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_limit_extension_exists (psi:D):
  exists l,map_slice_radial_limit (fun r=>q r psi) l.
Proof.
apply:map_slice_radial_cauchy=>e he.
have he4:0<e/4 by rewrite divr_gt0// ltr0n.
have[d0 [hd0 hD0]]:=@hm 1 ltr01.
pose M0:=b*(`|theta|+1)+1.
have hM0:0<M0.
  by rewrite /M0 ltr_pwDr// mulr_ge0// addr_ge0.
have[chi [hchi hF0]]:=@hCd psi _ (divr_gt0 he4 hM0).
have[l hl]:=hC hchi.
have[d1 [hd1 hD1]]:=hl _ he4.
have hFnn:0<=F (psi-chi):=hF _.
have hNear r:0<r->r<d0->`|q r psi-q r chi|<e/4.
  move=>hr hrd.
  have hlin:q r psi-q r chi=q r (psi-chi) by rewrite linearB.
  rewrite hlin;apply:(le_lt_trans (hq hr _)).
  have hmr:dens r<=`|theta|+1.
    have h:=hD0 r hr hrd.
    have:dens r-theta<=1 by apply:ltW;apply:le_lt_trans (ler_norm _) h.
    have:theta<=`|theta| by exact:ler_norm.
    lra.
  apply:(le_lt_trans (y:=M0*F (psi-chi))).
    rewrite /M0 mulrDl mul1r;apply:ler_wpDr=>//.
    by apply:ler_wpM2r=>//;apply:ler_wpM2l.
  by rewrite mulrC -ltr_pdivlMr.
exists (Num.min d0 d1);split;first by rewrite lt_min hd0 hd1.
move=>r s hr hrd hs hsd.
move:hrd hsd;rewrite !lt_min=>/andP[hr0 hr1] /andP[hs0 hs1].
have h1:=hNear r hr hr0;have h2:=hNear s hs hs0.
have h3:=hD1 r hr hr1;have h4:=hD1 s hs hs1.
have->:q r psi-q s psi=(q r psi-q r chi)+(q r chi-l)-(q s chi-l)-
    (q s psi-q s chi) by lra.
have hT:`|(q r psi-q r chi)+(q r chi-l)-(q s chi-l)-(q s psi-q s chi)|<=
    `|q r psi-q r chi|+`|q r chi-l|+`|q s chi-l|+`|q s psi-q s chi|.
  apply:(le_trans (ler_normB _ _));apply:lerD=>//.
  apply:(le_trans (ler_normB _ _));apply:lerD=>//.
  exact:ler_normD.
lra.
Qed.

(** Source for [map_slice_limit_extension]: the limits form a linear
    functional Lambda with |Lambda(psi)| <= b theta F(psi), as in "F_K
    <T,f,y> <= Lip(f|K)^n Theta^n(mu,y)", Federer 4.3.1, p. 437.
    Supporting theorem. *)
Theorem map_slice_limit_extension:
  exists Lambda:Hom D R^o,
    (forall psi,map_slice_radial_limit (fun r=>q r psi) (Lambda psi)) /\
    forall psi,`|Lambda psi|<=b*theta*F psi.
Proof.
pose Lv psi:=xget 0 [set l|map_slice_radial_limit (fun r=>q r psi) l].
have hLim psi:map_slice_radial_limit (fun r=>q r psi) (Lv psi).
  have[l hl]:=map_slice_limit_extension_exists psi.
  exact:(xgetPex 0 (ex_intro _ l hl)).
have hLinear:linear (fun psi:D=>(Lv psi:R^o)).
  move=>c psi chi;apply:(map_slice_radial_limit_unique (hLim _))=>e he.
  have he2:0<e/2 by rewrite divr_gt0// ltr0n.
  have hc1:0<`|c|+1 by rewrite ltr_pwDr// normr_ge0.
  have[d [hd hD]]:=hLim psi _ (divr_gt0 he2 hc1).
  have[d' [hd' hD']]:=hLim chi _ he2.
  exists (Num.min d d');split;first by rewrite lt_min hd hd'.
  move=>r hr;rewrite lt_min=>/andP[hrd hrd'].
  rewrite linearP /=.
  have->:c*q r psi+q r chi-(c*Lv psi+Lv chi)=
      c*(q r psi-Lv psi)+(q r chi-Lv chi).
    by rewrite mulrBr opprD addrACA.
  apply:(le_lt_trans (ler_normD _ _));rewrite (splitr e);apply:ltrD;last first.
    exact:hD'.
  rewrite normrM.
  apply:(le_lt_trans (y:=(`|c|+1)*`|q r psi-Lv psi|)).
    by apply:ler_wpM2r=>//;rewrite lerDl.
  by rewrite mulrC -ltr_pdivlMr//;exact:hD.
exists (@HomMap R D R^o (fun psi=>Lv psi) (introT (asboolP _) hLinear)).
split;first exact:hLim.
move=>psi;rewrite /=.
have hFp:0<=F psi:=hF psi.
apply/ler_addgt0Pr=>e he.
pose c:=b*F psi+1.
have hc:0<c by rewrite /c ltr_pwDr// mulr_ge0.
have he2:0<e/(2*c) by rewrite divr_gt0// mulr_gt0// ltr0n.
have[d [hd hD]]:=hLim psi _ he2.
have[d' [hd' hD']]:=@hm _ he2.
pose r:=Num.min d d'/2.
have hmin:0<Num.min d d' by rewrite lt_min hd hd'.
have hr:0<r by rewrite divr_gt0// ltr0n.
have hrm:r<Num.min d d' by rewrite /r ltr_pdivrMr ?ltr0n// ltr_pMr// ltr1n.
have hrd:r<d by apply:lt_le_trans hrm _;rewrite ge_min lexx.
have hrd':r<d' by apply:lt_le_trans hrm _;rewrite ge_min lexx orbT.
have h1:=hD r hr hrd;have h2:=hD' r hr hrd'.
have h3:=hq hr psi.
have hmr:dens r<=theta+e/(2*c).
  have:dens r-theta<=e/(2*c)
    by apply:ltW;apply:le_lt_trans (ler_norm _) h2.
  lra.
have h4:`|Lv psi|<=`|q r psi|+e/(2*c).
  have:`|Lv psi| - `|q r psi|<=`|q r psi-Lv psi|.
    by rewrite distrC;exact:lerB_dist.
  have:=ltW h1;lra.
have h5:b*dens r*F psi<=b*theta*F psi+b*F psi*(e/(2*c)).
  have:=ler_wpM2r hFp (ler_wpM2l hb hmr);lra.
have hc0:c!=0:=lt0r_neq0 hc.
have h6:b*F psi*(e/(2*c))+e/(2*c)=e/2.
  have->:b*F psi*(e/(2*c))+e/(2*c)=c*(e/(2*c)).
    by rewrite /c [(b*F psi+1)*_]mulrDl mul1r.
  by rewrite invfM mulrCA [c*(_*_)]mulrCA mulfV// mulr1.
lra.
Qed.
End MapSliceLimitExtension.
