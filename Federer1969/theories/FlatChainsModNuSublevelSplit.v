(** Federer (1969), 4.2.26, p. 428: "r in Delta implies ||T||^nu =
    ||S_r||^nu + ||T - S_r||^nu, ||S_r||^nu(U ~ E_r) = 0 = ||T -
    S_r||^nu(E_r) ...; thus (T)^nu restricted E_r = (S_r)^nu for r in
    Delta".  Here Delta = Gamma restricted {r: ||T||^nu u^-1{r} = 0};
    the results hold for every F^nu_C limit S of R_i restricted E_r
    with ||T||^nu u^-1{r} = 0 (for r in Gamma such S exist,
    [federer_4_2_26_sublevel_limits]).  Proof detail: ||T - S||^nu
    u^-1{r} <= ||T||^nu u^-1{r} because ||T||^nu <= ||S||^nu + ||T -
    S||^nu (p. 428) with equal finite totals M^nu(T) = M^nu(S) + M^nu(T
    - S), and u^-1{r} is closed ([nu_measure_split_complement]). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP IsotropyGroupTopology
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  IntegralCurrentMonotone FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuMass FlatChainsModNuSublevelLimit
  FlatChainsModNuSublevelComplement FlatChainsModNuVariationNegate
  FlatChainsModNuSplit FlatChainsModNuSublevelVanish.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_measure_split_complement]: Federer 4.2.26, p. 428,
    "||T||^nu = ||S_r||^nu + ||T - S_r||^nu"; supporting lemma (proof
    detail): if mu <= a + b on every set, mu(X) = a(X) + b(X) < oo and V
    is measurable for mu, a, b, then a(X ~ V) + b(X ~ V) <= mu(X ~ V)
    (2.1.2, Caratheodory measurability). *)
Lemma nu_measure_split_complement (R:realType) (I:choiceType)
    (mu a b:set I->\bar R) (V:set I):
  is_measure mu->is_measure a->is_measure b->
  measure_measurable mu V->measure_measurable a V->measure_measurable b V->
  (forall B,mu B<=a B+b B)%E->mu setT=(a setT+b setT)%E->(mu setT< +oo)%E->
  (a (~` V)+b (~` V)<=mu (~` V))%E.
Proof.
move=>hm ha hb hmV haV hbV hsub htot hfin.
have hsplit (f:set I->\bar R):measure_measurable f V->
    f setT=(f V+f (~` V))%E.
  by move=>hf; rewrite (hf setT) setTI setTD.
have hfinA (f:set I->\bar R) (A:set I):is_measure f->
    f setT\is a fin_num->f A\is a fin_num.
  move=>hf hT; rewrite ge0_fin_numE ?(measure_nonnegative hf) //.
  apply: le_lt_trans (measure_mono hf (subsetT A)) _.
  by rewrite ltey_eq hT.
have /andP[hfa hfb]:(a setT\is a fin_num)&&(b setT\is a fin_num).
  have h0:(0<=a setT+b setT)%E.
    exact: adde_ge0 (measure_nonnegative ha _) (measure_nonnegative hb _).
  by rewrite -fin_numD ge0_fin_numE // -htot.
have hP:(a V+b V)%E\is a fin_num.
  by rewrite fin_numD (hfinA a V ha hfa) (hfinA b V hb hfb).
rewrite -(leeD2lE _ _ hP).
have ->:(a V+b V+(a (~` V)+b (~` V)))%E=mu setT.
  by rewrite htot (hsplit a haV) (hsplit b hbV) addeACA.
rewrite (hsplit mu hmV).
exact: leeD (hsub V) (lexx _).
Qed.

Section NuSublevelSplit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation splitW p A T X0:=(@nu_split_witness R h2 n U hU nu p A T X0).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
(** Source for [hu]: u is Lipschitzian, hence continuous (4.2.26,
    p. 427, E_r = {x: u(x) <= r} closed).  Local abbreviation. *)
Let hu:continuous (u:XT->real_line_metric R):=hcont hLip.
Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variable Rs:nat->C m.
Hypothesis hRI:forall i,IntgIn K m (Rs i).
Variable hRr:forall i,reprC m (Rs i).
Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.

(** Source for [nu_level_open]: Federer 4.2.26, p. 427, "E_r = {x: u(x)
    <= r}"; supporting lemma: {x in U: u(x) < r} and {x in U: r < u(x)}
    are open in U. *)
Lemma nu_level_open (r:R):
  open [set x:UT|u (set_val x)<r]/\open [set x:UT|r<u (set_val x)].
Proof.
have hval (W:set XT):open W->open [set x:UT|W (set_val x)].
  move=>hW.
  exact: ((@continuousP UT XT set_val).1 (@set_type_val_continuous XT U) _
    hW).
split.
  apply: (hval [set y:XT|u y<r]).
  exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_lt R r)).
apply: (hval [set y:XT|r<u y]).
exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
Qed.

(** Source for [federer_4_2_26_sublevel_split]: Federer 4.2.26, p. 428,
    "r in Delta implies ||T||^nu = ||S_r||^nu + ||T - S_r||^nu,
    ||S_r||^nu(U ~ E_r) = 0 = ||T - S_r||^nu(E_r)".  Direct
    formalisation, for every F^nu_C limit S in F_(m,C)(U) of R_i
    restricted E_r and every r with ||T||^nu u^-1{r} = 0: S witnesses
    that E_r splits T modulo nu (with M^nu(S) < oo, S in F_m(U)).  The
    hypotheses on R_i are those of an approximating sequence (p. 426). *)
Theorem federer_4_2_26_sublevel_split r (S:C m):
  (Mnu m T< +oo)%E->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  IFIn CC m S->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
  nuvar m T [set x:UT|u (set_val x)=r]=0%E->
  splitW m [set x:UT|u (set_val x)<=r] T S.
Proof.
move=>hMT hRF hRM hS hSlim hZ.
have hGS:GIF m S by exists CC.
have hKC':smooth_compact_carrier K `<=` smooth_compact_carrier CC.
  by move=>x hx; exact: (norm_domain_interior_member hNX (hKC hx)).
have hTK':IFIn K m T:=federer_4_2_26_interior_integral_flat hT hTK.
have hTC:IFIn CC m T:=integral_flat_current_compact_monotone hKC' hTK'.
have hGD:GIF m (T-S).
  by exists CC; exact: integral_flat_current_subtract_supported hTC hS.
have [hMeq [hMD _]]:=
  nu_sublevel_complement_mass hKC hRI hT hTK hMT hRF hRM hS hSlim.
have [hMS _]:=nu_sublevel_mass_limit hKC hRI hT hTK hMT hRF hRM hS hSlim.
have [hW hL]:=nu_sublevel_part_vanish hKC hRI hT hTK hMT hRF hRM hS hSlim.
have [hmT [hrT htT]]:=nu_variation_total hT hMT.
have [hmS [hrS htS]]:=nu_variation_total hGS hMS.
have [hmD [hrD htD]]:=nu_variation_total hGD hMD.
have [hLo hWo]:=nu_level_open r.
have hsub B:(nuvar m T B<=nuvar m S B+nuvar m (T-S) B)%E.
  have e:S+(T-S)=T by rewrite addrC subrK.
  by have:=nu_variation_subadditive hGS hGD hMS hMD B; rewrite e.
pose V:=[set x:UT|u (set_val x)<r] `|` [set x:UT|r<u (set_val x)].
have hVo:open V by exact: openU.
have hZV:~` V=[set x:UT|u (set_val x)=r].
  apply/seteqP; split=>x /=.
    move=>hx; apply/eqP; rewrite eq_le !leNgt; apply/andP; split;
      apply/negP=>h; apply: hx; [right|left]; exact: h.
  by move=>hx [h|h]; move: h; rewrite /= hx ltxx.
have hgen:=nu_measure_split_complement hmT hmS hmD
  (radon_open_measurable hrT hVo) (radon_open_measurable hrS hVo)
  (radon_open_measurable hrD hVo) hsub
  (etrans htT (etrans hMeq (congr2 _ (esym htS) (esym htD))))
  (eq_ind_r (fun c=>(c< +oo)%E) hMT htT).
rewrite hZV hZ in hgen.
have hbZ:nuvar m (T-S) [set x:UT|u (set_val x)=r]=0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hmD) andbT.
  apply: le_trans hgen.
  exact: lee_paddl (measure_nonnegative hmS _) (lexx _).
have hbE:nuvar m (T-S) [set x:UT|u (set_val x)<=r]=0%E.
  apply: (measure_null_subset hmD (B:=[set x:UT|u (set_val x)<r] `|`
    [set x:UT|u (set_val x)=r])); last first.
    by apply: (measure_null_union hmD); [exact: hL|exact: hbZ].
  move=>x /=; rewrite le_eqVlt; case/orP=>[/eqP h|h]; [right|left]=>//.
have haE:nuvar m S (~` [set x:UT|u (set_val x)<=r])=0%E.
  apply: (measure_null_subset hmS _ hW)=>x /= hx.
  by rewrite ltNge; apply/negP.
split=>//; split=>//; split=>//.
move=>B; apply/eqP; rewrite eq_le hsub /=.
pose W:=[set x:UT|r<u (set_val x)].
rewrite (radon_open_measurable hrS hWo B) (radon_open_measurable hrD hWo B)
  (radon_open_measurable hrT hWo B).
have a0:nuvar m S (B `&` W)=0%E.
  by apply: (measure_null_subset hmS _ hW)=>x [].
have b0:nuvar m (T-S) (B `\` W)=0%E.
  apply: (measure_null_subset hmD _ hbE)=>x [_ hx] /=.
  by rewrite leNgt; apply/negP.
have hNS:GIF m (-S).
  by have:=nu_gif_sub (nu_gif_sub hGS hGS) hGS; rewrite subrr sub0r.
have hND:GIF m (-(T-S)).
  by have:=nu_gif_sub (nu_gif_sub hGD hGD) hGD; rewrite subrr sub0r.
have hMNS:(Mnu m (-S)< +oo)%E by rewrite nu_mass_negate.
have hMND:(Mnu m (-(T-S))< +oo)%E by rewrite nu_mass_negate.
rewrite a0 b0 add0e adde0 addeC; apply: leeD.
  have:=nu_variation_subadditive hT hNS hMT hMNS (B `&` W).
  by rewrite (nu_variation_negate hGS hMS) a0 adde0.
have e:T+-(T-S)=S by rewrite opprB addrC subrK.
have:=nu_variation_subadditive hT hND hMT hMND (B `\` W).
by rewrite e (nu_variation_negate hGD hMD) b0 adde0.
Qed.

(** Source for [federer_4_2_26_sublevel_split_part]: Federer 4.2.26,
    p. 428, "thus (T)^nu restricted E_r = (S_r)^nu for r in Delta".
    Direct formalisation: S is congruent modulo nu to the representative
    [nu_split_part] of (T)^nu restricted E_r. *)
Theorem federer_4_2_26_sublevel_split_part r (S:C m):
  (Mnu m T< +oo)%E->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  IFIn CC m S->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
  nuvar m T [set x:UT|u (set_val x)=r]=0%E->
  Cong m S (@nu_split_part R h2 n U hU nu m [set x:UT|u (set_val x)<=r] T).
Proof.
move=>hMT hRF hRM hS hSlim hZ.
have hw:=federer_4_2_26_sublevel_split hMT hRF hRM hS hSlim hZ.
exact: (federer_4_2_26_split_part hT hMT (ex_intro _ S hw)).2 S hw.
Qed.

End NuSublevelSplit.
