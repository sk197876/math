(** Federer (1969), 4.2.26, p. 428: "Moreover E_t splits T for every real
    number t, because if r, s in Delta with r > s > t, then M^nu(S_r -
    S_s) <= ... = ||T||^nu(E_r ~ E_s) <= ||T||^nu{x: r >= u(x) > t} is
    small for r close to t, hence there exists X in F_(m,C)(U) such
    that lim_(Delta in r -> t+) M^nu(X - S_r) = 0 and X satisfies the
    splitting conditions for A = E_t."  Endpoint
    [federer_4_2_26_sublevel_splits]; [nu_sublevel_splits_in] keeps the
    witnesses in F_(m,E)(U) for one compact E depending only on T.
    Proof details: u is replaced by the clamped function max(t - 1,
    min(u, t + 1)), which has the same set E_t and lies in (t - 2, t +
    2), so that [federer_4_2_26_sublevel_delta] applies on (t - 2, t +
    2); r_k in Delta with ||T||^nu{t < u <= r_k} <= 2^-k (2.1.3(5));
    the S_(r_k) are M^nu-Cauchy by [nu_split_difference_mass]. *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  MetricLipschitzComposition SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP CurrentDomainRadonSigmaFinite
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuSublevelLimit
  FlatChainsModNuVariationNegate FlatChainsModNuSplit
  FlatChainsModNuSublevelSplit FlatChainsModNuSublevelDelta
  FlatChainsModNuSplitDifference FlatChainsModNuSplitLimit
  FlatChainsModNuSplitCauchy.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  MeasureAlmostUP MeasureFiniteClosure MeasureContinuityAbove
  ExtendedRealOrderLimit RadonMeasureUP LebesgueScalarMeasure
  EuclideanLebesgueBoxes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_clamp]: Federer 4.2.26, p. 428, "E_t splits T for
    every real number t"; definition (proof detail): the truncation
    max(t - 1, min(y, t + 1)), used to bring u between t - 2 and t + 2
    without changing E_t. *)
Definition nu_clamp (R:realType) (t y:R):R:=
  if y<=t-1 then t-1 else if y<=t+1 then y else t+1.

(** Source for [nu_clamp_le]: Federer 4.2.26, p. 428, "E_t = {x: u(x)
    <= t}"; supporting lemma: the clamped function has the same set
    E_t. *)
Lemma nu_clamp_le (R:realType) (t y:R):(nu_clamp t y<=t)=(y<=t).
Proof.
rewrite /nu_clamp; case: (leP y (t-1))=>h1; case: (leP y (t+1))=>h2 /=;
  apply/idP/idP=>h; lra.
Qed.

(** Source for [nu_clamp_bounds]: Federer 4.2.26, p. 427, "taking -oo <
    a < inf u(K) <= sup u(K) < b < oo"; supporting lemma: a = t - 2, b
    = t + 2 serve for the clamped function. *)
Lemma nu_clamp_bounds (R:realType) (t y:R):t-2<nu_clamp t y<t+2.
Proof.
rewrite /nu_clamp; case: (leP y (t-1))=>h1; case: (leP y (t+1))=>h2 /=;
  apply/andP; split; lra.
Qed.

(** Source for [nu_clamp_lipschitz]: Federer 4.2.26, p. 427, "for every
    Lipschitzian real valued function u on U"; supporting lemma: the
    truncation is Lipschitzian (with constant 1). *)
Lemma nu_clamp_lipschitz (R:realType) (t:R):
  @is_metric_lipschitz R (real_line_metric R) (real_line_metric R) setT
    (nu_clamp t).
Proof.
have key (p q:R):`|nu_clamp t p-nu_clamp t q|<=`|p-q|.
  have hA:=ler_norm (p-q); have hB:=ler_norm (q-p); rewrite distrC in hB.
  move: hA hB; set d:=`|p-q|=>hA hB; rewrite ler_norml /nu_clamp.
  case: (leP p (t-1))=>h1; case: (leP p (t+1))=>h2;
    case: (leP q (t-1))=>h3; case: (leP q (t+1))=>h4 /=;
    apply/andP; split; lra.
exists 1; split=>//; split=>// p q _ _.
by rewrite !real_line_metric_distanceE mul1r; exact: key.
Qed.

(** Source for [nu_ae_point_in_interval]: Federer 4.2.26, p. 428, "for r
    close to t", r in Delta; supporting lemma: an L^1 almost everywhere
    property on (a,b) holds at some point of every open subinterval. *)
Lemma nu_ae_point_in_interval (R:realType) (a b c d:R) (P:set R):
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) `]a,b[ P->
  a<=c->c+d<=b->0<d->exists r,c<r<c+d/\P r.
Proof.
move=>hP hac hcb hd; apply: contrapT=>hno.
have hL:=lebesgue_scalar_is_measure R.
have hsub:`]c,c+d[ `<=` `]a,b[ `\` P.
  move=>r; rewrite /= in_itv /= =>/andP[h1 h2]; split.
    by rewrite /= in_itv /=; apply/andP; split; lra.
  by move=>hr; apply: hno; exists r; split=>//; apply/andP.
have hN:=@measure_null_subset R R _ hL _ _ hsub hP.
have hcd:c<=c+d by lra.
have h0:c+d-c=0.
  by apply: EFin_inj; rewrite -(lebesgue_scalar_open_interval hcd) hN.
lra.
Qed.

Section NuSublevelSplits.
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
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation splitW p A T X0:=(@nu_split_witness R h2 n U hU nu p A T X0).

(** Source for [nu_sublevel_splits_in]: Federer 4.2.26, p. 428, "E_t
    splits T for every real number t ... there exists X in F_(m,C)(U)";
    supporting lemma: the witnesses lie in F_(m,E)(U) for one compact E
    (a neighbourhood of C) depending only on T, for every Lipschitzian
    u and every t. *)
Lemma nu_sublevel_splits_in m (T:C m):
  GIF m T->(Mnu m T< +oo)%E->
  exists E:Index,forall u:X->R,
    @is_metric_lipschitz R XT (real_line_metric R) setT u->
    forall t:R,exists X0:C m,IFIn E m X0/\
      splitW m [set x:UT|u (set_val x)<=t] T X0.
Proof.
move=>hT hMT.
have [K [Rs [hRr [hTK happ]]]]:=nu_variation_data nu hT.
have [hRI [hsum [hRF [hRM _]]]]:=happ.
have [CC hKC]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have [E hCE]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU CC.
have hDr i:reprC m (Rs i.+1-Rs i).
  exact: (integral_current_normal_supported (integral_current_add_supported
    (hRI i.+1) (integral_current_negate_supported (hRI i)))).1.1.1.
have [hmT [hrT htT]]:=nu_variation_total hT hMT.
exists E=>u hu t.
pose v x:=nu_clamp t (u x).
have hv:@is_metric_lipschitz R XT (real_line_metric R) setT v.
  exact: (metric_lipschitz_whole_composite hu (nu_clamp_lipschitz t)).
have ->:[set x:UT|u (set_val x)<=t]=[set x:UT|v (set_val x)<=t].
  by apply/seteqP; split=>x /=; rewrite /v nu_clamp_le.
have hab x:smooth_compact_carrier K x->t-2<v x<t+2.
  by move=>_; exact: nu_clamp_bounds.
have hlt:t-2<t+2 by lra.
have [hae hDS]:=federer_4_2_26_sublevel_delta hv hKC hRI hRr hDr hT hTK hMT
  hsum hRF hRM hab hlt.
pose A c:=[set x:UT|v (set_val x)<=c].
pose band c:=[set x:UT|t<v (set_val x)/\v (set_val x)<=c].
have hopen c:open (~` A c).
  rewrite (_:~` A c=[set x:UT|c<v (set_val x)]).
    exact: (nu_level_open U hv c).2.
  by apply/seteqP; split=>x /=; rewrite ltNge; move/negP.
have hbm c:measure_measurable (nuvar m T) (band c).
  have hO:=radon_open_measurable hrT (nu_level_open U hv t).2.
  have hA:=nu_radon_closed_measurable hrT (hopen c).
  exact: (measure_measurable_intersection hmT hO hA).
have hsmall (e:R):0<e->exists d:R,0<d/\d<=1/\
    (nuvar m T (band (t+d)%R)<=e%:E)%E.
  move=>he.
  have h0:(0:R)<=2^-1 by rewrite invr_ge0.
  have h1:(2^-1:R)<=1 by lra.
  have hmono j k:(j<=k)%N->band (t+(2^-1:R)^+k) `<=` band (t+(2^-1:R)^+j).
    move=>hjk x [hx1 hx2]; split=>//; apply: le_trans hx2 _.
    by rewrite lerD2l; exact: ler_wiXn2l.
  have hfin:(nuvar m T (band (t+(2^-1:R)^+0)%R)< +oo)%E.
    by apply: le_lt_trans (measure_mono hmT (subsetT _)) _; rewrite htT.
  have hdec:=measure_continuity_above hmT (fun j=>hbm _) hmono hfin.
  have hcap : \bigcap_j band (t+(2^-1:R)^+j)=set0.
    apply/seteqP; split=>// x hx.
    have hpos:0<v (set_val x)-t by have [? _]:=hx 0%N Logic.I; lra.
    have [N hN]:=nu_mass_geometric_small hpos.
    have [_ hx2]:=hx N Logic.I; have:=hN N (leqnn N); lra.
  rewrite hcap (measure_empty hmT) in hdec.
  have he':(0<e%:E)%E by rewrite lte_fin.
  have [_ [_ hub]]:=hdec; have [N hN]:=hub e%:E he'.
  exists ((2^-1:R)^+N); split; first by rewrite exprn_gt0 // invr_gt0.
  split; first exact: exprn_ile1.
  exact: ltW (hN N (leqnn N)).
have hk k:exists rS:R*C m,t<rS.1/\
    (nuvar m T (band rS.1)<=((2^-1:R)^+k)%:E)%E/\
    IFIn CC m rS.2/\splitW m (A rS.1) T rS.2.
  have hpk:0<(2^-1:R)^+k by rewrite exprn_gt0 // invr_gt0.
  have [d [hd0 [hd1 hdb]]]:=hsmall _ hpk.
  have h1:t-2<=t by lra.
  have h2':t+d<=t+2 by lra.
  have [r [/andP[hr1 hr2] hDr']]:=nu_ae_point_in_interval hae h1 h2' hd0.
  have [S [hS [_ [hw _]]]]:=hDS r hDr'.
  exists (r,S); split=>//; split=>//; apply: le_trans hdb.
  apply: (measure_mono hmT)=>x /= [hx1 hx2]; split=>//; lra.
have [rS hrS]:=choice hk.
pose r k:=(rS k).1; pose Sk k:=(rS k).2.
have hw k:splitW m (A (r k)) T (Sk k) by have [_ [_ [_ ?]]]:=hrS k.
have hdiff c c':t<=c'->(nuvar m T (A c `\` A c')<=nuvar m T (band c))%E.
  move=>hc'; apply: (measure_mono hmT)=>x [hx1 hx2]; split=>//.
  by move/negP: hx2; rewrite -ltNge=>hx2; lra.
have hC j k:(j<=k)%N->(Mnu m (Sk k-Sk j)<=((2^-1:R)^+j)%:E)%E.
  move=>hjk; have [hr1 [hb1 _]]:=hrS j; have [hr2 [hb2 _]]:=hrS k.
  have [hrjk|hrjk]:=leP (r k) (r j).
    have hsub:A (r k) `<=` A (r j) by move=>x hx; exact: le_trans hx hrjk.
    have:=nu_split_difference_mass hT hMT (hopen _) (hopen _) hsub (hw j)
      (hw k).
    rewrite -opprB nu_mass_negate=>h; apply: le_trans h _.
    exact: le_trans (hdiff _ _ (ltW hr2)) hb1.
  have hsub:A (r j) `<=` A (r k).
    by move=>x hx; exact: le_trans hx (ltW hrjk).
  have:=nu_split_difference_mass hT hMT (hopen _) (hopen _) hsub (hw k)
    (hw j).
  move=>h; apply: le_trans h _; apply: le_trans (hdiff _ _ (ltW hr1)) _.
  apply: le_trans hb2 _; rewrite lee_fin; apply: ler_wiXn2l=>//; lra.
have [X0 [hX0 hX0S]]:=nu_mass_cauchy_limit hCE
  (fun k=>(proj1 (proj2 (proj2 (hrS k))))) hC.
exists X0; split=>//.
apply: (nu_split_limit hT hMT (ex_intro _ E hX0) hw)=>e he.
have [N hN]:=nu_mass_geometric_small he.
have hNe:(((2^-1:R)^+N)%:E<=e%:E)%E.
  by rewrite lee_fin; exact: ltW (hN N (leqnn N)).
have [hrN [hbN _]]:=hrS N.
exists N; split; first exact: le_trans (hX0S N) hNe.
split; first exact: le_trans (le_trans (hdiff _ _ (lexx t)) hbN) hNe.
rewrite (_:A t `\` A (r N)=set0); last first.
  apply/seteqP; split=>// x [hx1 hx2]; apply: hx2.
  exact: le_trans hx1 (ltW hrN).
by rewrite (measure_empty hmT) lee_fin; exact: ltW.
Qed.

(** Source for [federer_4_2_26_sublevel_splits]: Federer 4.2.26, p. 428,
    "Moreover E_t splits T for every real number t", E_t = {x: u(x) <=
    t} for a Lipschitzian u (p. 427).  Direct formalisation for T in
    F_m(U) with M^nu(T) < oo (the standing assumption of "splits") and
    u Lipschitzian on R^n (as in [federer_4_2_26_sublevel_delta]). *)
Theorem federer_4_2_26_sublevel_splits m (T:C m) (u:X->R) (t:R):
  @is_metric_lipschitz R XT (real_line_metric R) setT u->
  GIF m T->(Mnu m T< +oo)%E->
  @nu_splits R h2 n U hU nu m [set x:UT|u (set_val x)<=t] T.
Proof.
move=>hu hT hMT; have [E hE]:=nu_sublevel_splits_in hT hMT.
by have [X0 [_ hX0]]:=hE u hu t; exists X0.
Qed.

End NuSublevelSplits.
