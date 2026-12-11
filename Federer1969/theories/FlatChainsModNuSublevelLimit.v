(** Federer (1969), 4.2.26, p. 427: the first half of the construction
    of ||T||^nu.  Let T in F_m(U) with M^nu(T) < oo, K a compact subset
    of U with spt T c Int K, R_i an approximating sequence as on p. 426,
    C a compact subset of U with K c Int C, u Lipschitzian,
    E_r = {x: u(x) <= r} and -oo < a < inf u(K) <= sup u(K) < b < oo.
    "we see by addition of the inequalities
       int*_a^b F^nu_C[(R_(i+1) - R_i) restricted E_r] dL^1 r
         <= [b - a + Lip(u)] F^nu_K(R_(i+1) - R_i)
     that L^1 almost all real numbers belong to the set
       Gamma = {r: sum_(i=1)^oo F^nu_C[(R_(i+1) - R_i) restricted E_r]
                   < oo}.
     For each r in Gamma we select a current S_r in F_(m,C)(U) with
     lim F^nu_C(S_r - R_i restricted E_r) = 0.  Letting g_i(r) =
     M(R_i restricted E_r) = M(R_i) - M(R_i - R_i restricted E_r) for
     r in R, we find that, for r in Gamma,
       liminf g_i(r) >= M^nu(S_r) >= M^nu(T) - M^nu(T - S_r)
         >= M^nu(T) - liminf M(R_i - R_i restricted E_r)
          = limsup g_i(r),
     hence g_i(r) -> M^nu(S_r) as i -> oo."
    The file proves these assertions ([federer_4_2_26_sublevel_limits]):
    the almost-everywhere statement is proved on the interval (a,b) (the
    hypothesis a < b is used there; Federer's a < u(x) < b for x in K is
    retained in the statement but not used), the limits are stated by
    epsilon and N, and "sum < oo" by bounded partial sums, as in
    FlatChainsModNuMassApprox.v.  The generic limit lemma
    [nu_flat_series_limit] (a series of F^nu_E-distances with bounded
    partial sums has an F^nu_E limit in F_(m,E)(U)) uses the completeness
    of F^nu_(m,E)(U), p. 424. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  ereal lra ring finmap.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CompleteMetricUP AdditiveSubgroupRepresentationUP
  CurrentDomain CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionSupport CurrentSlicesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone IntegralCurrentGroupSpaces
  AdmissibleDeformationRectifiableIndex FlatChainsModNuFactor
  FlatChainsModNuSize FlatChainsModNuGroup FlatChainsModNuSlice
  FlatChainsModNuCongruence FlatChainsModNuLocalisation
  FlatChainsModNuInterior FlatChainsModNuMass FlatChainsModNuMassApprox.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci ExtendedRealBoundsUP
  IncreasingUpperIntegralBound MeasureUpperIntegralPositivePart
  IntegralClosureAlmost MeasureIntegralUP MeasureIntegralBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_series_tail_small]: supporting lemma for "Gamma =
    {r: sum_(i=1)^oo F^nu_C[(R_(i+1) - R_i) restricted E_r] < oo}" and
    "For each r in Gamma we select a current S_r", Federer 4.2.26,
    p. 427: a series of nonnegative terms with bounded partial sums has
    small tails. *)
Lemma nu_series_tail_small (R:realType) (a:nat->\bar R) (B:R):
  (forall k,0<=a k)%E->(forall N,(\sum_(k<N) a k<=B%:E)%E)->
  forall e:R,0<e->exists N:nat,forall i j,(N<=i)%N->(i<=j)%N->
    (\sum_(i<=k<j) a k<e%:E)%E.
Proof.
move=> ha hB e he.
pose s N:=(\sum_(k<N) a k)%E.
have hs0 N:(0<=s N)%E by apply: sume_ge0=> k _.
have hsB N:(s N<=B%:E)%E by exact: hB.
have hsfin N:s N\is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans (hsB N)) ?ltry.
pose S:=range s.
have hsupB:(ereal_sup S<=B%:E)%E by apply: ge_ereal_sup=> _ [N _ <-].
have hsup0:(0<=ereal_sup S)%E.
  by apply: le_ereal_sup_tmp; exists (s 0%N)=> //; exists 0%N.
have hfin:ereal_sup S\is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hsupB) ?ltry.
have [_ [N _ <-] hN]:=ub_ereal_sup_adherent he hfin.
exists N=> i j hNi hij.
have hsplit p q:(p<=q)%N->s q=(s p+\sum_(p<=k<q) a k)%E.
  move=> hpq; rewrite /s -!(big_mkord xpredT).
  by rewrite (big_cat_nat (leq0n p) hpq).
have hsNi:(s N<=s i)%E.
  by rewrite (hsplit _ _ hNi) leeDl // sume_ge0.
have hsj:(s j<=ereal_sup S)%E by apply: ereal_sup_ubound; exists j.
have hlt:(s j<s N+e%:E)%E.
  apply: le_lt_trans hsj _.
  by rewrite -lteBlDr ?fin_numE //.
rewrite (hsplit _ _ hij) in hlt.
have hlt':(s i+\sum_(i<=k<j) a k<s i+e%:E)%E.
  by apply: lt_le_trans hlt _; rewrite leeD2r.
by rewrite lteD2lE in hlt'.
Qed.

Section NuSublevelLimit.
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
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

(** Source for [nu_flat_series_limit]: Federer 4.2.26, p. 427, "For
    each r in Gamma we select a current S_r in F_(m,C)(U) with
    lim_(i -> oo) F^nu_C(S_r - R_i restricted E_r) = 0"; the selection
    rests on the completeness of F^nu_(m,C)(U), p. 424.  Supporting
    lemma: a sequence in F_(m,E)(U) whose consecutive F^nu_E-distances
    have bounded partial sums has an F^nu_E limit in F_(m,E)(U). *)
Lemma nu_flat_series_limit (E:Index) m (Y:nat->C m):
  (forall i,IFIn E m (Y i))->
  (exists B:R,forall N,(\sum_(i<N) Fnu E m (Y i.+1-Y i)<=B%:E)%E)->
  exists S:C m,IFIn E m S/\forall e:R,0<e->exists N:nat,forall i,
    (N<=i)%N->(Fnu E m (S-Y i)<e%:E)%E.
Proof.
move=> hY [B hB].
have ha k:(0<=Fnu E m (Y k.+1-Y k))%E.
  exact: (@nu_flat_size_nonnegative R h2 n U hU E nu m).
have hopp (A:C m):Fnu E m (-A)=Fnu E m A.
  exact: (@nu_flat_size_opp R h2 n U hU E nu m A).
have htel i j:(i<=j)%N->
    (Fnu E m (Y j-Y i)<=\sum_(i<=k<j) Fnu E m (Y k.+1-Y k))%E.
  elim: j=> [|j ih].
    rewrite leqn0=> /eqP ->; rewrite subrr big_geq //.
    by rewrite (@nu_flat_size_zero R h2 n U hU E nu m).
  rewrite leq_eqVlt=> /orP [/eqP ->|hij].
    rewrite subrr big_geq //.
    by rewrite (@nu_flat_size_zero R h2 n U hU E nu m).
  have hij':(i<=j)%N by [].
  rewrite (big_nat_recr _ _ _ hij').
  have ->:Y j.+1-Y i=(Y j-Y i)+(Y j.+1-Y j).
    by rewrite [RHS]addrC addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu E m _ _) _.
  by apply: leeD; [exact: ih|exact: lexx].
have hCauchy e:0<e->exists N:nat,forall i j,(N<=i)%N->(N<=j)%N->
    (Fnu E m (Y i-Y j)<e%:E)%E.
  move=> he; have [N hN]:=nu_series_tail_small ha hB he.
  exists N=> i j hi hj.
  have [hij|hji]:=leqP i j.
    by rewrite -opprB hopp; apply: le_lt_trans (htel _ _ hij) _; exact: hN.
  apply: le_lt_trans (htel _ _ (ltnW hji)) _; apply: hN=> //.
  exact: ltnW.
have hGrp:=@integral_flat_current_group_laws R h2 n m U hU E.
pose inc:=@integral_flat_current_inclusion R h2 n m U hU E.
have hz k:exists w,inc w=Y k.
  exact: (additive_subgroup_representation_full hGrp (hY k)).
have [z ez]:=choice hz.
pose v k:=@nu_flat_coset R h2 n U hU E nu m (z k).
have hC:forall e:R,0<e->exists N,forall i j,(N<=i)%N->(N<=j)%N->
    mdist (v i) (v j)<e.
  move=> e he; have [N hN]:=hCauchy e he; exists N=> i j hi hj.
  have eD:=@federer_4_2_26_factor_distance R h2 n U hU E nu m (z i) (z j).
  rewrite -/(v i) -/(v j) -/inc !ez in eD.
  by rewrite -lte_fin eD; exact: hN.
have hcomp:=@federer_4_2_26_factor_complete R h2 n U hU E nu m.
have [q0 hq0]:=nu_flat_complete_sequence hcomp hC.
have [z0 ez0]:exists w,@nu_flat_coset R h2 n U hU E nu m w=q0.
  by exists (repr q0); exact: pseudo_size_class_repr.
exists (inc z0); split.
  exact: additive_subgroup_representation_member hGrp z0.
move=> e he; have [N hN]:=hq0 e he; exists N=> i hi.
have eD:=@federer_4_2_26_factor_distance R h2 n U hU E nu m z0 (z i).
rewrite -/inc ez ez0 in eD.
by rewrite -eD lte_fin; exact: hN.
Qed.

(** Source for [nu_mass_liminf_lower]: Federer 4.2.26, p. 427,
    "liminf g_i(r) >= M^nu(S_r)" and "M^nu(T - S_r) <= liminf M(R_i -
    R_i restricted E_r)": the lower semicontinuity of M^nu on F_(m,E)(U)
    relative to F^nu_E together with M^nu(Y) <= M(Y) for Y in R_(m,E)(U).
    Supporting lemma, stated with eventual strict lower bounds. *)
Lemma nu_mass_liminf_lower (E:Index) m (Z:C m) (Y:nat->C m):
  IFIn E m Z->(forall i,RectIn E m (Y i))->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu E m (Y i-Z)<e%:E)%E)->
  forall t,(t<Mnu m Z)%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (Y i))%E.
Proof.
move=> hZ hY hlim t ht.
have [eta [heta hlsc]]:=
  @federer_4_2_26_mass_lower_semicontinuous R h2 n U hU nu E m Z t hZ ht.
have [N hN]:=hlim eta heta; exists N=> i hi.
apply: lt_le_trans (@nu_mass_le_rect_mass R h2 n U hU nu E m _ (hY i)).
apply: hlsc; last exact: hN.
exact: rectifiable_current_is_integral_flat_supported (hY i).
Qed.

(** Source for [nu_mass_le_eventual_bound]: Federer 4.2.26, p. 427,
    the finiteness of M^nu(S_r) and M^nu(T - S_r) implicit in
    "liminf g_i(r) >= M^nu(S_r) >= M^nu(T) - M^nu(T - S_r)": eventual
    strict lower bounds for every t < M^nu(Z) and an eventual upper
    bound c give M^nu(Z) <= c.  Supporting lemma. *)
Lemma nu_mass_le_eventual_bound m (Z:C m) (y:nat->\bar R) (c : \bar R):
  (forall t,(t<Mnu m Z)%E->exists N:nat,forall i,(N<=i)%N->(t<y i)%E)->
  (exists N:nat,forall i,(N<=i)%N->(y i<=c)%E)->(Mnu m Z<=c)%E.
Proof.
move=> hlow [N1 hN1]; rewrite leNgt; apply/negP=> hc.
have [N2 hN2]:=hlow c hc.
have:=hN2 (maxn N1 N2) (leq_maxr _ _).
by rewrite ltNge hN1 // leq_maxl.
Qed.

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.

(** Source for [nu_sublevel_mass_split]: Federer 4.2.26, p. 427,
    "g_i(r) = M(R_i restricted E_r) = M(R_i) - M(R_i - R_i restricted
    E_r)", in the additive form M(Y restricted E_r) + M(Y - Y restricted
    E_r) = M(Y).  Supporting lemma. *)
Lemma nu_sublevel_mass_split p (Y:C p) (hY:reprC p Y) r:
  (M p (res u hLip p Y hY r)+M p (Y-res u hLip p Y hY r)=M p Y)%E.
Proof.
have e:=@nu_flat_sublevel_pair R h2 n U hU u hLip p Y hY r.
have ->:Y-res u hLip p Y hY r=@current_measurable_restriction R h2 n p U hU
    Y hY (@current_slice_strict_superlevel R n U u r)
    (@current_slice_strict_superlevel_measurable R h2 n U hU u (hcont hLip)
      p Y hY r).
  by apply/eqP; rewrite subr_eq addrC -e.
apply: (@nu_flat_restriction_mass_split R h2 n U hU p Y hY).
move=> z; rewrite /current_slice_strict_superlevel
  /current_slice_closed_sublevel /=.
split=> [hz hlt|hz]; first by move: hz; rewrite leNgt hlt.
by rewrite leNgt; apply/negP.
Qed.

Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
(** Source for [nu_sublevel_series_ae]: Federer 4.2.26, p. 427, "we see
    by addition of the inequalities int*_a^b F^nu_C[(R_(i+1) - R_i)
    restricted E_r] dL^1 r <= [b - a + Lip(u)] F^nu_K(R_(i+1) - R_i)
    that L^1 almost all real numbers belong to the set Gamma", and
    p. 429, "for L^1 almost all r, F^nu_C[(Q_i - dR_i) restricted E_r]
    -> 0".  Supporting lemma, for any sequence D_i in I_(p,K)(U) with
    sum F^nu_K(D_i) < oo, on the interval (a,b): the partial sums are
    estimated by the inequality of p. 424, their supremum has a finite
    upper integral (continuity from below of upper integrals), hence it
    is finite almost everywhere. *)
Lemma nu_sublevel_series_ae p (D:nat->C p) (hD:forall i,reprC p (D i))
    (a b:R):
  a<b->(forall i,IntgIn K p (D i))->
  (exists B:R,forall N,(\sum_(i<N) Fnu K p (D i)<=B%:E)%E)->
  measure_almost_everywhere_on L1 `]a,b[ [set r|exists B:R,forall N,
    (\sum_(i<N) Fnu CC p (res u hLip p (D i) (hD i) r)<=B%:E)%E].
Proof.
move=> hab hDI [B hB].
pose L:=metric_lipschitz_constant hLip.
have hL0:0<=L:=metric_lipschitz_constant_nonnegative hLip.
have hcL:0<=b-a+L by lra.
pose Fi i r:=Fnu CC p (res u hLip p (D i) (hD i) r).
have hFi0 i r:(0<=Fi i r)%E.
  exact: (@nu_flat_size_nonnegative R h2 n U hU CC nu p).
have hKfin i:Fnu K p (D i)\is a fin_num.
  apply: (@nu_flat_size_fin_num R h2 n U hU K nu p).
  exact: rectifiable_current_is_integral_flat_supported
    (integral_current_is_rectifiable_supported (hDI i)).
pose c i:=fine (Fnu K p (D i)).
have ec i:Fnu K p (D i)=(c i)%:E by rewrite /c fineK.
have hc0 i:0<=c i.
  by rewrite -lee_fin -ec (@nu_flat_size_nonnegative R h2 n U hU K nu p).
have hcB N: \sum_(i<N) c i<=B.
  by rewrite -lee_fin -sumEFin; under eq_bigr do rewrite -ec; exact: hB.
have hUI i:(measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (Fi i))<=((b-a+L)*c i)%:E)%E.
  rewrite EFinM -ec.
  exact: (@federer_4_2_26_slice_upper_integral R h2 n U hU K nu u hLip p _
    (hDI i) (hD i) (fun=>CC) a b hab (fun r x _ hx _=>hKC hx)).
pose P N r:=(\sum_(i<N.+1) Fi i r)%E.
have hP0 N r:(0<=P N r)%E by apply: sume_ge0=> i _.
have hPB N:(measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (P N))<=((b-a+L)*\sum_(i<N.+1) c i)%:E)%E.
  elim: N=> [|N ih].
    have ->:P 0%N=Fi 0%N by apply/funext=> r; rewrite /P big_ord1.
    by rewrite big_ord1; exact: hUI.
  have ->:((b-a+L)*\sum_(i<N.+2) c i)%:E=
      (((b-a+L)*\sum_(i<N.+1) c i)%:E+((b-a+L)*c N.+1)%:E)%E.
    by rewrite -EFinD big_ord_recr /= mulrDr.
  have hpt r:`]a,b[ r->(P N.+1 r<=P N r+Fi N.+1 r)%E.
    by move=> _; rewrite /P big_ord_recr /=; exact: lexx.
  exact: (@nu_flat_upper_pair_bound R `]a,b[ (P N.+1) (P N) (Fi N.+1) _ _
    hpt (hP0 N) (hFi0 N.+1) ih (hUI N.+1) (ltry _) (ltry _)).
pose G N r:=if `[< `]a,b[ r >] then P N r else 0%E.
have hG0 N r:(0<=G N r)%E by rewrite /G; case: (asboolP _).
have hGinc N1 N2:(N1<=N2)%N->forall r,(G N1 r<=G N2 r)%E.
  move=> hN r; rewrite /G; case: (asboolP _)=> // _.
  have hmono:=@lee_sum_nneg_ord R (Fi^~ r) xpredT (fun k _=>hFi0 k r).
  exact: hmono N1.+1 N2.+1 hN.
have hGB N:(measure_upper_integral L1 (partial_function_total (G N))<=
    ((b-a+L)*B)%:E)%E.
  have:=hPB N.
  rewrite /measure_subset_upper_integral integral_closure_zero_extension_total.
  move=> h; apply: le_trans h _; rewrite lee_fin.
  by apply: ler_wpM2l=> //; exact: hcB.
pose f r:=ereal_sup (range (G^~ r)).
have hsup r:is_extended_real_supremum ((fun N=>G N r) @` setT) (f r).
  split; first by move=> x hx; exact: ereal_sup_ubound.
  by move=> d hd; exact: ge_ereal_sup.
have hfB:=@nonnegative_upper_integral_increasing_bound R R L1
  (lebesgue_scalar_is_measure R) G f ((b-a+L)*B) hG0 hGinc hsup hGB.
have hfin:(measure_upper_integral L1 (partial_function_total f)< +oo)%E.
  exact: le_lt_trans hfB (ltry _).
have hae:=(@measure_finite_upper_integral_consequences R R L1
  (lebesgue_scalar_is_measure R) (partial_function_total f) hfin).2.
rewrite /measure_almost_everywhere_on.
apply: (@measure_null_subset R R L1 (lebesgue_scalar_is_measure R) _ _ _ hae).
move=> r [hr hG]; rewrite /setC /=; move=> [y [ey hy]].
apply: hG.
have e:f r=y by exact: ey.
have hfr0:(0<=f r)%E.
  by apply: le_ereal_sup_tmp; exists (G 0%N r)=> //; exists 0%N.
have hffin:f r\is a fin_num by rewrite ge0_fin_numE // e.
exists (fine (f r))=> N; rewrite fineK //.
apply: le_trans (_:(G N r<=f r)%E); last first.
  by apply: ereal_sup_ubound; exists N.
rewrite /G; case: (asboolP _)=> [_|//].
rewrite /P; have hmono:=@lee_sum_nneg_ord R (Fi^~ r) xpredT (fun k _=>hFi0 k r).
exact: hmono N N.+1 (leqnSn N).
Qed.


Variable m:nat.
Variable Rs:nat->C m.
Hypothesis hRI:forall i,IntgIn K m (Rs i).
Variable hRr:forall i,reprC m (Rs i).
Variable hDr:forall i,reprC m (Rs i.+1-Rs i).

(** Source for [nu_sublevel_gamma]: Federer 4.2.26, p. 427, "the set
    Gamma = {r: sum_(i=1)^oo F^nu_C[(R_(i+1) - R_i) restricted E_r]
    < oo}", with "sum < oo" expressed by bounded partial sums of the
    nonnegative terms.  Definition. *)
Definition nu_sublevel_gamma:set R:=[set r|exists B:R,forall N,
  (\sum_(i<N) Fnu CC m (res u hLip m (Rs i.+1-Rs i) (hDr i) r)<=B%:E)%E].

(** Source for [nu_sublevel_rect]: Federer 4.2.26, p. 427: R_i
    restricted E_r and R_i - R_i restricted E_r belong to R_(m,C)(U),
    since K c Int C (4.1.28).  Supporting lemma. *)
Lemma nu_sublevel_rect i r:
  RectIn CC m (res u hLip m (Rs i) (hRr i) r)/\
  RectIn CC m (Rs i-res u hLip m (Rs i) (hRr i) r).
Proof.
have hRK:RectIn K m (Rs i):=integral_current_is_rectifiable_supported (hRI i).
have h1:=@nu_flat_sublevel_rect_in R h2 n U hU K u hLip CC m (Rs i) (hRr i)
  r hRK (fun x hx _=>hKC hx).
split=> //.
have hRC:RectIn CC m (Rs i).
  apply: (@rectifiable_current_interior_index R h2 n U hU m CC).
    by exists K.
  by move=> x hx; apply: hKC; exact: (rectifiable_current_support hRK).
exact: rectifiable_current_add hRC (rectifiable_current_negate h1).
Qed.

(** Source for [nu_sublevel_gamma_ae]: Federer 4.2.26, p. 427, "we see
    by addition of the inequalities ... that L^1 almost all real numbers
    belong to the set Gamma".  Supporting lemma, on the interval (a,b);
    the instance D_i = R_(i+1) - R_i of [nu_sublevel_series_ae]. *)
Lemma nu_sublevel_gamma_ae (a b:R):
  a<b->(exists B:R,forall N,(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=B%:E)%E)->
  measure_almost_everywhere_on L1 `]a,b[ nu_sublevel_gamma.
Proof.
move=> hab hsum.
apply: (nu_sublevel_series_ae (D:=fun i=>Rs i.+1-Rs i) hDr hab _ hsum).
move=> i; exact: integral_current_add_supported (hRI i.+1)
  (integral_current_negate_supported (hRI i)).
Qed.

Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.

(** Source for [nu_sublevel_mass_limit]: Federer 4.2.26, p. 427, "for
    r in Gamma, liminf g_i(r) >= M^nu(S_r) >= M^nu(T) - M^nu(T - S_r)
    >= M^nu(T) - liminf M(R_i - R_i restricted E_r) = limsup g_i(r),
    hence g_i(r) -> M^nu(S_r) as i -> oo", for any F^nu_C limit S_r of
    R_i restricted E_r.  Supporting lemma: M^nu(S_r) < oo, and the
    limit is stated by eventual bounds on both sides. *)
Lemma nu_sublevel_mass_limit r (S:C m):
  (Mnu m T< +oo)%E->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  IFIn CC m S->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
  (Mnu m S< +oo)%E/\
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (res u hLip m (Rs i) (hRr i) r)<=Mnu m S+e%:E)%E)/\
  (forall t,(t<Mnu m S)%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (res u hLip m (Rs i) (hRr i) r))%E).
Proof.
move=> hMT hRF hRM hS hSlim.
pose g i:=res u hLip m (Rs i) (hRr i) r.
have hopp E (A:C m):Fnu E m (-A)=Fnu E m A.
  exact: (@nu_flat_size_opp R h2 n U hU E nu m A).
have hMT0:=@nu_mass_ge0 R h2 n U hU nu m T.
have hMTfin:Mnu m T\is a fin_num by rewrite ge0_fin_numE.
pose al:=fine (Mnu m T).
have eal:Mnu m T=al%:E by rewrite /al fineK.
have hsplit i:(M m (g i)+M m (Rs i-g i)=M m (Rs i))%E.
  exact: nu_sublevel_mass_split.
have hg0 i:=@current_mass_nonnegative R h2 n m U hU (g i).
have hh0 i:=@current_mass_nonnegative R h2 n m U hU (Rs i-g i).
have hgR i:(M m (g i)<=M m (Rs i))%E.
  by rewrite -(hsplit i) leeDl.
have hhR i:(M m (Rs i-g i)<=M m (Rs i))%E.
  by rewrite -(hsplit i) leeDr.
have [N1 hN1]:=hRM 1 ltr01.
have hlowS:forall t,(t<Mnu m S)%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (g i))%E.
  apply: nu_mass_liminf_lower hS (fun i=>(nu_sublevel_rect i r).1) _.
  move=> e he; have [N hN]:=hSlim e he; exists N=> i hi.
  by rewrite -opprB hopp; exact: hN.
have hSfin:(Mnu m S<=(al+1)%:E)%E.
  apply: nu_mass_le_eventual_bound hlowS _; exists N1=> i hi.
  by apply: le_trans (hgR i) _; rewrite EFinD -eal; exact: hN1.
have hTK':IFIn K m T:=federer_4_2_26_interior_integral_flat hT hTK.
have hKC':smooth_compact_carrier K `<=` smooth_compact_carrier CC.
  by move=> x hx; exact: (norm_domain_interior_member hNX (hKC hx)).
have hTC:IFIn CC m T:=integral_flat_current_compact_monotone hKC' hTK'.
have hTS:IFIn CC m (T-S):=integral_flat_current_subtract_supported hTC hS.
have hlowTS:forall t,(t<Mnu m (T-S))%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (Rs i-g i))%E.
  apply: nu_mass_liminf_lower hTS (fun i=>(nu_sublevel_rect i r).2) _.
  move=> e he.
  have he2:0<e/2 by rewrite divr_gt0.
  have [N2 hN2]:=hRF _ he2; have [N3 hN3]:=hSlim _ he2.
  exists (maxn N2 N3)=> i hi.
  have ->:Rs i-g i-(T-S)=(Rs i-T)+(S-g i).
    by rewrite opprB addrACA [RHS]addrACA [- T + _]addrC.
  apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu CC m _ _) _.
  have hm:=@nu_flat_size_mono R h2 n U hU nu K CC m (Rs i-T) hKC'.
  have h2':(Fnu K m (Rs i-T)<=(e/2)%:E)%E.
    by apply: hN2; exact: leq_trans (leq_maxl _ _) hi.
  have h3:(Fnu CC m (S-g i)<(e/2)%:E)%E.
    by apply: hN3; exact: leq_trans (leq_maxr _ _) hi.
  have ->:e=e/2+e/2 by field.
  by rewrite EFinD; apply: le_lt_trans (leeD (le_trans hm h2') (lexx _)) _;
    rewrite lteD2lE.
have hTSfin:(Mnu m (T-S)<=(al+1)%:E)%E.
  apply: nu_mass_le_eventual_bound hlowTS _; exists N1=> i hi.
  by apply: le_trans (hhR i) _; rewrite EFinD -eal; exact: hN1.
have hS0:=@nu_mass_ge0 R h2 n U hU nu m S.
have hTS0:=@nu_mass_ge0 R h2 n U hU nu m (T-S).
have hSf:Mnu m S\is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hSfin) ?ltry.
have hTSf:Mnu m (T-S)\is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hTSfin) ?ltry.
pose si:=fine (Mnu m S); pose ta:=fine (Mnu m (T-S)).
have esi:Mnu m S=si%:E by rewrite /si fineK.
have eta:Mnu m (T-S)=ta%:E by rewrite /ta fineK.
have hsub:(Mnu m T<=Mnu m S+Mnu m (T-S))%E.
  have ->:T=S+(T-S) by rewrite addrC subrK.
  rewrite addrC subrK.
  have hSG:GIF m S by exists CC.
  have hTSG:GIF m (T-S) by exists CC.
  have:=@federer_4_2_26_mass_subadditive R h2 n U hU nu m S (T-S) hSG hTSG.
  by rewrite addrC subrK.
rewrite eal esi eta -EFinD lee_fin in hsub.
split; first by rewrite esi ltry.
split; last exact: hlowS.
move=> e he.
have he3:0<e/3 by rewrite divr_gt0.
have [N2 hN2]:=hRM _ he3.
have hlt:((ta-e/3)%:E<Mnu m (T-S))%E by rewrite eta lte_fin; lra.
have [N3 hN3]:=hlowTS _ hlt.
exists (maxn N2 N3)=> i hi.
have hi2:(N2<=i)%N by exact: leq_trans (leq_maxl _ _) hi.
have hi3:(N3<=i)%N by exact: leq_trans (leq_maxr _ _) hi.
have hRi:=hN2 _ hi2; have hhi:=hN3 _ hi3.
have hgf:M m (g i)\is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans (hgR i) _.
  by apply: le_lt_trans hRi _; rewrite eal -EFinD ltry.
have hhf:M m (Rs i-g i)\is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans (hhR i) _.
  by apply: le_lt_trans hRi _; rewrite eal -EFinD ltry.
rewrite -(hsplit i) eal in hRi.
rewrite -(fineK hgf) -(fineK hhf) -EFinD -EFinD lee_fin in hRi.
rewrite -(fineK hhf) lte_fin in hhi.
rewrite -(fineK hgf) esi -EFinD lee_fin.
lra.
Qed.

(** Source for [federer_4_2_26_sublevel_limits]: Federer 4.2.26,
    p. 427: for T in F_m(U) with M^nu(T) < oo, an approximating sequence
    R_i (as in [federer_4_2_26_mass_approximating_sequence], p. 426),
    C compact with K c Int C, u Lipschitzian, E_r = {x: u(x) <= r} and
    a < inf u(K) <= sup u(K) < b, "L^1 almost all real numbers belong
    to the set Gamma", "For each r in Gamma we select a current S_r in
    F_(m,C)(U) with lim_(i -> oo) F^nu_C(S_r - R_i restricted E_r) = 0"
    and "g_i(r) -> M^nu(S_r) as i -> oo" with g_i(r) = M(R_i restricted
    E_r).  Direct formalisation; the almost-everywhere assertion is
    stated on (a,b), "sum < oo" is bounded partial sums, the limits are
    stated by epsilon and N.  The representability witnesses hRr, hDr
    of R_i and R_(i+1) - R_i are arbitrary (the restriction does not
    depend on them).  The lower limit hypothesis on M(R_i) is not
    needed. *)
Theorem federer_4_2_26_sublevel_limits (a b:R):
  (Mnu m T< +oo)%E->
  (exists B:R,forall N,(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=B%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  (forall x,smooth_compact_carrier K x->a<u x<b)->a<b->
  measure_almost_everywhere_on L1 `]a,b[ nu_sublevel_gamma/\
  forall r,nu_sublevel_gamma r->exists S:C m,IFIn CC m S/\
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)/\
    (Mnu m S< +oo)%E/\
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (M m (res u hLip m (Rs i) (hRr i) r)<=Mnu m S+e%:E)%E)/\
    (forall t,(t<Mnu m S)%E->exists N:nat,forall i,(N<=i)%N->
      (t<M m (res u hLip m (Rs i) (hRr i) r))%E).
Proof.
move=> hMT hsum hRF hRM _ hab.
split; first exact: nu_sublevel_gamma_ae hab hsum.
move=> r [B hB].
pose Y i:=res u hLip m (Rs i) (hRr i) r.
have hY i:IFIn CC m (Y i).
  exact: rectifiable_current_is_integral_flat_supported
    (nu_sublevel_rect i r).1.
have hYfin i:(M m (Y i)< +oo)%E.
  exact: rectifiable_current_finite_mass (nu_sublevel_rect i r).1.
have hDfin i:(M m (Rs i.+1-Rs i)< +oo)%E.
  apply: rectifiable_current_finite_mass.
  exact: integral_current_is_rectifiable_supported
    (integral_current_add_supported (hRI i.+1)
      (integral_current_negate_supported (hRI i))).
have hRfin i:(M m (Rs i)< +oo)%E.
  exact: rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (hRI i)).
have hlin i:res u hLip m (Rs i.+1-Rs i) (hDr i) r=Y i.+1-Y i.
  have hNR:reprC m ((-1)*:Rs i+Rs i.+1).
    by rewrite scaleN1r addrC; exact: hDr.
  have hNM:(M m ((-1)*:Rs i+Rs i.+1)< +oo)%E.
    by rewrite scaleN1r addrC; exact: hDfin.
  have e1:=@nu_flat_sublevel_linear R h2 n U hU u hLip m (-1) (Rs i)
    (Rs i.+1) (hRr i) (hRr i.+1) hNR r (hRfin i) (hRfin i.+1) hNM.
  have eq:Rs i.+1-Rs i=(-1)*:Rs i+Rs i.+1 by rewrite scaleN1r addrC.
  have e2:=@nu_flat_sublevel_congr R h2 n U hU u hLip m _ _ (hDr i) hNR r eq.
  by rewrite e2 e1 scaleN1r addrC.
have hYsum:exists B:R,forall N,
    (\sum_(i<N) Fnu CC m (Y i.+1-Y i)<=B%:E)%E.
  by exists B=> N; under eq_bigr do rewrite -hlin; exact: hB.
have [S [hS hSlim]]:=nu_flat_series_limit hY hYsum.
have [hSf [hup hlow]]:=nu_sublevel_mass_limit hMT hRF hRM hS hSlim.
by exists S.
Qed.

End NuSublevelLimit.
