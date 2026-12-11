(** Federer (1969), 4.2.26, p. 427: "spt ||T||^nu = spt^nu(T)", the
    inclusion spt^nu(T) c spt ||T||^nu (the converse of
    [federer_4_2_26_weak_variation_support]) and the equality.  Proof
    detail supplied (Federer gives none): if x is not in spt ||T||^nu,
    then ||T||^nu vanishes on a ball about x; for u = |. - x| (clamped)
    and r in Delta small, the F^nu_C limit S_r of R_i restricted E_r
    has M^nu(S_r) = ||T||^nu(E_r) = 0 (p. 428), so T = T - S_r mod nu,
    and T - S_r is the F^nu_C limit of R_i restricted {u > r}, which
    are supported in {u >= r}; by the argument of p. 425
    ([nu_flat_limit_localised]) T is congruent modulo nu to a chain
    supported away from x. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic MetricLipschitzComposition
  MetricLocalLipschitzContinuity MetricClosedBalls
  AdmissibleDeformationRectifiableLocal SmoothCompactSet
  SmoothCompactNeighbourhoods FiniteCoordinates CurrentDomain
  CurrentDomainGeometry SubtypeCompactHausdorff IsotropyGroupTopology
  FunctionalSupportUP CurrentSpaces CurrentSupportGeometry
  CurrentPointEvaluation CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP
  NormalisedCurrentSealed NormalCurrentsUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  IntegralCurrentMonotone IntegralCurrentUnionInclusions IntegralCurrentNegate
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuInterior
  FlatChainsModNuRepresentative FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuBoundaryApprox
  FlatChainsModNuWeakVariation FlatChainsModNuVariationUnique
  FlatChainsModNuVariationTotal FlatChainsModNuVariationMeasure
  FlatChainsModNuVariationSubadditive FlatChainsModNuVariationSupport
  FlatChainsModNuSplit FlatChainsModNuSublevelLimit
  FlatChainsModNuSublevelDelta FlatChainsModNuSublevelSplits
  FlatChainsModNuSupportLimit FlatChainsModNuSupportGeometry.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  RadonMeasureUP CompactSupportFunctionUP CompactOpenContentUP
  CompactSupportDaniellSupport ExtendedRealBoundsUP
  MonotoneDaniellIntegralUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_clamp_annulus]: Federer 4.2.26, p. 427, "E_r = {x:
    u(x) <= r}", for u the clamped distance |. - x0| used in the proof
    of "spt ||T||^nu = spt^nu(T)"; supporting lemma: for 0 < t <= 1/4
    and t < r < 3t/2, clamp_t(y) <= r implies y <= 2t, and r <=
    clamp_t(y) implies t <= y. *)
Lemma nu_clamp_annulus (R:realType) (t r y:R):0<t->t<=1/4->t<r->r<t+t/2->
  (nu_clamp t y<=r->y<=2*t)/\(r<=nu_clamp t y->t<=y).
Proof.
move=>ht0 ht1 hr1 hr2; rewrite /nu_clamp; split.
  case: ifPn=>h1 hz; first lra.
  by move: hz; case: ifPn=>h2 hz; lra.
case: ifPn=>h1 hry; first lra.
move: hry; case: ifPn=>h2 hry; first lra.
by rewrite -ltNge in h2; lra.
Qed.

(** Source for [nu_quarter_sum]: Federer 4.2.26, p. 427 (the limit
    "lim F^nu_C(S_r - R_i restricted E_r) = 0"); arithmetic supporting
    lemma: e/4 + e/4 < e for e > 0. *)
Lemma nu_quarter_sum (R:realType) (e:R):0<e->e/4+e/4<e.
Proof. by move=>he; lra. Qed.

Section NuSupportEqual.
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
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

(** Source for [nu_variation_daniell_null]: Federer 4.2.26, p. 427,
    "spt ||T||^nu = spt^nu(T)", with spt ||T||^nu the support of the
    Daniell integral (2.5.14, p. 108); supporting lemma: an open set W
    of U on which ||T||^nu(f) = 0 for every f in K(U) with spt f c W
    has ||T||^nu(W) = 0 (2.5.14: the measure of an open set is the
    supremum of these values). *)
Lemma nu_variation_daniell_null (K:Index) m (T:C m) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)) (W:set UT):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->open W->
  (forall f,compactly_supported_continuous_functions f->
    real_function_support f `<=` W->nu_weak_variation_limit hRr f=0)->
  nuvar m T W=0%E.
Proof.
move=>hT hTK happ hMT hW hW0.
rewrite (nu_variationE hRr hT hMT hTK happ).
have hh:hausdorff_space UT:=set_type_hausdorff (@metric_hausdorff R XT).
have hl:locally_compact [set:UT]:=current_domain_locally_compact hU.
have hA:=nu_weak_variation_daniell hRr hT hTK happ hMT.
have hs:=compact_daniell_radon_measure_open hh hl hA hW.
have [hm _]:=compact_daniell_radon_measureP hh hl hA.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: (extended_real_supremum_least hs)=>c [f [hf ->]].
by rewrite (hW0 f hf.1 hf.2.2).
Qed.

(** Source for [nu_sublevel_complement_support]: Federer 4.2.26,
    p. 427, "E_r = {x: u(x) <= r}" and p. 428, "||R_i|| - ||R_i
    restricted E_r|| = ||R_i - R_i restricted E_r||"; supporting
    lemma: R - R restricted E_r vanishes on the open set {u < r}
    (4.1.7), hence spt(R - R restricted E_r) c {u >= r}. *)
Lemma nu_sublevel_complement_support (u:X->R)
    (hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u) m
    (P:C m) (hP:reprC m P) (r:R):
  spt m (P-res u hLip m P hP r) `<=` [set y|r<=u y].
Proof.
move=>y [_ hno]; rewrite /= leNgt; apply/negP=>hlt; apply: hno.
exists [set z|u z<r]; split; last exact: hlt.
split.
  exact: ((@continuousP XT (real_line_metric R) _).1 (hcont hLip) _
    (@open_lt R r)).
move=>f hf.
have hlin (A B:C m):@current_value R h2 n U hU m (A-B) f=
    @current_value R h2 n U hU m A f-@current_value R h2 n U hU m B f.
  change (current_point_evaluation f (A-B)=
    current_point_evaluation f A-current_point_evaluation f B).
  exact: linearB.
rewrite hlin.
rewrite (@current_measurable_restriction_test_inside R h2 n m U hU P hP _ _ f).
  by rewrite subrr.
move=>z hz; rewrite /current_slice_closed_sublevel /=.
exact: ltW (hf _ hz).
Qed.

(** Source for [federer_4_2_26_weak_variation_support_converse]:
    Federer 4.2.26, p. 427, "spt ||T||^nu = spt^nu(T)", the inclusion
    spt^nu(T) c spt ||T||^nu.  Direct formalisation (the hypotheses
    are those of [federer_4_2_26_weak_variation_support]).  Proof
    detail supplied: for x outside spt ||T||^nu, ||T||^nu(B) = 0 for a
    ball B about x ([nu_variation_daniell_null]); with u =
    clamp(|. - x0|) and r in Delta (p. 428,
    [federer_4_2_26_sublevel_delta]) with rho < r < 3 rho/2, S_r
    witnesses that E_r splits T, so ||S_r||^nu(E_r) = ||T||^nu(E_r) =
    0 = ||S_r||^nu(U ~ E_r), M^nu(S_r) = 0 and T = T - S_r mod nu; T -
    S_r is the F^nu_C limit of R_i - R_i restricted E_r, supported in
    C cap {|. - x| >= rho} ([nu_sublevel_complement_support]), hence
    congruent to a chain supported in a compact H not containing x
    ([nu_flat_limit_localised], [nu_annulus_indices]). *)
Theorem federer_4_2_26_weak_variation_support_converse (K:Index) m (T:C m)
    (Rs:nat->C m) (hRr:forall i,reprC m (Rs i)):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  [set x:UT|@nu_support R h2 n U hU nu m T (set_val x)] `<=`
    compact_support_daniell_support (nu_weak_variation_limit hRr).
Proof.
move=>hT hTK happ hMT x hx; apply: contrapT=>hnx.
have hB:(\bigcup_(W in [set W|open W/\forall f,
    compactly_supported_continuous_functions f->
    real_function_support f `<=` W->nu_weak_variation_limit hRr f=0]) W) x.
  by apply: contrapT=>h; exact: hnx h.
have [W [hWo hW0] hxW]:=hB.
have hW:=nu_variation_daniell_null hT hTK happ hMT hWo hW0.
have [W' hW' eW]:=hWo.
have hxW':W' (set_val x) by rewrite -eW in hxW.
have [d0 [hd0 hball]]:=open_set_small_closed_balls hW' hxW'.
pose rho:=Num.min d0 1/4.
have hm0:0<Num.min d0 1 by rewrite lt_min hd0 ltr01.
have hm1:Num.min d0 1<=1 by rewrite ge_min lexx orbT.
have hm2:Num.min d0 1<=d0 by rewrite ge_min lexx.
have hrho:0<rho by rewrite /rho divr_gt0.
pose u y:=nu_clamp rho (NX (y-set_val x)).
have hv:@is_metric_lipschitz R XT (real_line_metric R) setT u.
  exact: (metric_lipschitz_whole_composite (nu_distance_lipschitz (set_val x))
    (nu_clamp_lipschitz rho)).
have [hRI [hsum [hRF [hRM _]]]]:=happ.
have [CC hKC]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have [E hCE]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU CC.
have hDr i:reprC m (Rs i.+1-Rs i).
  exact: (integral_current_normal_supported (integral_current_add_supported
    (hRI i.+1) (integral_current_negate_supported (hRI i)))).1.1.1.
have hab y:smooth_compact_carrier K y->rho-2<u y<rho+2.
  by move=>_; exact: nu_clamp_bounds.
have hlt:rho-2<rho+2 by lra.
have [hae hDS]:=federer_4_2_26_sublevel_delta hv hKC hRI hRr hDr hT hTK hMT
  hsum hRF hRM hab hlt.
have hrho1:rho<=1/4 by rewrite /rho; lra.
have hrho2:4*rho<=d0 by rewrite /rho; lra.
have ha1:rho-2<=rho by lra.
have ha2:rho+rho/2<=rho+2 by lra.
have ha3:0<rho/2 by lra.
have [r [/andP[hr1 hr2] hrD]]:=nu_ae_point_in_interval hae ha1 ha2 ha3.
have [S [hSC [hSlim [hsplit _]]]]:=hDS r hrD.
have hEW:[set z:UT|u (set_val z)<=r] `<=` W.
  move=>z hz; rewrite -eW /=.
  apply: (hball (2*rho)); first lra.
  rewrite /metric_closed_ball /= real_norm_metric_distanceE.
  rewrite (real_seminorm_subtract hNX.1).
  exact: (@nu_clamp_annulus R rho r (NX (set_val z-set_val x)) hrho hrho1
    hr1 hr2).1 hz.
have hmT:=(nu_variation_total hT hMT).1.
have hTE:nuvar m T [set z:UT|u (set_val z)<=r]=0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hmT) andbT -hW.
  exact: (measure_mono hmT hEW).
have [hGS [hMS [hsum' [hSc hTSa]]]]:=hsplit.
have hSE:nuvar m S [set z:UT|u (set_val z)<=r]=0%E.
  have:=hsum' [set z:UT|u (set_val z)<=r].
  by rewrite hTE hTSa adde0=><-.
have [hmS [_ htS]]:=nu_variation_total hGS hMS.
have hMS0:Mnu m S=0%E.
  rewrite -htS; have h0:=measure_null_union hmS hSE hSc.
  by rewrite setUv in h0.
have hSCE y:spt m S y->Int (smooth_compact_carrier E) y.
  by move=>hy; apply: hCE; exact: (nu_flat_support_in hSC) y hy.
have hTS:Cong m T (T-S).
  exists E; have ->:T-(T-S)=S by rewrite opprB addrC subrK.
  apply/eqP; rewrite eq_le (@nu_flat_size_nonnegative R h2 n U hU E nu m).
  rewrite andbT -hMS0.
  exact: (@federer_4_2_26_mass_flat_le R h2 n U hU nu E m S hGS hSCE).
have [G [H [b [eG [hGH [hb [hDist hHx]]]]]]]:=
  @nu_annulus_indices R n U hU CC (set_val x) rho hrho.
pose Q i:=res u hv m (Rs i) (hRr i) r.
have hKCC:smooth_compact_carrier K `<=` smooth_compact_carrier CC.
  by move=>y hy; exact: (norm_domain_interior_member hNX (hKC y hy)).
have hTCC:IFIn CC m T.
  apply: (federer_4_2_26_interior_integral_flat hT)=>y hy.
  exact: hKC y (norm_domain_interior_member hNX (hTK y hy)).
have hTSC:IFIn CC m (T-S) by exact: integral_flat_current_subtract_supported.
have hYC i:IFIn CC m (Rs i-Q i).
  exact: rectifiable_current_is_integral_flat_supported
    (nu_sublevel_rect hv hKC hRI hRr i r).2.
have hYG i:spt m (Rs i-Q i) `<=` smooth_compact_carrier G.
  move=>y hy; rewrite eG; split.
    exact: (nu_flat_support_in (hYC i)) y hy.
  have hry:=@nu_sublevel_complement_support u hv m (Rs i) (hRr i) r y hy.
  exact: (@nu_clamp_annulus R rho r (NX (y-set_val x)) hrho hrho1 hr1
    hr2).2 hry.
have hlim e:0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m ((T-S)-(Rs i-Q i))<e%:E)%E.
  move=>he; have he4:0<e/4 by rewrite divr_gt0.
  have [N1 hN1]:=hRF _ he4.
  have [N2 hN2]:=hSlim _ he4.
  exists (maxn N1 N2)=>i hi.
  have e1:(T-S)-(Rs i-Q i)= -(Rs i-T)+-(S-Q i).
    by rewrite !opprB addrACA [RHS]addrACA; congr (_+_); exact: addrC.
  rewrite e1; apply: le_lt_trans
    (@nu_flat_size_add_any R h2 n U hU nu CC m _ _) _.
  rewrite !(@nu_flat_size_opp R h2 n U hU CC nu m).
  have h1:(Fnu CC m (Rs i-T)<=(e/4)%:E)%E.
    apply: le_trans (@nu_flat_size_mono R h2 n U hU nu K CC m _ hKCC) _.
    exact: hN1 i (leq_trans (leq_maxl N1 N2) hi).
  have h2':(Fnu CC m (S-Q i)<=(e/4)%:E)%E.
    exact: ltW (hN2 i (leq_trans (leq_maxr N1 N2) hi)).
  apply: le_lt_trans (leeD h1 h2') _.
  by rewrite -EFinD lte_fin; exact: nu_quarter_sum.
have [S' [hS'H hS'C]]:=nu_flat_limit_localised hTSC hYC hYG hGH hb hDist hlim.
have hTS':Cong m T S' by exact: (nu_congruent_trans hTS hS'C).
have hGS':GIF m S' by exists H.
have hsx:=hx S' hGS' (nu_congruent_sym hTS').
exact: hHx ((nu_flat_support_in hS'H) _ hsx).
Qed.

(** Source for [federer_4_2_26_weak_variation_support_eq]: Federer
    4.2.26, p. 427, "spt ||T||^nu = spt^nu(T)".  Direct formalisation
    (hypotheses as in [federer_4_2_26_weak_variation_support]): the
    two inclusions [federer_4_2_26_weak_variation_support] (agent NU8)
    and [federer_4_2_26_weak_variation_support_converse]. *)
Theorem federer_4_2_26_weak_variation_support_eq (K:Index) m (T:C m)
    (Rs:nat->C m) (hRr:forall i,reprC m (Rs i)):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  compact_support_daniell_support (nu_weak_variation_limit hRr)=
    [set x:UT|@nu_support R h2 n U hU nu m T (set_val x)].
Proof.
move=>hT hTK happ hMT; apply/seteqP; split.
  exact: (federer_4_2_26_weak_variation_support hT hTK happ hMT).
exact: (federer_4_2_26_weak_variation_support_converse hT hTK happ hMT).
Qed.

End NuSupportEqual.
