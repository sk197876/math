(** Federer (1969), 4.3.2 (5), pp. 438-439: the Lebesgue-point limit
    for the slices.

    "(5) If K is a Lipschitz neighborhood retract in U, then the
    function mapping y onto <T,f,y> is L^n summable, with respect to
    the norm F_K on F_(m-n,K)(U), and
      F_K(<T,f,y> - T restricted f^# [B(y,rho) ^ Omega]/[alpha(n)
      rho^n]) <= integral_(B(y,rho)) F_K[<T,f,y> - <T,f,z>] dL^n z /
      [alpha(n) rho^n] -> 0
    as rho -> 0+ for L^n almost all y."  Proof, p. 439: "To complete
    the proof of (5) we apply 2.9.9 with Y and f replaced by
    F_(m-n,K)(U) and <T,f,.>, noting that (1) and 2.4.12 imply
    T restricted f^# [B(y,rho) ^ Omega] = integral_(B(y,rho)) <T,f,z>
    dL^n z."

    Recorded proof details: the Bochner integral of 2.4.12 is used only
    through its values on test forms psi with F_K(psi) <= 1, which are
    given by (1) with Phi the characteristic function of B(y,rho); the
    inequality then follows from |Z(psi)| <= F_K(Z) and the definition
    of F_K as a supremum (4.1.12).  2.9.9 is applied to a representative
    g of <T,f,.> with values in F_(m-n,K)(U) (equal to <T,f,y> for L^n
    almost all y); the integrals of z |-> F_K(<T,f,y> - <T,f,z>) and of
    z |-> F_K(g(z) - g(y)) agree for such y.

    Divergence: the summability is stated for the representative g
    (exists g, g = <T,f,.> almost everywhere, g measurable, integral of
    F_K o g finite and <= Lip(f|K)^n F_K(T)); the limit "-> 0" is stated
    as: for every e > 0 there is d > 0 such that the quotient is < e
    for 0 < rho < d. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms CurrentFlatFormSeminormLaws
  CurrentDomain CurrentSpaces CurrentFlatNorm CurrentFlatDualSeminormUP
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  ExtendedSupremumUP CurrentPointEvaluation FlatCurrentsUP
  FlatCurrentSpaces SmoothCompactSet SmoothTestSpaces LipschitzUP
  LipschitzNeighbourhoodRetractUP
  FlatCurrentNeighbourhoodRetractSeparability MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialZeroExtension PartialExtendedOrderLoci
  MeasurableFunctionUP MeasurableDistanceTo MetricClosedBalls
  TopologicalBorel ExtendedRealOrderTopology MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralComparison
  MeasureIntegralAlmostEquality MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic CharacteristicFunctionUP
  MeasureCharacteristicIntegral EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanBallVolume
  CenteredBallRelations CoveringFamilyUP MeasureDerivationContext
  MeasureLebesgueSet
  NormedLebesguePoints BallIntegralQuotientLimitUP
  CoveringBallIntegralQuotientLimit CurrentLipschitzLebesgueActionLebesguePoints
  MapSliceBallForm MapSliceDefinition MapSliceImage MapSliceCurrent
  SlicePropertiesIntegral SlicePropertiesRestriction
  SlicePropertiesFlatSeparable SlicePropertiesFlatSummable.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceFlatLebesgue.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d T:=(@current_flat_norm R h2 N d U hU K T).
Local Notation slice T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation quot T hT y r:=
  (@map_slice_ball_quotient R h2 N n k U hU f hLocal T hT y r).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Vr:=(@centered_closed_ball_relation R [the metricType R of YT]).
Local Notation FS:=(@flat_current_space R h2 N k U hU K).
Local Notation inc:=(@flat_current_inclusion R h2 N k U hU K).
Local Notation NF:=(@flat_current_norm R h2 N k U hU K).
Local Notation hNF:=(@flat_current_norm_is_norm R h2 N k U hU K).
Local Notation FT:=(real_norm_metric_space hNF).

Variable T:C (k+n).
Hypothesis hTK:FlatK (k+n) T.
Hypothesis hT:flat (k+n) T.
Hypothesis hRet:@is_metric_lipschitz_neighbourhood_retract R XT U
  (smooth_compact_carrier K).
Local Notation g:=(@slice_flat_choice R h2 N n k U hU K f hLocal T hT).
Local Notation hgv:=
  (@slice_flat_choice_value R h2 N n k U hU K f hLocal L hLeast T hTK hT).
Local Notation hgm:=(@slice_flat_choice_measurable R h2 N n k U hU K f
  hLocal L hLeast T hTK hT hRet).
Local Notation dist y:=
  (partial_function_total (fun z=>(NF (g z-g y))%:E:extended_real_line R)).

(** Source for [slice_value_sub]: (A - B)(psi) = A(psi) - B(psi),
    4.1.1, p. 345, used in Federer 4.3.2, p. 439.  Supporting lemma
    (over abstract currents: rewriting the evaluation inside larger
    terms is slow). *)
Lemma slice_value_sub (A B:C k) (psi:DT k):
  value k (A-B) psi=value k A psi-value k B psi.
Proof. by rewrite -!current_point_evaluation_values linearB. Qed.

(** Source for [slice_flat_value_difference]: <T,f,y>(psi) -
    <T,f,z>(psi) = (g(y) - g(z))(psi) <= F_K(g(z) - g(y)) for F_K(psi)
    <= 1, Federer 4.3.2, p. 439, with 4.1.12, p. 367.  Supporting
    lemma. *)
Lemma slice_flat_value_difference (y z:Y) (psi:DT k):
  inc (g y)=slice T hT y->inc (g z)=slice T hT z->
  @current_flat_test_seminorm R h2 N k U hU K psi<=1->
  value k (slice T hT y) psi-value k (slice T hT z) psi<=NF (g z-g y).
Proof.
move=>hy hz hpsi.
have e:value k (slice T hT y) psi-value k (slice T hT z) psi=
    value k (inc (g y-g z)) psi.
  have hinc:inc (g y-g z)=inc (g y)-inc (g z) by exact:linearB.
  by rewrite -hy -hz hinc slice_value_sub.
rewrite e (real_seminorm_subtract hNF.1);apply:(le_trans (ler_norm _)).
rewrite -lee_fin -flat_current_norm_value.
exact:(current_flat_dual_unit_absolute (value k (inc (g y-g z))) hpsi).
Qed.

(** Source for [slice_flat_quotient_bound]: "F_K(<T,f,y> - T
    restricted f^# [B(y,rho) ^ Omega]/[alpha(n) rho^n]) <=
    integral_(B(y,rho)) F_K[<T,f,y> - <T,f,z>] dL^n z/[alpha(n)
    rho^n]", Federer 4.3.2 (5), p. 438, by (1) with Phi the
    characteristic function of B(y,rho) (p. 439).  Direct formalisation
    for the representative g at a point y with g(y) = <T,f,y>. *)
Lemma slice_flat_quotient_bound (y:Y) (r J:R):0<r->inc (g y)=slice T hT y->
  is_measure_subset_integral Leb (ball y r) (dist y) J%:E->
  (FK k (slice T hT y-quot T hT y r)<=(J/(alpha*r^+n))%:E)%E.
Proof.
move=>hr hy hJ.
have hA:0<alpha*r^+n.
  by rewrite mulr_gt0// ?exprn_gt0//;exact:(euclidean_unit_ball_volumeE R n).2.
have hBor:borel_set (ball y r).
  apply:closed_borel_set.
  exact:(@metric_closed_ball_closed R [the metricType R of YT] y r).
have hB:measure_measurable Leb (ball y r).
  exact:euclidean_distribution_measure_borel hBor.
pose s:=@slice_indicator R n (ball y r).
have hs:is_characteristic_function (ball y r) s.
  by split=>z hz;rewrite /s /slice_indicator;case:pselect.
have hind:=measure_characteristic_integral hLeb hs hB.
rewrite (map_slice_ball_volume y (ltW hr)) in hind.
have hE:@slice_scalar_volume_form R h2 n s=@map_slice_ball_form R h2 n y r.
  apply:funext=>z.
  rewrite /map_slice_ball_form /slice_scalar_volume_form /s /slice_indicator.
  by case:(pselect (ball y r z))=>hz;rewrite ?scale1r ?scale0r.
apply:(extended_supremum_least
  (@CurrentFlatDualSeminorm.laws R h2 N k U hU K
    (value k (slice T hT y-quot T hT y r))))=>a [psi [hpsi <-]].
rewrite lee_fin.
pose c:=value k (slice T hT y) psi.
have h1:=federer_4_3_2_1 hLocal hT psi (slice_indicator_bounded_baire hBor).
rewrite -/s hE in h1.
have h0:=real_total_integral_scale hLeb c hind.
have hsub:=real_total_integral_subtract hLeb h0 h1.
have hle:((c*(alpha*r^+n)-value k (contraction T hT
    (@map_slice_ball_form R h2 n y r)) psi)%:E<=J%:E)%E.
  apply:(measure_integral_monotone hLeb hsub hJ).
  apply:(measure_almost_everywhere_mono hLeb _ hgv)=>z hz.
  case:(pselect (ball y r z))=>hzB.
    exists ((c*s z-s z*value k (slice T hT z) psi)%:E),
      ((NF (g z-g y))%:E);split;first exact/real_total_integrand_graph.
    split;first exact/(@partial_function_zero_extension_on _ _ 0%E _ _ z _
      hzB).
    rewrite /s /slice_indicator;case:pselect=>hz';last by case:(hz' hzB).
    rewrite mulr1 mul1r lee_fin.
    exact:(slice_flat_value_difference hy hz hpsi).
  exists ((c*s z-s z*value k (slice T hT z) psi)%:E),0%E;split.
    exact/real_total_integrand_graph.
  split;first by apply/partial_function_zero_extension_graph;right.
  rewrite /s /slice_indicator;case:pselect=>hz';first by case:(hzB hz').
  by rewrite mulr0 mul0r subrr.
rewrite lee_fin in hle.
have hv:value k (slice T hT y-quot T hT y r) psi=
    c-(alpha*r^+n)^-1*value k (contraction T hT
      (@map_slice_ball_form R h2 n y r)) psi.
  by rewrite slice_value_sub /map_slice_ball_quotient current_value_scale.
rewrite hv ler_pdivlMr // mulrBl mulrAC mulVf ?mul1r //;last exact:lt0r_neq0.
Qed.

(** Source for [slice_flat_lebesgue_points]: "we apply 2.9.9 with Y
    and f replaced by F_(m-n,K)(U) and <T,f,.>", Federer 4.3.2, p. 439:
    for L^n almost all y, integral_(B(y,rho)) F_K(g(z) - g(y)) dL^n z /
    [alpha(n) rho^n] -> 0 as rho -> 0+.  Supporting lemma. *)
Lemma slice_flat_lebesgue_points:
  measure_almost_everywhere Leb [set y|forall e,0<e->exists d,0<d /\
    forall r J,0<r->r<d->
      is_measure_subset_integral Leb (ball y r) (dist y) J%:E->
      J/(alpha*r^+n)<e].
Proof.
have[D [hDc hDd]]:=flat_current_neighbourhood_retract_separable h2 k hU hRet.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hloc:forall A,
    @metric_set_bounded R [the metricType R of YT] A->
    measure_measurable Leb A->exists a:R,
    is_measure_subset_integral Leb A (partial_function_postcompose
      (partial_function_total g)
      (fun v=>((NF v)%:E:extended_real_line R))) a%:E.
  move=>A _ hA;rewrite slice_total_postcompose.
  exact:(@slice_flat_norm_subset_integral R h2 N n k U hU K f hLocal L hLeast
    T hTK hT hRet A hA).
have hLs:=@federer_2_9_9 R [the metricType R of YT] FS NF hNF Leb Vr
  (partial_function_total g) D hCtx hgm hDc hDd hloc.
apply:(measure_almost_everywhere_mono hLeb _ hLs)=>y [a [/= hya hlim]].
rewrite -hya in hlim.
have hmass:forall r,0<r->exists mass:R,Leb (ball y r)=mass%:E /\ 0<mass.
  move=>r hr;exists (alpha*r^+n);split.
    exact:map_slice_ball_volume (ltW hr).
  by rewrite mulr_gt0// ?exprn_gt0//;exact:(euclidean_unit_ball_volumeE R n).2.
have hint:forall r,0<r->exists J:R,is_measure_subset_integral Leb (ball y r)
    (partial_distance_to (partial_function_total g) (g y)) J%:E.
  move=>r hr;rewrite /partial_distance_to slice_total_postcompose.
  exact:(@slice_flat_ball_distance R h2 N n k U hU K f hLocal L hLeast
    T hTK hT hRet y r (g y) (ltW hr)).
have hq:=covering_ball_integral_quotient_limit hmass hint hlim.
move=>e he;have[d [hd hD]]:=hq e he;exists d;split=>// r J hr hrd hJ.
have[J' [mass [hm [hm0 [hJ' hlt]]]]]:=hD r hr hrd.
rewrite /partial_distance_to slice_total_postcompose in hJ'.
have eJ:J'=J.
  by apply/eqP;rewrite -eqe;apply/eqP;exact:(measure_integral_unique hJ' hJ).
have em:mass=alpha*r^+n.
  apply/eqP;rewrite -eqe -hm;apply/eqP.
  exact:map_slice_ball_volume (ltW hr).
rewrite -eJ -em;move:hlt;rewrite subr0=>hlt.
exact:(le_lt_trans (ler_norm _) hlt).
Qed.

(** Source for [slice_flat_integrand_transfer]: for y with g(y) =
    <T,f,y>, the integrands F_K(g(z) - g(y)) and F_K[<T,f,y> -
    <T,f,z>] of Federer 4.3.2 (5), p. 438, agree for L^n almost all z,
    hence have the same integrals (2.4.4).  Supporting lemma. *)
Lemma slice_flat_integrand_transfer (y:Y) (A:set Y) (a : \bar R):
  inc (g y)=slice T hT y->
  is_measure_subset_integral Leb A (dist y) a->
  is_measure_subset_integral Leb A (partial_function_total
    (fun z=>FK k (slice T hT y-slice T hT z))) a.
Proof.
move=>hy ha;apply:(measure_integral_almost_equal hLeb ha).
apply:(measure_almost_everywhere_mono hLeb _ hgv)=>z hz.
case:(pselect (A z))=>hzA.
  exists ((NF (g z-g y))%:E);split.
    exact/(@partial_function_zero_extension_on _ _ 0%E _ _ z _ hzA).
  apply/(@partial_function_zero_extension_on _ _ 0%E _ _ z _ hzA).
  rewrite /= -hy -hz (real_seminorm_subtract hNF.1) -flat_current_norm_value.
  by rewrite linearB.
exists 0%E;split;by apply/partial_function_zero_extension_graph;right.
Qed.

End SliceFlatLebesgue.
