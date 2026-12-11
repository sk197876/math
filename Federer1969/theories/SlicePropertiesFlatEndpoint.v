(** Federer (1969), 4.3.2 (5), p. 438: endpoint.

    "(5) If K is a Lipschitz neighborhood retract in U, then the
    function mapping y onto <T,f,y> is L^n summable, with respect to
    the norm F_K on F_(m-n,K)(U), and
      F_K(<T,f,y> - T restricted f^# [B(y,rho) ^ Omega]/[alpha(n)
      rho^n]) <= integral_(B(y,rho)) F_K[<T,f,y> - <T,f,z>] dL^n z /
      [alpha(n) rho^n] -> 0
    as rho -> 0+ for L^n almost all y."  Here m = k + n and T in
    F_(m,K)(U), f locally Lipschitz with Lip(f|K) = L.

    Divergences (also in SlicePropertiesFlatLebesgue.v): summability is
    stated for a representative g : R^n -> F_(k,K)(U) with g = <T,f,.>
    L^n almost everywhere (the slice need not lie in F_(k,K)(U) on a
    null set); "-> 0" is stated by e and d; the integrals are those of
    2.4.2 (with measurability), finite for every rho > 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms CurrentFlatFormSeminormLaws
  CurrentDomain CurrentSpaces CurrentFlatNorm FlatCurrentsUP
  FlatCurrentSpaces SmoothCompactSet SmoothTestSpaces LipschitzUP
  LipschitzNeighbourhoodRetractUP MeasureUP MeasureAlmostUP
  MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MetricClosedBalls ExtendedRealOrderTopology
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  EuclideanLebesgueDimensions EuclideanBallVolume MapSliceBallForm
  MapSliceDefinition MapSliceImage MapSliceCurrent CenteredBallRelations
  SlicePropertiesFlatSeparable SlicePropertiesFlatSummable
  SlicePropertiesFlatLebesgue.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceFlatEndpoint.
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
Local Notation sdist y:=(partial_function_total
  (fun z=>FK k (slice T hT y-slice T hT z))).
Local Notation hLp:=(@slice_flat_lebesgue_points R h2 N n k U hU K f hLocal
  L hLeast T hTK hT hRet).
Local Notation hball y r Q:=(@slice_flat_ball_distance R h2 N n k U hU K f
  hLocal L hLeast T hTK hT hRet y r Q).
Local Notation htr:=(@slice_flat_integrand_transfer R h2 N n k U hU K f
  hLocal L hLeast T hTK hT).
Local Notation hqb:=(@slice_flat_quotient_bound R h2 N n k U hU K f hLocal
  L hLeast T hTK hT).

(** Source for [federer_4_3_2_5]: "(5) If K is a Lipschitz neighborhood
    retract in U, then the function mapping y onto <T,f,y> is L^n
    summable, with respect to the norm F_K on F_(m-n,K)(U), and
    F_K(<T,f,y> - T restricted f^# [B(y,rho) ^ Omega]/[alpha(n)
    rho^n]) <= integral_(B(y,rho)) F_K[<T,f,y> - <T,f,z>] dL^n
    z/[alpha(n) rho^n] -> 0 as rho -> 0+ for L^n almost all y", Federer
    4.3.2 (5), p. 438, with the proof of p. 439 (4.1.29, 2.9.9, (1)).
    Direct formalisation; divergences in the file header. *)
Theorem federer_4_3_2_5:exists g0:Y->FT,
  [/\ measure_almost_everywhere Leb [set y|inc (g0 y)=slice T hT y],
    is_measure_measurable_function Leb (partial_function_total g0),
    (exists c:R,is_measure_integral Leb (partial_function_total
      (fun y=>(NF (g0 y))%:E:extended_real_line R)) c%:E /\
      (c%:E<=(L^+n)%:E*FK (k+n) T)%E) &
    measure_almost_everywhere Leb [set y|
      (forall r,0<r->exists J:R,
        is_measure_subset_integral Leb (ball y r) (sdist y) J%:E /\
        (FK k (slice T hT y-quot T hT y r)<=(J/(alpha*r^+n))%:E)%E) /\
      (forall e,0<e->exists d,0<d /\ forall r J,0<r->r<d->
        is_measure_subset_integral Leb (ball y r) (sdist y) J%:E->
        J/(alpha*r^+n)<e)]].
Proof.
exists g;split.
- exact:hgv.
- exact:hgm.
- exact:(@slice_flat_norm_integral R h2 N n k U hU K f hLocal L hLeast T hTK
    hT hRet).
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hgv hLp))=>y [hy hlim];split.
  move=>r hr;have[J hJ]:=hball y r (g y) (ltW hr).
  exists J;split;first exact:(htr hy hJ).
  exact:(hqb hr hy hJ).
move=>e he;have[d [hd hD]]:=hlim e he;exists d;split=>// r J hr hrd hJ.
have[J' hJ']:=hball y r (g y) (ltW hr).
have eJ:J'=J.
  apply/eqP;rewrite -eqe;apply/eqP.
  exact:(measure_integral_unique (htr hy hJ') hJ).
by rewrite -eJ;exact:(hD r J' hr hrd hJ').
Qed.

End SliceFlatEndpoint.
