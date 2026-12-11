(** Federer (1969), 4.3.2 (5), p. 438: "If K is a Lipschitz
    neighborhood retract in U, then the function mapping y onto <T,f,y>
    is L^n summable, with respect to the norm F_K on F_(m-n,K)(U)".

    The measurability is slice_flat_choice_measurable
    (SlicePropertiesFlatSeparable.v).  Federer leaves the finiteness of
    the integral implicit; it is the estimate of 4.3.1, p. 437,
    "integral^* F_K <T,f,y> dL^n y <= Lip(f|K)^n F_K(T)"
    (federer_4_3_1_slice_flat_upper_integral), with F_K(T) < oo for T in
    F_(m,K)(U) (4.1.12).  This file also proves the finiteness of the
    integrals over bounded measurable sets required by 2.9.9, and of the
    integrals of z |-> F_K(<T,f,z> - Q) over closed balls. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms CurrentFlatFormSeminormLaws
  CurrentDomain CurrentSpaces CurrentFlatNorm CurrentFlatDualSeminormBasic
  FlatCurrentsUP FlatCurrentFinite FlatCurrentSpaces SmoothCompactSet
  SmoothTestSpaces LipschitzUP LipschitzNeighbourhoodRetractUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureSplit PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialFunctionExtensionality
  PartialZeroExtension PartialExtendedOrderLoci MeasurableFunctionUP
  MeasurableDistanceTo MetricClosedBalls TopologicalBorel
  ExtendedRealOrderTopology MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureUpperIntegralMonotone
  MeasureIntegralComparison MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral NonnegativeSubsetIntegralComparison
  MeasureStepIntegralIdentification SummableRealFunctionUP
  SummableRealArithmetic CharacteristicFunctionUP
  MeasureCharacteristicIntegral EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanBallVolume MapSliceBallForm
  MapSliceDefinition MapSliceExistence SlicePropertiesRestriction
  SlicePropertiesFlatSeparable.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_total_postcompose]: h o g as a partial function
    with full domain (2.3.1, p. 72), used for the norm and distance
    functions of y |-> <T,f,y> in Federer 4.3.2 (5), p. 438.
    Supporting lemma. *)
Lemma slice_total_postcompose (A B D:Type) (g:A->B) (h:B->D):
  partial_function_postcompose (partial_function_total g) h=
  partial_function_total (fun x=>h (g x)).
Proof.
apply:partial_function_graph_extensionality=>x z;split.
  by move=>[y [/= <- <-]].
by move=>/= <-;exists (g x).
Qed.

(** Source for [slice_real_total_integrandE]: a real valued function
    viewed as an extended real valued function, 2.4.2, p. 81, as used
    in Federer 4.3.2 (5), p. 438.  Supporting lemma. *)
Lemma slice_real_total_integrandE (R:realType) (A:Type) (u:A->R):
  real_total_integrand u=
  partial_function_total (fun x=>(u x)%:E:extended_real_line R).
Proof. exact:slice_total_postcompose. Qed.

Section SliceFlatSummable.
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
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d T:=(@current_flat_norm R h2 N d U hU K T).
Local Notation slice T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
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

(** Source for [slice_flat_distance_measurable]: L^n measurability of
    y |-> F_K(<T,f,y> - Q), Federer 4.3.2, p. 439 (from the
    measurability of <T,f,.>, 2.3.2).  Supporting lemma. *)
Lemma slice_flat_distance_measurable (a:FT):
  is_measure_measurable_function Leb
    (partial_function_total (fun y=>(NF (g y-a))%:E:extended_real_line R)).
Proof.
have h:=@measurable_partial_distance_to R Y FT Leb
  (partial_function_total g) a hLeb hgm.
by rewrite /partial_distance_to slice_total_postcompose in h.
Qed.

Local Notation u:=(fun y=>(NF (g y))%:E:extended_real_line R).

(** Source for [slice_flat_norm_measurable]: L^n measurability of y
    |-> F_K <T,f,y>, Federer 4.3.2 (5), p. 438.  Supporting lemma. *)
Lemma slice_flat_norm_measurable:
  is_measure_measurable_function Leb (partial_function_total u).
Proof.
have h:=slice_flat_distance_measurable 0.
have e:(fun y=>(NF (g y-0))%:E:extended_real_line R)=u.
  by apply:funext=>y;rewrite subr0.
by rewrite e in h.
Qed.

(** Source for [slice_flat_norm_integral]: "the function mapping y
    onto <T,f,y> is L^n summable, with respect to the norm F_K",
    Federer 4.3.2 (5), p. 438, with "integral^* F_K <T,f,y> dL^n y <=
    Lip(f|K)^n F_K(T)", 4.3.1, p. 437.  Direct formalisation for the
    representative g of the slice map. *)
Lemma slice_flat_norm_integral:exists c:R,
  is_measure_integral Leb (partial_function_total u) c%:E /\
  (c%:E<=(L^+n)%:E*FK (k+n) T)%E.
Proof.
have hnn:forall y,(0<=u y)%E.
  by move=>y;rewrite lee_fin;exact:(real_seminorm_nonnegative hNF.1).
have[a [ha ha0]]:=nonnegative_total_subset_integral_exists hLeb
  (measure_measurable_whole hLeb) slice_flat_norm_measurable hnn.
have hI:is_measure_integral Leb (partial_function_total u) a.
  apply:(measure_integral_graph_equivalent _ ha)=>x z.
  exact:(@partial_function_zero_extension_on _ _ 0%E setT _ x z I).
have hup:(a<=(L^+n)%:E*FK (k+n) T)%E.
  have e1:=measure_upper_integral_unique
    (measure_upper_integral_specification Leb _) hI.2.1.
  rewrite -e1.
  apply:(le_trans _ (federer_4_3_1_slice_flat_upper_integral hLocal hLeast
    hTK hT)).
  rewrite /measure_subset_upper_integral.
  apply:(@measure_upper_integral_monotone R Y Leb hLeb).
  apply:(measure_almost_everywhere_mono hLeb _ hgv)=>y hy.
  exists (u y),(FK k (slice T hT y));split=>//;split.
    exact/(@partial_function_zero_extension_on _ _ 0%E setT _ y _ I).
  by rewrite -hy flat_current_norm_value.
have hF0:(0<=FK (k+n) T)%E by exact:current_flat_dual_nonnegative.
have hFf:FK (k+n) T \is a fin_num.
  by rewrite ge0_fin_numE //;exact:flat_current_supported_finite hTK.
have haf:a \is a fin_num.
  rewrite ge0_fin_numE //;apply:(le_lt_trans hup).
  by rewrite -(fineK hFf) -EFinM ltry.
by exists (fine a);rewrite fineK.
Qed.

(** Source for [slice_flat_norm_subset_integral]: "integral_A |f| dphi
    < oo for every bounded phi measurable set A", the hypothesis of
    2.9.9, p. 157, for <T,f,.> in Federer 4.3.2, p. 439 ("we apply 2.9.9
    with Y and f replaced by F_(m-n,K)(U) and <T,f,.>").  Supporting
    lemma (every L^n measurable A). *)
Lemma slice_flat_norm_subset_integral (A:set Y):
  measure_measurable Leb A->exists J:R,
  is_measure_subset_integral Leb A (partial_function_total u) J%:E.
Proof.
move=>hA.
have hnn:forall y,(0<=u y)%E.
  by move=>y;rewrite lee_fin;exact:(real_seminorm_nonnegative hNF.1).
have[c [hc _]]:=slice_flat_norm_integral.
have[a [ha ha0]]:=nonnegative_total_subset_integral_exists hLeb hA
  slice_flat_norm_measurable hnn.
have hle:(a<=c%:E)%E.
  apply:(measure_integral_monotone hLeb ha hc).
  apply:(measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_true hLeb))=>y _.
  case:(pselect (A y))=>hy.
    exists (u y),(u y);split=>//.
    exact/(@partial_function_zero_extension_on _ _ 0%E A _ y _ hy).
  exists 0%E,(u y);split;last by split.
  by apply/partial_function_zero_extension_graph;right.
have hfin:a \is a fin_num.
  by rewrite ge0_fin_numE //;apply:(le_lt_trans hle);exact:ltry.
by exists (fine a);rewrite fineK.
Qed.

(** Source for [slice_flat_ball_distance]: finiteness of
    "integral_(B(y,rho)) F_K[<T,f,y> - <T,f,z>] dL^n z", Federer 4.3.2
    (5), p. 438, for the representative g: F_K(g(z) - Q) <= F_K(g(z)) +
    F_K(Q) and L^n(B(y,rho)) = alpha(n) rho^n.  Supporting lemma. *)
Lemma slice_flat_ball_distance (y0:Y) (r:R) (Q:FT):0<=r->exists J:R,
  is_measure_subset_integral Leb (ball y0 r)
    (partial_function_total (fun z=>(NF (g z-Q))%:E:extended_real_line R))
    J%:E.
Proof.
move=>hr.
pose v:=fun z=>(NF (g z-Q))%:E:extended_real_line R.
have hnn:forall z,(0<=v z)%E.
  by move=>z;rewrite lee_fin;exact:(real_seminorm_nonnegative hNF.1).
have hB:measure_measurable Leb (ball y0 r).
  apply:euclidean_distribution_measure_borel;apply:closed_borel_set.
  exact:(@metric_closed_ball_closed R [the metricType R of YT] y0 r).
have[a [ha ha0]]:=nonnegative_total_subset_integral_exists hLeb hB
  (slice_flat_distance_measurable Q) hnn.
have[c [hc _]]:=slice_flat_norm_integral.
rewrite -slice_real_total_integrandE in hc.
pose s:=@slice_indicator R n (ball y0 r).
have hs:is_characteristic_function (ball y0 r) s.
  by split=>z hz;rewrite /s /slice_indicator;case:pselect.
have hind:=measure_characteristic_integral hLeb hs hB.
rewrite (map_slice_ball_volume y0 hr) in hind.
have hsum:=real_total_integral_add hLeb hc
  (real_total_integral_scale hLeb (NF Q) hind).
rewrite slice_real_total_integrandE in hsum.
have hle:(a<=(c+NF Q*(alpha*r^+n))%:E)%E.
  apply:(measure_integral_monotone hLeb ha hsum).
  apply:(measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_true hLeb))=>z _.
  have hQ:=real_seminorm_nonnegative hNF.1 Q.
  have hgz:=real_seminorm_nonnegative hNF.1 (g z).
  case:(pselect (ball y0 r z))=>hz.
    exists (v z),((NF (g z)+NF Q*s z)%:E);split.
      exact/(@partial_function_zero_extension_on _ _ 0%E _ _ z _ hz).
    split=>//;rewrite /s /slice_indicator.
    case:pselect=>hz';last by case:(hz' hz).
    rewrite mulr1 lee_fin;apply:(le_trans (real_seminorm_triangle hNF.1 _ _)).
    by rewrite (real_seminorm_negate hNF.1).
  exists 0%E,((NF (g z)+NF Q*s z)%:E);split.
    by apply/partial_function_zero_extension_graph;right.
  split=>//;rewrite /s /slice_indicator.
  case:pselect=>hz';first by case:(hz hz').
  by rewrite mulr0 addr0 lee_fin.
have hfin:a \is a fin_num.
  by rewrite ge0_fin_numE //;apply:(le_lt_trans hle);exact:ltry.
by exists (fine a);rewrite fineK.
Qed.

End SliceFlatSummable.
