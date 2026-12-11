(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    each real chart-density current lies in
    the original open U and has a flat
    index in any fixed compact neighbourhood of
    its image. Reuse exact support, open restriction
    and the earlier K-intersect-closure localization. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness InnerOwnNormTopology HomeomorphismUP
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingPairing
  CurrentSpaces CurrentSupportGeometry SmoothCompactSet CurrentDomain
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  CompactSummableMultivectorSupport CurrentLipschitzLebesgueActionDensity
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentFlatSupportNeighbourhoodRestriction FlatCurrentsUP FlatCurrentCompactNeighbourhoodIndex
  LipschitzUP LipschitzBasic RectifiableCompactChartsUP RectifiableChartDensityUP
  RectifiableChartImageAction CurrentRectifiableSourceUP CharacteristicFunctionSealed
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ChartImageLocal.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables m n:nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X=>True).
Local Notation FullY := (fun _ : Y=>True).
Local Notation hFullX := (fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable lambda:R.
Variable W:set Y.
Variable C:set X.
Variable f:X->Y.
Variable xi:Y->exterior_power Y m.
Variable b:R.
Variable zeta:@compact_summable_multivector_space R h2 m m FullX hFullX.
Hypothesis hChart:is_uniform_compact_rectifiable_chart lambda C f.
Hypothesis hZeta:@is_rectifiable_chart_density R h2 m n lambda W C f xi b zeta.
Local Notation T := (@compact_summable_multivector_current R h2 m m FullX hFullX zeta).
Local Notation hFlat := (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hFullX zeta).
Local Notation hLip := (metric_lipschitz_of_bound (rectifiable_chart_global_bound hChart)).
Local Notation hLocal := (@metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT f hLip).
Local Notation hImage := (fun (x:X) (_:True)=>Logic.I).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat).
Local Notation cut := (fun y=>@CharacteristicFunction.value R Y (f @` C) y*:xi y).

(** Source for [rectifiable_chart_image_support]: the exact
    compact chart image bounds the actual image
    current in the proof of 4.1.30,
    p. 388. The source field's literal
    compact carrier is used before image support. *)
Theorem rectifiable_chart_image_support:
  @current_support R h2 n FullY hFullY m Q `<=` f @` C.
Proof.
have hC:@compact (real_norm_metric_space hNX) C.
  have hMove:=continuous_compact
    (continuous_subspaceT (homeomorphism_continuous
      (inner_own_norm_homeomorphism (@euclidean_inner_productP R m))))
    (rectifiable_chart_compact hChart).
  by rewrite image_id in hMove.
pose KC:=@Build_smooth_compact_set R X NX hNX FullX C (fun _ _=>Logic.I) hC.
have hOff x:~smooth_compact_carrier KC (set_val x)->
    @compact_summable_multivector_value R h2 m m FullX hFullX zeta x=0.
  move=>hX.
  rewrite -(@compact_summable_multivector_ambient_inside R h2 m m FullX hFullX zeta x).
  exact:(@rectifiable_chart_density_outside R h2 m n lambda W C f xi b zeta hZeta
    (set_val x) hX).
have hSource:=@compact_summable_multivector_current_support R h2 m m FullX hFullX
  zeta KC hOff.
have hImageSupport:=@current_flat_lipschitz_pushforward_support R h2 m n m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat.
move=>y hY;have[x hX hXY]:=hImageSupport y hY.
exists x;last exact:hXY;exact:hSource x hX.
Qed.

Variable U:set Y.
Hypothesis hU:forall y,U y->norm_domain_interior NY U y.
Hypothesis hCU:f @` C `<=` U.
Local Notation hUFull := (fun (y:Y) (_:U y)=>Logic.I).
Local Notation S := (@current_open_restriction R h2 n m U FullY hU hFullY hUFull Q).
Variable K:smooth_compact_set hNY U.
Hypothesis hNeighbourhood:forall y,(f @` C) y->
  @nbhs _ (real_norm_metric_space hNY) y (smooth_compact_carrier K).

(** Source for [rectifiable_chart_image_original_open]: the original
    open-domain chart current in 4.1.30,
    p. 388, is flat with one prescribed
    common compact neighbourhood index and has exactly
    the original Hausdorff-density action on U. *)
Theorem rectifiable_chart_image_original_open:
  @is_flat_current_supported_in R h2 n m U hU K S /\
  @is_current_rectifiable_source R h2 n m U hU cut S /\
  @current_support R h2 n U hU m S `<=` f @` C.
Proof.
have hSupportQ:=rectifiable_chart_image_support.
have hFlatQ:=(@CurrentFlatLipschitzPushforward.laws R h2 m n m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat).1.
have hQU:@current_support R h2 n FullY hFullY m Q `<=` U.
  move=>y hy;exact:hCU y (hSupportQ y hy).
have hFlatS:=(@flat_current_support_neighbourhood_restriction R h2 n m
  FullY U hFullY hU hUFull Q hFlatQ hQU).1.
have hSupportS:@current_support R h2 n U hU m S `<=` f @` C.
  move=>y hy;apply:hSupportQ.
  exact:(@current_open_restriction_support_subset R h2 n m U FullY hU hFullY hUFull Q y hy).
split.
- apply:(@flat_current_compact_neighbourhood_index R h2 n m U hU K S hFlatS)=>y hy.
  exact:hNeighbourhood y (hSupportS y hy).
- split;last exact:hSupportS.
  move=>phi;rewrite current_open_restriction_evaluation.
  have hAction:=@rectifiable_chart_image_action R h2 m n lambda W C f xi b zeta
    hChart hZeta (@current_open_test_extension R h2 n m U FullY hU hFullY hUFull phi).
  have hValues:(fun y=>pairing (cut y) (@current_test_value R h2 n FullY hFullY m
      (@current_open_test_extension R h2 n m U FullY hU hFullY hUFull phi) y))=
      (fun y=>pairing (cut y) (@current_test_value R h2 n U hU m phi y)).
    by apply:funext=>y;rewrite current_open_test_extension_values.
  by rewrite hValues in hAction.
Qed.
End ChartImageLocal.
