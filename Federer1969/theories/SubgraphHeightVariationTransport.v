(** Federer (1969), 4.5.9(13), p. 489. For every current represented
    by integration, the exact variation of its Delta_s image is the
    image of its variation. Consequently projection recovers the base
    variation on every set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanBlockLinearMaps ExteriorGrading ExteriorMaps
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentProperSupport
  CurrentProperSupportDomain CurrentIntegrationCriterion CurrentMapDifferential
  CurrentPushforwardSealed CurrentPushforwardVariation CurrentPushforwardWeight
  CurrentCartesianBlockMass CurrentImageDensityPairing NormalisedCurrentSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureBasic MeasurePushforward FatouNullRestriction
  MeasureDensity BoundedRealDensityMeasure SummableRealFunctionUP
  MetricSubsetBackground
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient
  SubgraphHeightSliceGeometry SubgraphHeightEmbedPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightNonexpansiveVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables v n m : nat.
Local Notation X := (R_n R v).
Local Notation Y := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R v)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variables (U : set X) (V : set Y).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R v)) U x.
Hypothesis hV : forall y, V y -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) V y.
Variable T : @current_space R h2 v U hU m.
Hypothesis hT : @is_integration_representable_current R h2 v m U hU T.
Variable f : X -> Y.
Hypothesis hImage : forall x, U x -> V (f x).
Hypothesis hf : norm_class_all_orders hNX hNY U f.
Hypothesis hp : @is_current_proper_on_support R h2 v n m U hU V T f hImage.
Local Notation S := (@CurrentPushforward.value R h2 v n m U V hU hV T
  f hImage hf hp).
Hypothesis hS : @is_integration_representable_current R h2 n m V hV S.
Hypothesis hNorm : forall x (xi : exterior_power X m), U x ->
  @current_vector_mass R h2 n m (exterior_power_map
    (hom_as_linear (@current_map_differential R v n U f x)) m xi) <=
  @current_vector_mass R h2 v m xi.
Local Notation mu := (@NormalisedCurrent.measure R h2 v m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 v m U hU T hT).
Local Notation fU := (@current_map_on_domain R v n U V f hImage).

(** Source for [subgraph_height_nonexpansive_variation]: a smooth
    map whose exterior differential contracts mass satisfies the original
    image variation bound on every ambient set. This is the weighted
    bound of Federer 4.1.7, p. 359, applied to the two coordinate maps
    used in 4.5.9(13), p. 489. *)
Local Lemma subgraph_height_nonexpansive_variation (A : set Y) :
  (@CurrentOpenAmbientVariation.value R h2 n m V hV S hS A <=
   measure_pushforward f
     (@CurrentOpenAmbientVariation.value R h2 v m U hU T hT) A)%E.
Proof.
have hRep := @NormalisedCurrent.laws R h2 v m U hU T hT.
have hBase := normalised_distribution_representation_laws hRep.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
pose k x := @current_vector_mass R h2 n m
  (@current_image_density R v n m U f xi x).
have hk x : 0 <= k x <= 1.
  apply/andP; split.
  - exact: real_seminorm_nonnegative
      (@current_vector_mass_real_norm R h2 n m).1 _.
  - have hUnit : @current_vector_mass R h2 v m (xi x) <= 1 :=
      normalised_distribution_density_unit_bound hRep x.
    have hMass := @hNorm (set_val x) (xi x) (set_valP x).
    rewrite /k /current_image_density.
    exact: (le_trans hMass hUnit).
rewrite (@current_open_ambient_variation_actual R h2 v m U hU T hT)
  (@current_open_ambient_variation_actual R h2 n m V hV S hS).
rewrite /measure_pushforward.
have hBound := @current_pushforward_weighted_variation_bound R h2 v n m
  U V hU hV T hT f hImage hf hp hS (set_val @^-1` A).
apply: (le_trans hBound).
rewrite /current_pushforward_weight /measure_pushforward.
have e : fU @^-1` (set_val @^-1` A) = set_val @^-1` (f @^-1` A).
  apply/seteqP; by split=> x.
rewrite e.
exact: (@unit_real_density_measure_bound R
  (metric_subset (U : set (real_norm_metric_space hNX))) mu hm hr k hk _).
Qed.
End SubgraphHeightNonexpansiveVariation.

Section SubgraphHeightVariationTransport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Variable s : R.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation p := (@normal_top_projection R n).
Local Notation q := (@subgraph_height_embed R n s).
Local Notation qImage := (@subgraph_height_embed_image R n s).
Local Notation pImage := (@subgraph_height_projection_image R n).
Local Notation qSmooth := (@subgraph_height_embed_smooth R n s).
Local Notation pSmooth := (@subgraph_height_projection_smooth R n).
Local Notation Base := (@current_space R h2 n setT hV m).
Local Notation rep := (@is_integration_representable_current R h2 n m setT hV).
Local Notation varBase T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT hV T hT).
Local Notation varAmbient T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N m setT hU T hT).
Variable Q : Base.
Hypothesis hQ : rep Q.
Local Notation S := (@subgraph_height_embed_pushforward R h2 n m s Q).
Local Notation hS := (@subgraph_height_embed_representable R h2 n m s Q hQ).
Local Notation qProper := (@subgraph_height_embed_proper R h2 n m s Q).
Local Notation pProper := (@subgraph_height_projection_proper R h2 n m s Q).
Local Notation mu := (varBase Q hQ).
Local Notation nu := (varAmbient S hS).

(** Source for [subgraph_height_embed_variation_upper]: the actual
    image variation is dominated by the image of the variation, by
    the isometric block inclusion used in Federer 4.5.9(13), p. 489. *)
Local Lemma subgraph_height_embed_variation_upper A :
  (nu A <= measure_pushforward q mu A)%E.
Proof.
apply: (@subgraph_height_nonexpansive_variation R h2 n N m setT setT hV hU
  Q hQ q qImage qSmooth qProper hS _ A) => x xi _.
by rewrite subgraph_height_embed_differential
  (@current_cartesian_first_inclusion_mass R h2 n 1 m).
Qed.

(** Source for [subgraph_height_embed_variation_lower]: projection of
    the actual image variation dominates the base variation by the
    contraction in Federer 4.5.9(13), p. 489, and p#(Delta_s#Q)=Q. *)
Local Lemma subgraph_height_embed_variation_lower B :
  (mu B <= measure_pushforward p nu B)%E.
Proof.
pose P := @CurrentPushforward.value R h2 N n m setT setT hU hV
  S p pImage pSmooth pProper.
have hP : rep P := @current_pushforward_representable R h2 N n m
  setT setT hU hV S hS p pImage pSmooth pProper.
have hNorm y (xi : exterior_power X m) : setT y ->
   @current_vector_mass R h2 n m (exterior_power_map (hom_as_linear
     (@current_map_differential R N n setT p y)) m xi) <=
   @current_vector_mass R h2 N m xi.
  move=> _; rewrite subgraph_height_projection_differential.
  exact: (@current_cartesian_first_projection_mass R h2 n 1 m xi).
have hBound := @subgraph_height_nonexpansive_variation R h2 N n m
  setT setT hU hV S hS p pImage pSmooth pProper hP hNorm B.
have hCong (T T' : Base) (hT : rep T) (hT' : rep T') :
    T = T' -> varBase T hT = varBase T' hT'.
  by move=> e; subst T'; rewrite (Prop_irrelevance hT hT').
have ePQ : P = Q := @subgraph_height_embed_projected_current R h2 n m s Q.
by rewrite (hCong P Q hP hQ ePQ) in hBound.
Qed.

(** Source for [subgraph_height_embed_variation]: the image current
    has variation Delta_s#||Q|| on every ambient test set, as used in
    Federer 4.5.9(13), p. 489. The upper bound concentrates the
    variation on the height plane, where p is the inverse. *)
Theorem subgraph_height_embed_variation : nu = measure_pushforward q mu.
Proof.
pose E : set X := q @` setT.
have hm := @current_open_ambient_variation_measure R h2 n m setT hV Q hQ.
have hn := @current_open_ambient_variation_measure R h2 N m setT hU S hS.
have e0 : q @^-1` (~` E) = set0.
  apply/seteqP; split=> [x hx|x []].
  apply: hx; by exists x.
have h0 := subgraph_height_embed_variation_upper (~` E).
rewrite /measure_pushforward e0 (measure_empty hm) in h0.
have hE : nu (~` E) = 0%E.
  by apply/eqP; rewrite eq_le h0 (measure_nonnegative hn).
apply: funext=> A; apply/eqP; rewrite eq_le; apply/andP; split.
  exact: subgraph_height_embed_variation_upper.
pose B := q @^-1` A.
have hInv y : E y -> q (p y) = y.
  by move=> [x _ <-]; rewrite subgraph_height_embed_projection.
have e : (p @^-1` B) `&` E = A `&` E.
  apply/seteqP; split.
  - move=> y [hy he]; split; last exact: he.
    change (A (q (p y))) in hy.
    by rewrite (hInv y he) in hy.
  - move=> y [hy he]; split; last exact: he.
    change (A (q (p y))).
    by rewrite (hInv y he).
have hBound := subgraph_height_embed_variation_lower B.
rewrite /measure_pushforward in hBound.
rewrite -(@measure_conull_intersection_value R _ nu hn E _ hE) e
  (@measure_conull_intersection_value R _ nu hn E _ hE) in hBound.
exact: hBound.
Qed.

(** Source for [subgraph_height_embed_projected_variation]: the
    original p#||Delta_s#Q|| equals ||Q||, Federer 4.5.9(13), p. 489,
    because p composed with Delta_s is the identity on the base. *)
Theorem subgraph_height_embed_projected_variation :
  measure_pushforward p nu = mu.
Proof.
rewrite subgraph_height_embed_variation.
apply: funext=> B.
rewrite /measure_pushforward.
congr (mu _).
apply/seteqP; split=> x.
- change (B (p (q x)) -> B x).
  by rewrite subgraph_height_embed_projection.
- change (B x -> B (p (q x))).
  by rewrite subgraph_height_embed_projection.
Qed.
End SubgraphHeightVariationTransport.
