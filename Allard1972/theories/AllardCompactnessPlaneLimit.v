(** Allard (1972), proof of 6.3, pp. 457–458. The
    restriction of the limiting plane varifold has the
    weight of the corresponding plane disk. The projection
    has Jacobian one on the plane, so it preserves that mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  EuclideanLinearJacobian HausdorffMeasure EuclideanBallVolume MetricClosedBalls CoveringFamilyUP
  EuclideanClosedBallCompact
  MetricSubsetBackground IsotropyGroupTopology MeasureUP MeasureBasic MeasureSplit
  MeasureRestriction MeasurePushforward MeasureDensity MeasureSubsetIntegral
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialFunctionExtensionality CharacteristicFunctionUP
  MeasureExtendedCharacteristicIntegral SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardSetVarifold
  AllardCompactProjectionImage AllardImageVarifoldMaps AllardPlaneDiskVolume AllardPlaneCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessPlaneLimit.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation H := (@hausdorff_measure R X k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation graph := (fun x : X => ((x,T) : GB)).
Variable (U : set X) (d : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation cut C := (@allard_local_base_cut R n k U V C).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (@local_varifold_weight R n k U V).
Hypothesis k0 : (0 < k)%N.
Hypothesis plane : forall A, V A = (d%:E * @set_varifold R n k F (inc @` A))%E.

Lemma allard_6_3_plane_limit_value (B : set GB) : B `<=` pi @^-1` U ->
  ambient B = (d%:E * H (F `&` (graph @^-1` B)))%E.
Proof.
move=> B_U.
rewrite /allard_local_to_ambient /measure_pushforward plane.
have original : inc @` (inc @^-1` B) = B.
  apply/seteqP; split=> z; first by move=> [x hx <-].
  move=> Bz; have Uz := B_U z Bz.
  by exists (SigSub (mem_set Uz)).
rewrite original (allard_plane_varifold_graph (allard_plane_carrier_rectifiable T k0) (@subset_refl X F)).
by [].
Qed.

Lemma allard_6_3_plane_limit_cut (B : set GB) (C : set X) : C `<=` U ->
  cut C B = (d%:E * H (F `&` C `&` (graph @^-1` B)))%E.
Proof.
move=> C_U.
have sub : pi @^-1` C `&` B `<=` pi @^-1` U by move=> z [Cz _]; exact: C_U.
have cut_form : cut C B = ambient (pi @^-1` C `&` B) by [].
by rewrite cut_form (allard_6_3_plane_limit_value sub) preimage_setI -setIA.
Qed.

Lemma allard_6_3_plane_limit_weight (C : set X) : C `<=` U ->
  mu C = (d%:E * H (F `&` C))%E.
Proof.
move=> C_U.
change (ambient (pi @^-1` C) = (d%:E * H (F `&` C))%E).
exact: (allard_6_3_plane_limit_value (fun z hz => C_U _ hz)).
Qed.

Lemma allard_open_ball_inside_closed_interior (r : R) :
  metric_open_ball (0:X) r `<=` interior (metric_closed_ball (0:X) r).
Proof.
move=> x Ox.
have local : \forall y \near x, metric_open_ball (0:X) r y.
  exact: (open_nbhs_nbhs (conj (metric_open_ball_open (0:X) r) Ox)).
change (\forall y \near x, metric_closed_ball (0:X) r y).
apply: (filterS _ local)=> y hy.
exact: ltW hy.
Qed.

Lemma allard_6_3_plane_limit_boundary (r : R) : 0 < r ->
  let C := metric_closed_ball (0 : X) r in C `<=` U -> mu (C `\` interior C) = 0%E.
Proof.
move=> r0 C C_U.
have diff_U : C `\` interior C `<=` U by move=> x [Cx _]; exact: (C_U x Cx).
rewrite (allard_6_3_plane_limit_weight diff_U).
have h := @allard_plane_disk_boundary_null R n k T r r0.
have zero : H (F `&` (C `\` interior C)) = 0%E.
  apply: (measure_null_subset (@hausdorff_measure_is_measure R X k) _ h)=> x [Fx [Cx outside]].
  split=> //; split=> // Ox; apply: outside.
  exact: (allard_open_ball_inside_closed_interior Ox).
by rewrite zero mule0.
Qed.

Theorem allard_6_3_plane_projected_mass (r : R) : 0 < r -> allard_local_varifold V ->
  metric_closed_ball (0 : X) r `<=` U ->
  allard_compact_projection_image T (cut (metric_closed_ball (0 : X) r)) setT =
    (d*(alpha*r^+k))%:E.
Proof.
move=> r0 is_V inside.
pose C := metric_closed_ball (0 : X) r.
pose W := cut C.
have measure_W := varifold_measure
  (allard_local_base_cut_varifold is_V (@euclidean_closed_metric_ball_compact R n 0 r) inside).
pose J := (fun z : GB => image_bundle_jacobian (fun _ : E => P) z).
have one : measure_almost_equal W (real_total_integrand (fun _=>1)) (real_total_integrand J).
  have null : W [set z | z.2 <> T] = 0%E.
    rewrite /W (allard_6_3_plane_limit_cut _ inside).
    have -> : F `&` C `&` (graph @^-1` [set z | z.2 <> T]) = set0.
      by apply/seteqP; split=> z // [_ contradict]; exfalso; exact: contradict erefl.
    by rewrite (measure_empty (@hausdorff_measure_is_measure R X k)) mule0.
  apply: (measure_null_subset measure_W _ null)=> z disagree.
  apply: contrapT=> equals.
  apply: disagree; exists (1 : R)%:E; split; rewrite real_total_integrand_graph //.
  have equal_plane : z.2 = T.
    case: (pselect (z.2 = T))=> // nT; exfalso; exact: equals nT.
  have h : J z = euclidean_linear_jacobian k (hom_comp P P) by rewrite /J /image_bundle_jacobian equal_plane.
  by rewrite h allard_plane_projection_jacobian_one.
have characteristic : @is_characteristic_function R GB setT (fun _=>1).
  split=> z; first by [].
  by move=> bad; exfalso; exact: bad Logic.I.
have const_integral := @measure_total_characteristic_integral R GB W measure_W setT
  (fun _=>1) characteristic (measure_measurable_whole measure_W).
have constant : is_measure_integral W (real_total_integrand (fun _=>1)) (W setT).
  apply: (measure_integral_graph_equivalent _ const_integral).
  by move=> z s; rewrite real_total_integrand_graph.
have integral := measure_integral_almost_equal measure_W constant one.
have cover : partial_function_zero_extension (0 : extended_real_line R) setT (real_total_integrand J) =
    real_total_integrand J.
  by apply: partial_function_graph_extensionality=> z s; rewrite partial_function_zero_extension_graph /=; tauto.
change (measure_with_density W (real_total_integrand J) setT = (d*(alpha*r^+k))%:E).
rewrite (measure_with_density_laws W _ setT) /measure_subset_upper_integral cover.
rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) integral.2.1).
rewrite /W (allard_6_3_plane_limit_cut _ inside) preimage_setT setIT.
by rewrite (allard_plane_disk_volume T r0).2 -EFinM.
Qed.

End CompactnessPlaneLimit.
