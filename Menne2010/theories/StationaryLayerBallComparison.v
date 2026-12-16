(** Menne (2010), proof of 3.7, p. 383.
    Compute the small closed-ball mass from the finitely
    many layers meeting that ball. Their contributions
    in the unit ball are bounded by its total mass. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom NormMetricScaleContinuity EuclideanBallVolume RealPower MetricClosedBalls CoveringFamilyUP
  HausdorffMeasure MeasureUP MeasureBasic MeasureFiniteClosure MeasureFiniteAdditivity MeasureCountableClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureSplit MeasureSupport RadonSupport RadonMeasureUP RadonBorelRegularity
  TopologicalBorel BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalComplement
  AllardPlaneCarrier AllardFirstVariationFunctional AllardRectifiableSeries.
From Menne2010 Require Import StationaryLayerSupport StationaryLayerBallVolume StationaryLayerSumStrict.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerBallComparison.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation U := (@metric_open_ball R X (0 : X) 1).
Local Notation C r := (@metric_closed_ball R X (0 : X) r).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n k).
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation layer y := [set x : X | P (x-y) = x-y].
Local Notation power r y := (real_power (r^+2-(N y)^+2) (k%:R/2)).

Theorem menne_3_7_stationary_ball_ratio_strict (M r : R) :
  (0 < k)%N -> 0 < r < 1 -> (forall m : nat, M <> m%:R) ->
  is_integral_varifold V -> is_stationary_in V U ->
  measure_almost_everywhere_on V
    (@grassmann_bundle_point R n k @^-1` U) [set z : GB | z.2 = T] ->
  (mu U <= (M*omega)%:E)%E ->
  (mu (C r) < (M*omega*r^+k)%:E)%E.
Proof.
move=> k0 /andP [r0 r1] nonintegral integral_V stationary plane mass_bound.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have [F [enclosed in_kernel covers slices]] :=
  @menne_3_7_stationary_layer_support R k l V T r integral_V r1 stationary plane.
have chosen (i : F) : exists m : nat, (0 < m)%N /\
    forall A : set X, A `<=` U `&` layer (val i) -> mu A = (m%:R%:E * H A)%E.
  exact: slices (val i) (valP i).
have [theta values] := choice chosen.
pose A (G : set X) (y : X) := G `&` layer y.
have closed_layer y : closed (layer y).
  have translate_cont : continuous (fun x : X => (x-y : X)).
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01).
    by move=> a b; rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
  exact: (@preimage_closed X X (fun x => (x-y : X)) _ (fun x _ => translate_cont x)
    (@allard_plane_carrier_closed R n k T)).
have regular_mu := radon_borel_regular measure_mu radon_mu.
have closed_measurable G : closed G -> measure_measurable mu G.
  by move=> closed_G; exact: (borel_regular_borel_measurable measure_mu regular_mu (closed_borel_set closed_G)).
have measurable_layer y : measure_measurable mu (layer y).
  exact: closed_measurable (closed_layer y).
have layer_value y x : P y = 0 -> layer y x -> Q x = y.
  move=> Py fixed.
  change (P (x-y) = x-y) in fixed.
  rewrite -(hom_as_linearE P) linearB !hom_as_linearE Py subr0 in fixed.
  by rewrite orthogonal_projector_perpE fixed subKr.
have disjoint G y z : y \in F -> z \in F -> y != z ->
    forall x, A G y x -> A G z x -> False.
  move=> Fy Fz unequal x [_ xy] [_ xz].
  have same := eq_trans (esym (layer_value y x (in_kernel y Fy) xy))
    (layer_value z x (in_kernel z Fz) xz).
  by move: unequal; rewrite same eqxx.
have sum_parts G : measure_measurable mu G ->
    mu (\bigcup_(y in [set` F]) A G y) = (\sum_(i : F) mu (A G (val i)))%E.
  move=> measurable_G.
  have measurable_parts y : y \in F -> measure_measurable mu (A G y).
    move=> _.
    exact (@measure_measurable_intersection R X mu measure_mu G (layer y) measurable_G (measurable_layer y)).
  by rewrite (@measure_finite_disjoint_additivity R X X mu measure_mu (A G) F measurable_parts (disjoint G))
    big_seq_fsetE.
have C_U : C r `<=` U by move=> x inside; exact: le_lt_trans inside r1.
pose lower := \bigcup_(y in [set` F]) A (C r) y.
have lower_C : lower `<=` C r by move=> x [y _ [Cx _]].
have missing : mu (C r `\` lower) = 0%E.
  apply: (measure_null_subset measure_mu _ (radon_support_complement_null measure_mu radon_mu)).
  move=> x [Cx no_layer] Sx; apply: no_layer.
  have [y [Fy fit]] := covers x Cx Sx.
  by exists y=> //; split.
have measurable_C := closed_measurable (C r) (@metric_closed_ball_closed R X 0 r).
have open_measurable := @radon_open_measurable R X mu radon_mu _ (@metric_open_ball_open R X 0 1).
have mass_C : mu (C r) = (\sum_(i : F) mu (A (C r) (val i)))%E.
  have measurable_lower : measure_measurable mu lower.
    apply: (@measure_measurable_countable_union R X X mu measure_mu [set` F] (A (C r))
      (finite_set_countable (finite_fset F)))=> y _.
    exact (@measure_measurable_intersection R X mu measure_mu (C r) (layer y)
      measurable_C (measurable_layer y)).
  by rewrite (measurable_lower (C r)) (setIidr lower_C) missing adde0 (sum_parts _ measurable_C).
have mass_U : ((\sum_(i : F) mu (A U (val i)))%E <= (M*omega)%:E)%E.
  rewrite -(sum_parts _ open_measurable).
  apply: le_trans _ mass_bound; apply: (measure_mono measure_mu)=> x [y _ [Ux _]]; exact: Ux.
have heights (i : F) : 0 <= N (val i) <= r.
  have inside := (ltac:(by rewrite -enclosed; exact: valP i) : (C r `&` (Q : X -> X) @` (U `&` S)) (val i)).1.
  change (is_true (mdist (0:X) (val i) <= r)) in inside.
  by rewrite inner_metric_distanceE sub0r inner_normN in inside; rewrite inner_norm_nonnegative inside.
have volume_C (i : F) :
    mu (A (C r) (val i)) = (omega*((theta i)%:R * power r (val i)))%:E.
  rewrite (values i).2; last by move=> x [Cx in_layer]; split; [exact: C_U|exact: in_layer].
  have [closed_volume _] := @menne_3_7_stationary_layer_ball_volume R n k T (val i) r
    k0 (in_kernel _ (valP i)) r0.
  by rewrite /A setIC closed_volume (andP (heights i)).2 -EFinM mulrCA.
have volume_U (i : F) :
    mu (A U (val i)) = (omega*((theta i)%:R * power 1 (val i)))%:E.
  rewrite (values i).2; last exact: subset_refl.
  have [_ open_volume] := @menne_3_7_stationary_layer_ball_volume R n k T (val i) 1
    k0 (in_kernel _ (valP i)) ltr01.
  by rewrite /A setIC open_volume (le_lt_trans (andP (heights i)).2 r1) -EFinM mulrCA.
have omega0 := (euclidean_unit_ball_volumeE R k).2.
have outer : \sum_(i : F) (theta i)%:R * power 1 (val i) <= M.
  have terms_U : (\sum_(i : F) mu (A U (val i)))%E =
      (\sum_(i : F) (omega*((theta i)%:R * power 1 (val i)))%:E)%E.
    by apply: eq_bigr=> i _; exact: volume_U.
  by move: mass_U; rewrite terms_U sumEFin -big_distrr lee_fin (mulrC M omega) (ler_pM2l omega0).
rewrite expr1n in outer.
have strict := @menne_3_7_stationary_layer_sum_strict R k F (fun i => N (val i)) theta M r
  k0 (andb_true_intro (conj r0 r1))
  (fun i => andb_true_intro (conj (andP (heights i)).1 (le_lt_trans (andP (heights i)).2 r1)))
  (fun i => (values i).1) nonintegral outer.
have inner_sum : (\sum_(i : F) (theta i)%:R * (if N (val i) <= r then power r (val i) else 0)) =
    \sum_(i : F) (theta i)%:R * power r (val i).
  by apply: eq_bigr=> i _; rewrite (andP (heights i)).2.
rewrite inner_sum in strict.
move: strict; rewrite ltr_pdivrMr ?exprn_gt0 // => strict.
rewrite mass_C.
under eq_bigr do rewrite volume_C.
rewrite sumEFin -big_distrr lte_fin (mulrC M omega) -mulrA.
by rewrite (ltr_pM2l omega0).
Qed.

End StationaryLayerBallComparison.
