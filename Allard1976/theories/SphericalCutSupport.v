(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    The open-ball restriction is compactly supported. Its first
    variation is supported on the sphere and on the original support. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP MetricClosedBalls Hom HausdorffMeasure
  SubmanifoldCompactChartExistence TopologicalBorel MeasureUP MeasureBasic MeasurePushforward
  MeasureRestriction MeasureSplit MeasureSupportUP MeasureSupport MeasureAlmostBasic RadonMeasureUP NonnegativeSum NonnegativeSumCountable
  StructureEuclideanFiniteRadon.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional AllardFirstVariationLocality
  AllardSuperlevelVariation AllardZeroSetTangency AllardBesicovitchMeasures.
From Allard1976 Require Import TwoBoundaryPointsSegment.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutSupport.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation E := (R_n R n).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation H := (@hausdorff_measure R X 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Variables (V : set GB -> \bar R) (a : X) (r : R).
Local Notation B := (@metric_open_ball R X a r).
Local Notation C := (@metric_closed_ball R X a r).
Local Notation W := (measure_restrict V (pi @^-1` B)).
Local Notation mu := (varifold_weight V).
Local Notation weight := (varifold_weight W).
Local Notation variation := (total_first_variation W).
Local Notation sphere := [set x : X | mdist a x=r].

Theorem allard_almgren_3_spherical_cut_support :
  is_varifold V -> total_first_variation V B = 0%E ->
  is_varifold W /\ compact (measure_support weight) /\
  measure_support variation `<=` measure_support mu `&` sphere.
Proof.
move=> is_V stationary.
have open_B := metric_open_ball_open a r.
have closed_C := @metric_closed_ball_closed R X a r.
have borel_preimage : borel_set (pi @^-1` B).
  by apply: open_borel_set; exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n 1) B open_B).
have is_W := slice_restrict_varifold is_V borel_preimage.
have only_weight : measure_support weight `<=` C.
  move=> x support_x; apply: contrapT=> outside.
  move: support_x; rewrite measure_support_formula; move=> excluded; apply: excluded.
  exists (~` C); last exact outside.
  split; first exact: closed_openC closed_C.
  rewrite /varifold_weight /measure_pushforward /measure_restrict.
  have empty : pi @^-1` B `&` pi @^-1` (~` C) = set0.
    apply/seteqP; split=> // z [inside away].
    exact: away (ltW inside).
  by rewrite empty (measure_empty (varifold_measure is_V)).
have weight_subset : measure_support weight `<=` measure_support mu.
  move=> x support_x.
  apply: (measure_support_neighborhood_law (measure_support_specification mu) x).2=> O open_O Ox null.
  apply: ((measure_support_neighborhood_law (measure_support_specification weight) x).1 support_x O open_O Ox).
  rewrite /varifold_weight /measure_pushforward /measure_restrict.
  apply: (@measure_null_subset R GB V (varifold_measure is_V) _ (pi @^-1` O))=> // z [].
have off_weight := total_first_variation_support_null is_W.
have support_variation : measure_support variation `<=` measure_support weight.
  move=> x support_x; apply: contrapT=> outside.
  have open_outside : open (~` measure_support weight : set X) := closed_openC (@measure_support_closed R X weight).
  exact: ((measure_support_neighborhood_law (measure_support_specification variation) x).1
    support_x _ open_outside outside off_weight).
have same_on_ball D : D `<=` pi @^-1` B -> W D=V D.
  move=> DB; rewrite /measure_restrict.
  congr (V _); apply/seteqP; split=> z; first by move=> [].
  by move=> Dz; split=> //; exact: DB.
have null_inside := @allard_first_variation_locality R n 1 W V B is_W is_V open_B same_on_ball B (@subset_refl _ B).
rewrite stationary in null_inside.
split=> //; split.
- exact: (@subclosed_compact X (measure_support weight) C
    (@measure_support_closed R X weight) (@euclidean_inner_closed_ball_compact R n a r) only_weight).
move=> x support_x.
have x_weight := support_variation x support_x.
split; first exact: weight_subset x x_weight.
have xC : mdist a x <= r := only_weight x x_weight.
have outside : ~ B x.
  move=> Bx; move: support_x; rewrite measure_support_formula; move=> excluded; apply: excluded.
  by exists B.
have r_le : r <= mdist a x by rewrite leNgt; apply/negP; exact outside.
by apply/eqP; rewrite eq_le xC r_le.
Qed.

Theorem allard_almgren_3_spherical_cut_radon_of_local_finiteness b :
  r < b -> is_varifold V -> total_first_variation V B = 0%E ->
  (variation (@metric_open_ball R X a b) < +oo)%E -> is_radon_measure variation.
Proof.
move=> rb is_V stationary finite_on_ball.
have [is_W [_ boundary]] := allard_almgren_3_spherical_cut_support is_V stationary.
have measure_var := total_first_variation_is_measure is_W.
have null_outside := @allard_support_complement_null R n variation measure_var.
have covered : setT `<=` @metric_open_ball R X a b `|` (~` measure_support variation).
  move=> x _; case: (pselect (measure_support variation x))=> supported; last by right.
  left; have on_sphere := (boundary x supported).2.
  change (is_true (mdist a x < b)); by rewrite on_sphere.
have bound := measure_binary_cover measure_var covered.
rewrite null_outside adde0 in bound.
exact: (@structure_euclidean_finite_borel_radon R n variation measure_var
  (total_first_variation_borel_regular is_W) (le_lt_trans bound finite_on_ball)).
Qed.

Local Lemma allard_almgren_3_spherical_cut_nonzero :
  0 < r -> measure_support mu a -> W setT <> 0%E.
Proof.
move=> r0 centre.
have aB : B a by rewrite /metric_open_ball /mkset mdistxx.
rewrite /measure_restrict setIT; change (mu B <> 0%E).
exact: ((measure_support_neighborhood_law (measure_support_specification mu) a).1 centre B
  (metric_open_ball_open a r) aB).
Qed.

Theorem allard_almgren_3_spherical_cut_minimum :
  0 < r -> measure_support mu a -> is_varifold V -> total_first_variation V B = 0%E ->
  is_radon_measure variation ->
  exists x y : X, [ /\ (measure_support mu `&` sphere) x, (measure_support mu `&` sphere) y & x != y ].
Proof.
move=> r0 centre is_V stationary radon_variation.
have [is_W [compact_weight in_sphere]] := allard_almgren_3_spherical_cut_support is_V stationary.
have [x [y [x_support y_support distinct]]] := @allard_almgren_3_1_a_euclidean R n W
  is_W radon_variation compact_weight (allard_almgren_3_spherical_cut_nonzero r0 centre).
by exists x,y; split=> //; exact: in_sphere.
Qed.

Theorem allard_almgren_3_spherical_cut_segment (x y : X) :
  0 < r -> measure_support mu a -> is_varifold V -> total_first_variation V B = 0%E ->
  is_radon_measure variation -> x != y -> measure_support mu `&` sphere `<=` [set x; y] ->
  exists (d : R) (T : G),
    [ /\ 0 < d, (set_val T : Hom E E) (y-x) = y-x &
      forall A : set GB,
        W A = (d%:E * H ([set (x+t*:(y-x) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
          (fun z : X => ((z,T) : GB)) @^-1` A))%E ].
Proof.
move=> r0 centre is_V stationary radon_variation distinct two.
have [is_W [compact_weight in_sphere]] := allard_almgren_3_spherical_cut_support is_V stationary.
exact: (@allard_almgren_3_1_b_euclidean R n W is_W radon_variation compact_weight
  (allard_almgren_3_spherical_cut_nonzero r0 centre) x y distinct (subset_trans in_sphere two)).
Qed.

Theorem allard_almgren_3_spherical_cut_count_lower (S : set X) :
  0 < r -> measure_support mu a -> is_varifold V -> total_first_variation V B = 0%E ->
  is_radon_measure variation -> measure_support mu `&` sphere `<=` S ->
  (2 <= nonnegative_sum (S `&` sphere) (fun _ => (1:R)%:E))%E.
Proof.
move=> r0 centre is_V stationary radon_variation included.
have [x [y [x_sphere y_sphere distinct]]] := allard_almgren_3_spherical_cut_minimum r0 centre is_V stationary radon_variation.
pose P := [fset x; y]%fset.
have inside z : z \in P -> (S `&` sphere) z.
  rewrite /P !inE; move/orP=> [/eqP ->|/eqP ->].
  - exact: (conj (included x x_sphere) x_sphere.2).
  exact: (conj (included y y_sphere) y_sphere.2).
have bound := @nonnegative_finite_threshold_bound R X (S `&` sphere) (fun _ => (1:R)%:E) P 1
  (fun z hz => conj (inside z hz) (lexx _)).
have card_P : #|`P| = 2%N.
  by rewrite /P cardfs2 distinct.
by rewrite card_P mulr1 in bound.
Qed.

End SphericalCutSupport.
