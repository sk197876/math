(** Federer (1969), 4.5.5 and 4.5.9(5), pp. 477–478 and 492.
    The two strict halves of a centered ball have the same volume.
    Their separating hyperplane is Lebesgue null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric Bilinear BilinearNegation EuclideanAdditiveGroup
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  EuclideanReflectionTranslation EuclideanProjectionKernelNull
  EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls
  TopologicalBorel BorelRegularMeasureUP MeasureUP MeasureBasic
  MeasureRestriction MeasurePushforward MeasureFiniteClosure
  MeasureFiniteAdditivity MeasureNullModification
  MetricDensities PositiveRadiusLimitCongruence
  GaussGreenExteriorNormal GaussGreenExteriorNormalUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenHalfBallDensity.
Variable R : realType.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hInner).
Local Notation N := (inner_norm hInner).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Variables a u : X.
Hypothesis hu : N u = 1.
Local Notation P := (@gauss_green_exterior_halfspace R n a u).
Local Notation Q := (@gauss_green_interior_halfspace R n a u).
Local Notation Z := [set x : X | ip (x-a) u = 0].
Local Notation B r := (metric_closed_ball a r).

(** Source for [gauss_green_centered_hyperplane_null]: translating
    the linear kernel gives the affine null set separating the two
    open phases in 4.5.5, p. 477. *)
Local Lemma gauss_green_centered_hyperplane_null : Leb Z = 0%E.
Proof.
have hU : ip u u = 1.
  by rewrite -(@inner_norm_sqr R (R_n R n) ip hInner u) hu expr1n.
have hK := @euclidean_unit_normal_hyperplane_null R n ord0 u hU.
have e : Z = [set a + y | y in [set x : X | ip x u = 0]].
  apply/seteqP; split.
  - move=> x hx; exists (x-a); first exact hx.
    by rewrite addrCA subrr addr0.
  by move=> x [y hy <-]; rewrite /= addrAC subrr add0r.
by rewrite e euclidean_lebesgue_translation.
Qed.

(** Source for [gauss_green_half_ball_volume]: the density one-half
    of the two straight phases used in Federer 4.5.9(5), p. 492. *)
Lemma gauss_green_half_ball_volume r (hr : 0 < r) :
  Leb (P `&` B r) = (euclidean_unit_ball_volume R n * r^+n / 2)%:E /\
  Leb (Q `&` B r) = (euclidean_unit_ball_volume R n * r^+n / 2)%:E.
Proof.
pose f x := a+a-x.
have eF x : f x-a = -(x-a) by rewrite /f opprB [a+a-x]addrAC addrK.
have eQ : f @^-1` (Q `&` B r) = P `&` B r.
  apply: funext=> x; apply: propext.
  rewrite /preimage /gauss_green_interior_halfspace
    /gauss_green_exterior_halfspace /= eF
    (bilNl (@euclidean_inner_bilinear R n)) oppr_lt0.
  have eB : B r (f x) <-> B r x.
    by rewrite /metric_closed_ball /= !inner_metric_distanceE
      -[a-f x]opprB eF opprK -[a-x]opprB inner_normN.
  by rewrite (propext eB).
have e := congr1 (fun m => m (Q `&` B r))
  (@euclidean_reflection_translation_measure R n (a+a)).
change (Leb (f @^-1` (Q `&` B r)) = Leb (Q `&` B r)) in e.
rewrite eQ in e.
have hMeasP : measure_measurable Leb (P `&` B r).
  have hBorel := euclidean_lebesgue_borel_regular R n.
  apply: (@measure_measurable_intersection R X Leb hm P (B r));
    apply: (borel_regular_borel_measurable hm hBorel).
  - exact: open_borel_set (@gauss_green_exterior_halfspace_open R n a u hu).
  exact: (@closed_borel_set X (B r) (@metric_closed_ball_closed R X a r)).
have hDis : forall x, (P `&` B r) x -> ~ (Q `&` B r) x.
  move=> x [hp _] [hq _].
  by move: (lt_trans hp hq); rewrite ltxx.
have eN : Leb ((P `&` B r) `|` (Q `&` B r)) = Leb (B r).
  apply: (@measure_null_modification_value R X Leb hm _ _ Z
    gauss_green_centered_hyperplane_null).
  move=> x hx; split; first by case=> [[_ hxB]|[_ hxB]].
  move=> hBall; case: (ltP 0 (ip (x-a) u))=> hp; first by left; split.
  right; split; last exact hBall.
  change (is_true (ip (x-a) u < 0)).
  by rewrite lt_neqAle hp andbT; apply/eqP.
have eAdd := @measure_disjoint_union R X Leb (P `&` B r) (Q `&` B r)
  hMeasP hDis.
rewrite eN -e euclidean_closed_ball_normalized_volume ?ltW // in eAdd.
have hF : Leb (P `&` B r) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm _)).
  have hSub : (P `&` B r) `<=` B r by move=> x [_ hx].
  apply: le_lt_trans (@measure_mono R X Leb hm _ _ hSub) _.
  by rewrite euclidean_closed_ball_normalized_volume ?ltW // ltry.
pose w := fine (Leb (P `&` B r)).
have eW : Leb (P `&` B r) = w%:E by rewrite /w fineK.
rewrite eW -EFinD in eAdd.
have hW := EFin_inj eAdd.
have eHalf : w = euclidean_unit_ball_volume R n * r^+n / 2 by lra.
by rewrite -e eW eHalf.
Qed.

End GaussGreenHalfBallDensity.
