(** MK2, Remark 3.7. The local upper length comparison uses
    the class-one neighbourhood retraction onto the submanifold. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground CurveVariationUP MetricCurveLocalization
  ExtendedRealOrderTopology ExtendedRealBounds LipschitzUP LipschitzBasic
  LipschitzIntervalRetraction LipschitzCurveVariation
  StieltjesSubstitution NormedAffineCurve NormRegularity NormClassOneLocalLipschitz
  RetractionUP EuclideanSubmanifoldUP SubmanifoldNeighbourhoodRetraction
  RiemannianCurveCost.
From MK2 Require Import IntrinsicCurveLength IntrinsicDistance.
From MK2 Require Import IntrinsicLengthVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicDistanceLocalComparison.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).

(** Source for [mk2_intrinsic_curve_length_lipschitz_bound]: the
    Lipschitz bound controls the curve's length in Federer 3.2.46,
    used for the local comparison in MK2 3.7. *)
Lemma mk2_intrinsic_curve_length_lipschitz_bound (M : set EM) x y (C : RM -> EM)
    a b L : (a < b)%R -> is_riemannian_admissible_curve M x y C a b ->
  @is_metric_lipschitz_bound R [the metricType R of RM] [the metricType R of EM]
    `[a,b] C L ->
  mk2_intrinsic_curve_length C a b <= (L * (b-a))%:E.
Proof.
move=> hab hC hL.
rewrite (mk2_intrinsic_curve_length_variation hab hC).
pose D := fun t : RM => C (segment_retraction a b t).
have e : curve_variation C a b = curve_variation D a b.
  apply: metric_curve_variation_equal_on=> t ht.
  exact: esym (metric_curve_retraction_agreement C ht).
rewrite e.
have hD := @metric_curve_retraction_lipschitz R [the metricType R of EM]
  C a b L (ltW hab) hL.
apply: lipschitz_curve_variation_bound=> t u.
exact: (hD.2 t u I I).
Qed.

(** Source for [mk2_intrinsic_distance_local_upper]: the upper
    neighbourhood comparison of MK2 3.7, using the straight segment
    in Federer 3.2.46 followed by the class-one retraction of 3.1.20. *)
Theorem mk2_intrinsic_distance_local_upper (M : set EM) m
    (hM : @is_euclidean_submanifold R n m 1 M) (x : EM) :
  M x -> exists L r : R, (0 < L)%R /\ (0 < r)%R /\ forall y : EM,
    M y -> (N (y-x) < r)%R -> mk2_intrinsic_distance M x y <= (L*N (y-x))%:E.
Proof.
move=> hx.
have [A [f [_ hf]]] := submanifold_neighbourhood_retraction hM.
have hClass := (norm_class_firstP hN hN A f).1 (norm_retraction_class hf).
have [L [r [hL [hr [hA hLocal]]]]] := @norm_class_one_local_lipschitz R E E N N hN hN
  A f x (norm_retraction_subset hf hx) hClass.
exists L,r; split=> //; split=> // y hy hNear.
pose S := fun t : RM => (x+t*:(y-x))%R.
pose C := fun t : RM => f (S t).
have hIn (t : RM) : (0 <= t <= 1)%R -> (N (S t-x) < r)%R.
  move=> /andP [ht0 ht1]; rewrite /S addrAC subrr add0r inner_normZ ger0_norm //.
  apply: le_lt_trans _ hNear.
  have hBound := ler_wpM2r (inner_norm_nonnegative hP (y-x)) ht1.
  by rewrite mul1r in hBound.
have hLip : @is_metric_lipschitz_bound R [the metricType R of RM]
    [the metricType R of EM] `[0%R,1%R] C (L*N (y-x))%R.
  split; first exact: mulr_ge0 (ltW hL) (inner_norm_nonnegative _ _).
  move=> t u ht hu.
  have t01 : (0 <= t <= 1)%R by move: ht; rewrite /mkset in_itv /=.
  have u01 : (0 <= u <= 1)%R by move: hu; rewrite /mkset in_itv /=.
  rewrite inner_metric_distanceE /C.
  apply: le_trans (hLocal _ _ (hIn t t01) (hIn u u01)) _.
  rewrite -mulrA; apply: ler_wpM2l; first exact: ltW hL.
  exact: ((@euclidean_affine_curve_lipschitz R n x (y-x)).2 t u I I).
have hC : is_riemannian_admissible_curve M x y C 0%R 1%R.
  split; first exact: ler01.
  split; first exact: metric_lipschitz_of_bound hLip.
  split.
  - move=> t ht; exact (@norm_retraction_range R E N hN A M f 1 hf
      (S t) (hA _ (hIn t ht))).
  - split.
    + by rewrite /C /S scale0r addr0 (norm_retraction_fixed hf hx).
    + by rewrite /C /S scale1r addrC subrK (norm_retraction_fixed hf hy).
have hLength := mk2_intrinsic_curve_length_lipschitz_bound ltr01 hC hLip.
rewrite subr0 mulr1 in hLength.
apply: le_trans _ hLength.
apply: extended_real_inf_lower.
by exists C,0%R,1%R; repeat split=> //; exact: ltr01.
Qed.

(** Source for [mk2_intrinsic_distance_neighbourhoods]: MK2 3.7,
    the balls for the intrinsic distance and the inherited
    Euclidean balls determine the same neighbourhoods on M. *)
Theorem mk2_intrinsic_distance_neighbourhoods (M : set EM) m
    (hM : @is_euclidean_submanifold R n m 1 M) (x : EM) (P : set EM) :
  M x ->
  (exists r : R, (0 < r)%R /\ forall y : EM,
    M y -> mk2_intrinsic_distance M x y < r%:E -> P y) <->
  (exists r : R, (0 < r)%R /\ forall y : EM,
    M y -> (N (y-x) < r)%R -> P y).
Proof.
move=> hx; split.
- move=> [e [he hPSet]].
  have [L [r [hL [hr hUpper]]]] := mk2_intrinsic_distance_local_upper hM hx.
  have hPos : (0 < e/L)%R by rewrite divr_gt0.
  exists (Num.min r (e/L))%R; split; first by rewrite lt_min hr hPos.
  move=> y hy; rewrite lt_min=> /andP [hNear hSmall].
  have hBound := hUpper y hy hNear.
  apply (hPSet y hy); apply: le_lt_trans hBound _.
  by rewrite lte_fin mulrC -ltr_pdivlMr.
- move=> [r [hr hPSet]]; exists r; split=> // y hy hNear.
  apply (hPSet y hy).
  have hLower := le_lt_trans (mk2_intrinsic_distance_lower M x y) hNear.
  by move: hLower; rewrite lte_fin inner_metric_distanceE -[(x-y)%R]opprB inner_normN.
Qed.
End IntrinsicDistanceLocalComparison.
