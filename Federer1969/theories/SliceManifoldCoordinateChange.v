(** Federer (1969), 4.3.13, p. 452: independence under a change of
    coordinates on the target. For a compact flat input, the change
    and its inverse are needed only around the relevant part of the
    coordinate range. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom NormMetric NormDifferentialUP NormDifferentialDirectional
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps
  EuclideanLebesgueDimensions ExteriorDeterminant LipschitzUP MetricLocalLipschitzComposition
  CurrentSpaces CurrentPointEvaluation FlatCurrentsUP MapSliceBallForm MapSliceDefinition
  MapSliceSmoothLimit SlicePropertiesDegreeLocal SlicePropertiesDegreeLipschitz
  SlicePropertiesDegreeCurrents MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldCoordinateChange.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j k : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := [the metricType R of real_norm_metric_space hNX].
Local Notation YT := [the metricType R of real_norm_metric_space hNY].
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : Y => True).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation spt d := (@current_support R h2 N U hU d).
Local Notation test d := (@current_value R h2 N U hU d).
Local Notation Slice f hf T hT := (@map_slice R h2 N n k U hU f hf T hT).
Local Notation At f hf T hT := (@is_map_slice_at R h2 N n k U hU f hf T hT).
Local Notation Quot f hf T hT := (@map_slice_ball_quotient R h2 N n k U hU f hf T hT).

(** Source for [slice_manifold_chart_map_locality]: the coordinate
    construction in Federer 4.3.13, p. 452, uses only the map near
    the support of the localised input, by 4.1.14, p. 371, and the
    definition of a slice in 4.3.1, p. 437. *)
Lemma slice_manifold_chart_map_locality (W : set X)
    (hW : forall x, W x -> norm_domain_interior NX W x) (hWU : W `<=` U)
    (f f' : X -> Y) (hf : @is_locally_metric_lipschitz R XT YT U f)
    (hf' : @is_locally_metric_lipschitz R XT YT U f')
    (hAgree : forall x, W x -> f x = f' x)
    (T : C (k + n)) (hT : flat (k + n) T) (hTW : spt (k + n) T `<=` W) y :
  Slice f hf T hT y = Slice f' hf' T hT y.
Proof.
have hQuot r : Quot f hf T hT y r = Quot f' hf' T hT y r.
  rewrite /map_slice_ball_quotient.
  by rewrite (@map_slice_form_contraction_locality R h2 N j k U hU W hW hWU
    f f' hf hf' hAgree T hT hTW (map_slice_ball_form h2 y r)
    (map_slice_ball_form_baire h2 y r)).
have hTest psi : (fun r => test k (Quot f hf T hT y r) psi) =
    (fun r => test k (Quot f' hf' T hT y r) psi).
  by apply: funext=> r; rewrite hQuot.
have hAt : [set P : C k | At f hf T hT y P] = [set P : C k | At f' hf' T hT y P].
  apply/seteqP; split=> P hP psi.
  - by rewrite -hTest; exact: hP psi.
  - by rewrite hTest; exact: hP psi.
by rewrite /map_slice hAt.
Qed.

Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable g : Y -> Y.
Hypothesis hg : @is_locally_metric_lipschitz R YT YT Full g.
Variable inverse : Y -> Y.
Hypothesis hInverse : @is_metric_lipschitz R YI YI Full inverse.
Variable W : set Y.
Hypothesis hCancel : forall y, W y -> inverse (g y) = y.
Variable sign : Y -> R.
Variable D : Y -> Hom Y Y.
Hypotheses (hD : forall y, W y -> has_norm_differential NY NY Full g y (D y))
  (hSign : forall y, W y -> Num.sg (@euclidean_det R n (hom_as_linear (D y))) = sign y).
Local Notation gf := (fun x => g (f x)).
Local Notation hgf := (@metric_local_lipschitz_composition R XT YT YT U Full
  f g (fun _ _ => Logic.I) hf hg).

(** Source for [slice_manifold_coordinate_change]: the coordinate
    sign formula of Federer 4.3.13, p. 452, by the fibre sum of
    4.3.2(6), pp. 438–439. The exceptional set is pulled back on
    the chart via its inverse and 2.10.11, p. 176. The other
    summands vanish by the slice support law, 4.3.1, p. 437. *)
Theorem slice_manifold_coordinate_change (T : C (k + n)) (hT : flat (k + n) T) :
  (forall x, spt (k + n) T x -> W (f x)) ->
  measure_almost_everywhere Leb [set y | W y ->
    Slice gf hgf T hT (g y) = sign y *: Slice f hf T hT y].
Proof.
move=> hSupp.
have hDegree := @federer_4_3_2_6 R h2 N n k U hU f hf g hg T hT.
pose Good z := exists (F : {fset Y}) (A : Y -> Hom Y Y),
  [/\ forall y, y \in F -> g y = z,
   forall y, g y = z -> has_norm_differential NY NY Full g y (A y),
   forall y, g y = z -> y \notin F -> Slice f hf T hT y = 0 &
   Slice gf hgf T hT z = \sum_(y <- F)
     Num.sg (@euclidean_det R n (hom_as_linear (A y))) *: Slice f hf T hT y].
have hNull : Leb (inverse @` (~` Good)) = 0 :=
  @slice_degree_null_image R n inverse hInverse (~` Good) hDegree.
have hAlmost : measure_almost_everywhere Leb (~` (inverse @` (~` Good))).
  by rewrite /measure_almost_everywhere setCK.
apply: (measure_almost_everywhere_mono hLeb _ hAlmost)=> y hy hY.
have [F [A [hF hA hOutside hSum]]] : Good (g y).
  have hGood : Good (g y).
    apply/not_notP=> hBad; apply: hy.
    exists (g y); [exact: hBad | exact: (@hCancel y hY)].
  exact: hGood.
have hZero t : g t = g y -> t != y -> Slice f hf T hT t = 0.
  move=> ht hty; apply: slice_degree_slice_off_image=> x hx hfx.
  have hW : W t by rewrite -hfx; exact: hSupp x hx.
  have he : t = y by rewrite -(@hCancel t hW) -(@hCancel y hY) ht.
  by rewrite he eqxx in hty.
have hAy : A y = D y := norm_differential_unique hNY hNY (hA y (erefl _)) (@hD y hY).
change (Slice gf hgf T hT (g y) = sign y *: Slice f hf T hT y).
rewrite hSum.
case: (boolP (y \in F))=> hyF.
- rewrite (big_fsetD1 _ hyF) /= hAy (@hSign y hY).
  have hRest : (\sum_(t <- (F `\ y)%fset)
      Num.sg (@euclidean_det R n (hom_as_linear (A t))) *: Slice f hf T hT t) = 0.
    rewrite big_seq; apply: big1=> t; rewrite !inE=> /andP [hty htF].
    by rewrite (hZero t (hF t htF) hty) scaler0.
  by rewrite hRest addr0.
- have hNone : (\sum_(t <- F)
      Num.sg (@euclidean_det R n (hom_as_linear (A t))) *: Slice f hf T hT t) = 0.
    rewrite big_seq; apply: big1=> t htF.
    have hty : t != y by apply/eqP=> he; move: htF; rewrite he (negbTE hyF).
    by rewrite (hZero t (hF t htF) hty) scaler0.
  by rewrite hNone (hOutside y (erefl _) hyF) scaler0.
Qed.
End SliceManifoldCoordinateChange.
