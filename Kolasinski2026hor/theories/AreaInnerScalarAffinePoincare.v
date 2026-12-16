(** MK2, Lemma 7.6. Choose the affine comparison on the
    half ball and apply (7.45) to the function and each first partial. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormClassOneUP NormDifferentialUP
  NormDifferentialDirectional NormDifferentialArithmetic NormDifferentialLinear
  NormBoundedLinearTopology NormFiniteLinearBound FiniteCoordinates EuclideanCoordinateHom
  EuclideanLebesgueDimensions EuclideanBallVolume MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMeanPoincareLocal SobolevClassicalGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerScalarAffinePoincare.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (s p : R) (O : set X).
Hypothesis hO : forall x, O x -> norm_domain_interior NX O x.
Local Notation B := [set x : T | NX (x-(0:T)) < s].
Local Notation K := [set x : XT | NX (x-(0:XT)) <= s].
Local Notation mu := (measure_restrict Leb B).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation I f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation mass := (@euclidean_unit_ball_volume R m*s^+m).
Local Notation len D := (fun x : T => NX (@gt_classical_gradient R m D x)).
Local Notation C1 f D := (is_norm_class_one_field NX NS O f D).

Theorem mk2_7_6_inner_scalar_affine_poincare (u : X -> R^o)
    (D : X -> Hom X R^o) (H : 'I_m -> X -> Hom X R^o) :
  (0 < m)%N -> 1 <= p -> 0 < s -> K `<=` O -> C1 u D ->
  (forall i, C1 (fun x => D x (e i)) (H i)) ->
  exists (a : R) (b : Hom X R^o),
    (forall i, I (fun x : T => D x (e i)) (b (e i)*mass)) /\
    I (fun x : T => u x-b x) (a*mass) /\
    (forall i, L (fun x : T => D x (e i)-b (e i)) /\ L (len (H i)) /\
      N (fun x : T => D x (e i)-b (e i)) <= (2:R)^+m*s*N (len (H i))) /\
    L (fun x : T => u x-(b x+a)) /\ L (len (fun x => D x-b)) /\
    N (fun x : T => u x-(b x+a)) <= (2:R)^+m*s*N (len (fun x => D x-b)).
Proof.
move=> hm hp hs hKO hDu hH.
have hMean i := @gt_7_45_local_class_one_ball_mean_poincare R m p s (0:T) O hO
  (fun x => D x (e i)) (H i) hm hp hs hKO (hH i).
have [t ht] := choice hMean.
pose b := @coordinate_hom R m R^o (fun i => t i/mass).
have eb i : b (e i)=t i/mass.
  rewrite /b coordinate_homE (bigD1 i) //=.
  have he : e i i = 1 by rewrite /coordinate_basis ffunE eqxx.
  rewrite he scale1r big1 ?addr0 //.
  by move=> j hj; rewrite /coordinate_basis ffunE (negbTE hj) scale0r.
have hMass : 0 < mass by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R m).2.
have hI i : I (fun x : T => D x (e i)) (b (e i)*mass).
  rewrite eb divfK ?gt_eqF //; exact (ht i).1.
have hW i : L (fun x : T => D x (e i)-b (e i)) /\ L (len (H i)) /\
    N (fun x : T => D x (e i)-b (e i)) <= (2:R)^+m*s*N (len (H i)).
  by rewrite eb; exact (ht i).2.
pose v x := u x-b x.
have hB := @norm_finite_linear_bounded R X R^o NX NS GX GS m e (@coordinate_basisP R m) (-b).
have hC1 : norm_class GX GS O v 1%N.
  have hu : norm_class GX GS O u 1%N by apply/(norm_class_firstP GX GS); exists D.
  have hb : norm_class GX GS O (-b) 1%N := @norm_class_linear R X R^o NX NS GX GS O (-b) 1%N hO hB.
  have eU : (fun x => u x+(-b) x)=v.
    by apply: funext=> x; rewrite /v -[(-b)]scaleN1r hom_scaleE scaleN1r.
  by rewrite -eU; exact (norm_class_add hu hb).
have [Dv hDv] := (@norm_class_firstP R X R^o NX NS GX GS O v).1 hC1.
have eDv x : O x -> Dv x=D x-b.
  move=> hx.
  have hb := @norm_differential_linear R X R^o NX NS GX GS O x (-b) (hO hx) hB.
  have eU : (fun x => u x+(-b) x)=v.
    by apply: funext=> y; rewrite /v -[(-b)]scaleN1r hom_scaleE scaleN1r.
  have hd := @norm_differential_add R X R^o NX NS GS O u (-b) x (D x) (-b)
    (norm_class_one_differential hDu hx) hb.
  rewrite eU in hd.
  exact (norm_differential_unique GX GS (norm_class_one_differential hDv hx) hd).
have hDfull : C1 v (fun x => D x-b).
  constructor; first exact (norm_class_one_zero hDv).
  - move=> x hx; by rewrite -eDv //; exact: (norm_class_one_differential hDv hx).
  move=> x hx eps he.
  have [d [hd hB0]] := norm_class_one_continuity hDv hx he.
  by exists d; split=> // y hy hY u0; rewrite -!eDv //; exact: hB0.
have [q [hq [hQ [hGrad hEst]]]] := @gt_7_45_local_class_one_ball_mean_poincare R m p s (0:T) O hO
  v (fun x => D x-b) hm hp hs hKO hDfull.
exists (q/mass),b; split; first exact hI.
split; first by rewrite divfK ?gt_eqF.
split; first exact hW.
have eqF : (fun x : T => u x-(b x+q/mass))=(fun x : T => v x-q/mass).
  apply: funext=> x; rewrite /v; ring.
by rewrite eqF.
Qed.
End InnerScalarAffinePoincare.
