(** MK2, Lemma 7.6. Use the actual inner affine error in
    the weak product formula, with the two Poincaré bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormClassOneUP NormClassOneRestriction FiniteCoordinates EuclideanLebesgueDimensions
  EuclideanLebesgueHaar EuclideanBallVolume MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevLocalIntegrability SobolevClassicalGradient SobolevClassicalDerivative.
From MK2 Require Import AreaInnerScalarAffinePoincare AreaAffineErrorClassical AreaAffineCutoffNormBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarInnerAffineError.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation J := [the finType of 'I_m].
Local Notation O r := [set x : T | NX (x-(0:T)) < r].
Local Notation hO r := (@gt_ball_norm_domain_interior R m (0:T) r).
Variables (r p : R).
Local Notation s := (r/2).
Local Notation U := (O r).
Local Notation V := (O s).
Local Notation mu := (measure_restrict Leb V).
Local Notation hm := (measure_restrict_is_measure hLeb V).
Local Notation mass := (@euclidean_unit_ball_volume R m*s^+m).
Local Notation I f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation C1 f D := (is_norm_class_one_field NX NS U f D).
Local Notation Smooth f := (norm_class_all_orders GX GS U f).
Local Notation W j := (has_weak_derivative (hO s) (gt_one_coordinate_multiindex j)).
Local Notation Len H := (fun x : T => NX (@gt_classical_gradient R m H x)).
Local Notation Q := ((2:R)^+m*s).

Theorem mk2_7_6_scalar_inner_affine_error (u : X -> R^o) (Du : X -> Hom X R^o)
    (Hu : 'I_m -> X -> Hom X R^o) (B : R) :
  (0 < m)%N -> m%:R < p -> 0 < r -> 0 <= B ->
  Smooth u -> C1 u Du ->
  (forall i, Smooth (fun x => Du x (e i)) /\ C1 (fun x => Du x (e i)) (Hu i)) ->
  (forall i j, L (fun x => Hu i x (e j))) ->
  (forall i, N (Len (Hu i)) <= B) ->
  exists (a : R) (b : Hom X R^o),
    (forall i, I (fun x : T => Du x (e i)) (b (e i)*mass)) /\
    I (fun x : T => u x-b x) (a*mass) /\
    let v x := u x-(b x+a) in
    let F i x := Du x (e i)-b (e i) in
    L v /\ N v <= m%:R*Q^+2*B /\
    (forall i, L (F i) /\ W i v (F i) /\ N (F i) <= Q*B) /\
    forall i j, W j (F i) (fun x => Hu i x (e j)).
Proof.
move=> hm0 hmP hr hB hu hDu hHu hHL hH.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have hs : 0 < s by rewrite divr_gt0 ?ltr0n.
have hsr : s < r by lra.
have hVU : V `<=` U by move=> x hx; exact: lt_trans hx hsr.
have hKO : [set x : XT | NX (x-(0:XT)) <= s] `<=` U.
  by move=> x hx; exact: le_lt_trans hx hsr.
have hMass0 : 0 <= mass by rewrite mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R m).2.
have hMass : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eV : V=[set x : T | `|x-(0:T)| < s] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite eV euclidean_ball_measure.
have hLoc f := @gt_7_22_lp_locally_integrable R m V p mass f hp hMass0 hMass.
have [a [b [hb [ha [hD [hv [hVL hVN]]]]]]] :=
  @mk2_7_6_inner_scalar_affine_poincare R m s p U (hO r) u Du Hu hm0 (ltW hp)
    hs hKO hDu (fun i => (hHu i).2).
exists a,b; split; first exact hb.
split; first exact ha.
pose v x := u x-(b x+a).
pose F i x := Du x (e i)-b (e i).
have hQ : 0 <= Q by rewrite mulr_ge0 ?exprn_ge0 ?ler0n ?(ltW hs).
have hFI i : N (F i) <= Q*B := le_trans (hD i).2.2 (ler_wpM2l hQ (hH i)).
have hL i : L (F i) := (hD i).1.
have hP x : `|Len (fun y => Du y-b) x| <= \sum_(i : J) `|F i x|.
  rewrite ger0_norm ?inner_norm_nonnegative // -(@inner_norm_topologyE R X _ hX).
  apply: le_trans (EuclideanLebesgueHaar.euclidean_norm_coordinate_sum _) _.
  by apply: ler_sum=> i _; rewrite /gt_classical_gradient ffunE -(scaleN1r b) hom_addE hom_scaleE scaleN1r.
have hSum := @mk2_7_6_affine_gradient_poincare_sum R T mu hm p (ltW hp) m
  _ F Q B hVL hL hQ hB hP hFI.
have hV1 : C1 v (fun x => Du x-b).
  exact: (@mk2_7_6_smooth_affine_error R m R^o NS GS U (hO r) u Du a b hu hDu).2.
have hF1 i : C1 (F i) (Hu i).
  have h := (@mk2_7_6_smooth_affine_error R m R^o NS GS U (hO r)
    (fun x => Du x (e i)) (Hu i) (b (e i)) 0 (hHu i).1 (hHu i).2).2.
  have ev : (fun x => Du x (e i)-((0:Hom X R^o) x+b (e i)))=F i by apply: funext=> x; rewrite hom_zeroE add0r.
  have ed : (fun x => Hu i x-0)=Hu i by apply: funext=> x; rewrite subr0.
  by rewrite ev ed in h.
split; first exact hv.
split.
- have h := le_trans hVN (ler_wpM2l hQ hSum).
  have he : Q*(m%:R*Q*B) = m%:R*Q^+2*B by ring.
  by rewrite he in h.
split.
- move=> i; split; first exact (hL i).
  split; last exact (hFI i).
  have hC1 := norm_class_one_field_open_restriction hVU (hO s) hV1.
  have hWeak := @gt_7_22_classical_first_weak_derivative R m V (hO s) v
    (fun x => Du x-b) i hC1 (hLoc _ hv).
  have he : (fun x => (Du x-b) (e i))=F i.
    by apply: funext=> x; rewrite -(scaleN1r b) hom_addE hom_scaleE scaleN1r.
  by rewrite he in hWeak; exact: (hWeak (hLoc _ (hL i))).
move=> i j.
exact: (@gt_7_22_classical_first_weak_derivative R m V (hO s) (F i) (Hu i) j
  (norm_class_one_field_open_restriction hVU (hO s) (hF1 i)) (hLoc _ (hL i)) (hLoc _ (hHL i j))).
Qed.
End ScalarInnerAffineError.
