(** Federer (1969), 4.3.10, p. 447: the affine change of
    the second target variable has determinant t^n. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness InnerMetric EuclideanLinearMaps ExteriorDeterminant
  EuclideanLebesgueDeterminant EuclideanAffineSubsetIntegral
  EuclideanLebesgueDimensions MetricClosedBalls TopologicalBorel BorelRegularMeasureUP
  MeasureUP MeasureSubsetIntegral PartialFunctionUP PartialFunctionPrecomposition
  ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_holder_affine_ball_integral]: the substitution
    in the second target variable of Federer 4.3.10, p. 447,
    by the linear image measure of 2.7.16(1), pp. 134–135,
    and the image integral of 2.4.18(1), p. 90. *)
Lemma slice_holder_affine_ball_integral (R : realType) n
    (a c : inner_metric_space (@euclidean_inner_productP R n)) (r t : R)
    (F : partial_function (R_n R n) (extended_real_line R)) I :
  0 < t ->
  (is_measure_subset_integral (@euclidean_lebesgue_measure R n) (metric_closed_ball c r)
    (partial_function_precompose (fun z : R_n R n => a+t*:(z-a)) F) I <->
  is_measure_subset_integral (@euclidean_lebesgue_measure R n)
    (metric_closed_ball (a+t*:(c-a)) (t*r)) F ((t ^+ n)%:E * I)%E).
Proof.
move=> ht.
pose E := inner_metric_space (@euclidean_inner_productP R n).
pose X := R_n R n.
pose hN := inner_norm_real_norm (@euclidean_inner_productP R n).
pose D := @euclidean_diagonal_map R n (fun _ => t).
pose L := hom_of_linear D.
have hL (x : X) : L x = t *: x.
  by apply/ffunP=> i; rewrite /L hom_of_linearE /D /euclidean_diagonal_map /euclidean_diagonal !ffunE.
have hDet : euclidean_det (hom_as_linear L) = t ^+ n.
  have <- : euclidean_det D = t ^+ n by rewrite /D euclidean_diagonal_det prodr_const card_ord.
  rewrite /euclidean_det; apply: det_ext=> x.
  change (L x = D x).
  rewrite hL.
  by apply/ffunP=> i; rewrite /D /euclidean_diagonal_map /euclidean_diagonal !ffunE.
have htNe : t != 0 := lt0r_neq0 ht.
have hInj : injective L.
  move=> x y; rewrite !hL=> hxy.
  have h := congr1 (fun w : X => t^-1 *: w) hxy.
  by rewrite !scalerA mulVf ?scale1r in h.
pose z0 := a - t*:a.
pose A (x : E) : E := z0+L x.
have hA x : A x = a + t *: (x-a).
  by rewrite /A /z0 hL scalerBr -addrA (addrC (- (t*:a)) (t*:x)).
have hDis x : mdist (A c) (A x) = t * mdist c x.
  rewrite !inner_metric_distanceE /A opprD addrACA addrN add0r.
  by rewrite !hL -scalerBr (real_seminorm_scale hN.1) gtr0_norm.
have hImage : A @` metric_closed_ball c r = metric_closed_ball (A c) (t*r).
  apply/seteqP; split=> x.
  - move=> [y hy <-].
    change (is_true (mdist (A c) (A y) <= t*r)).
    by rewrite hDis ler_pM2l //.
  - move=> hx; pose y := t^-1 *: (x-z0).
    have hAy : A y = x.
      by rewrite /A hL /y scalerA mulfV ?scale1r // addrC subrK.
    exists y; last exact: hAy.
    change (is_true (mdist c y <= r)).
    rewrite -(ler_pM2l ht) -hDis hAy.
    exact: hx.
have hB : measure_measurable (@euclidean_lebesgue_measure R n) (metric_closed_ball c r).
  exact: (@borel_regular_borel_measurable R E _ (euclidean_lebesgue_is_measure R n)
    (euclidean_lebesgue_borel_regular R n) _ (@closed_borel_set E _ (@metric_closed_ball_closed R E c r))).
have h := @euclidean_affine_subset_integral_iff R n L z0 (metric_closed_ball c r) F I hInj hB.
change (is_measure_subset_integral (@euclidean_lebesgue_measure R n) (metric_closed_ball c r)
    (partial_function_precompose A F) I <->
  is_measure_subset_integral (@euclidean_lebesgue_measure R n)
    (A @` metric_closed_ball c r) F ((`|euclidean_det (hom_as_linear L)|)%:E * I)%E) in h.
rewrite hImage hDet ger0_norm ?exprn_ge0 ?ltW // in h.
have hEq : A = (fun z : E => a+t*:(z-a)) := funext hA.
rewrite -(hA c) -hEq.
exact: h.
Qed.
