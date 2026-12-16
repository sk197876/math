(** Menne (2013), Theorem 3.2, p. 722. Carry the actual
    gradient and its compact approximation from the unit ball
    along with the two sides of the tested equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanHomInnerCharts InnerNorm InnerMetric Hom CurrentMapDifferential
  SymmetricForms EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP.
From Giusti2003 Require Import InteriorAffineBallMeasure.
From Menne2013 Require Import BallAffineIntegralTransport BallAffineTestTransport.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallDirichletGradientClosure.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation A := (S_m H R^o 2).
Local Notation V := (@elliptic_form_value R H).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@giusti_10_35_ball_coordinate R m a r).
Local Notation g := (@giusti_10_35_ball_coordinate_inverse R m a r).
Local Notation B := [set x : T | NX (x-(0:T)) < 1].
Local Notation U := [set x : T | NX (x-a) < r].
Local Notation c := (r^+m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : T -> E))).
Local Notation D W phi := (@current_map_differential R m k W phi).
Local Notation Q F := (fun x : T => (NH (F x))^+2).
Local Notation Diff theta F := (fun x : T => D setT theta x-F x).
Local Notation Approx W F := (forall e : R, 0 < e -> exists (theta : X -> Y) v,
  is_elliptic_system_test W theta /\ I W (Q (Diff theta F)) v /\ v < e^+2).
Local Notation Tested W A F L := (forall phi, is_elliptic_system_test W phi ->
  exists v : R, I W (fun x => V (A x) (F x) (D W phi x)) v /\
    I W (fun x => dot (L x) (D W phi x)) v).

Local Lemma ball_integral_congr (left right : T -> R) b :
  (forall x, U x -> left x=right x) -> I U left b -> I U right b.
Proof.
move=> he hI.
apply: (@measure_integral_almost_equal R T (mu U) (hm U) _ _ _ hI).
apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
exists (left x)%:E; by rewrite !real_total_integrand_graph he.
Qed.

Theorem menne_3_2_ball_affine_gradient_closure (F : X -> H) b :
  M B F -> I B (Q F) b -> Approx B F ->
  M U (fun x => F (g x)) /\ I U (Q (fun x => F (g x))) (c*b) /\ Approx U (fun x => F (g x)).
Proof.
move=> hF hb hApprox.
split; first exact: (@menne_3_2_ball_affine_measurable_to_original R m a r hr E F hF).
split; first exact: (@menne_3_2_ball_affine_integral_to_original R m a r hr _ _ hb).
move=> e he.
have hc : 0 < c := exprn_gt0 _ hr.
have hScale : 0 < Num.sqrt c by rewrite sqrtr_gt0.
have he' : 0 < e/(Num.sqrt c) := divr_gt0 he hScale.
have [theta [v [hT [hv hvE]]]] := hApprox _ he'.
have [hPush hDiff] := @menne_3_2_ball_affine_test_to_original R m k a r hr theta hT.
exists (fun x : X => r*:theta (g x)), (c*v); split; first exact hPush.
split.
- apply: (@ball_integral_congr (fun x => Q (Diff theta F) (g x)) _ _ _).
  + by move=> x hx; rewrite hDiff.
  exact: (@menne_3_2_ball_affine_integral_to_original R m a r hr _ _ hv).
have hV : c*v < c*(e/(Num.sqrt c))^+2 by rewrite (ltr_pM2l hc).
apply: (lt_le_trans hV).
by rewrite exprMn exprVn (sqr_sqrtr (ltW hc)) mulrCA mulfV ?gt_eqF // mulr1.
Qed.

Theorem menne_3_2_ball_affine_tested_equation (F L : X -> H) (coeff : X -> A) :
  Tested B (fun x => coeff (f x)) F (fun x => L (f x)) ->
  Tested U coeff (fun x => F (g x)) L.
Proof.
move=> hEq theta hT.
have [hPull hDiff] := @menne_3_2_ball_affine_test_to_unit R m k a r hr theta hT.
have [v [hL hR]] := hEq _ hPull.
have hMEM x : U x -> B (g x).
  move=> hx; apply: (@menne_3_2_ball_affine_membership R m a r hr (g x)).2.
  by rewrite (@giusti_10_35_ball_coordinate_inverse_cancel R m a r hr).
have hGrad x : U x -> D B (fun y : X => r^-1*:theta (f y)) (g x)=D U theta x.
  move=> hx.
  rewrite (hDiff (g x) (hMEM x hx)).
  have e : f (g x)=x := @giusti_10_35_ball_coordinate_inverse_cancel R m a r hr x.
  by rewrite e.
have hA := @menne_3_2_ball_affine_integral_to_original R m a r hr _ _ hL.
have hB := @menne_3_2_ball_affine_integral_to_original R m a r hr _ _ hR.
exists (c*v); split.
- apply: (ball_integral_congr _ hA)=> x hx.
  change (V (coeff (f (g x))) (F (g x)) (D B (fun y : X => r^-1*:theta (f y)) (g x)) =
    V (coeff x) (F (g x)) (D U theta x)).
  by rewrite (hGrad x hx) (@giusti_10_35_ball_coordinate_inverse_cancel R m a r hr x).
apply: (ball_integral_congr _ hB)=> x hx.
change (dot (L (f (g x))) (D B (fun y : X => r^-1*:theta (f y)) (g x)) =
  dot (L x) (D U theta x)).
by rewrite (hGrad x hx) (@giusti_10_35_ball_coordinate_inverse_cancel R m a r hr x).
Qed.
End BallDirichletGradientClosure.
