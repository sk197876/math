(** Kolasiński, Lemma 10.5, equation (jet-cauchy).
    The higher differentials of the difference are the
    differences of the actual jets, even though the larger
    comparison solution is defined on a larger ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormRegularity NormRegularityOperations NormDifferentialUP
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialUnique
  ContinuousMultilinearSealed RegularityStatement RegularityJetPartials CoveringFamilyUP HoQualitative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetDifference.
Variables (R : realType) (m k : nat) (s t : R).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U a := (@metric_open_ball R [the metricType R of T] (0%R:T) (32*a)).
Local Notation interior a := (@ho_open_ball_interior R m (0%R:T) (32*a)).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation laws := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation D a f j := (@regularity_jet R m Y _ JP (U a) f j).
Variables (v w : X -> Y).
Local Notation diff := (fun x => v x-w x).

Theorem mk2_10_5_jet_difference_of_comparison_solutions :
  s <= t -> norm_class_all_orders GX GY (U s) v -> norm_class_all_orders GX GY (U t) w ->
  norm_class_all_orders GX GY (U s) diff /\
  forall j x, U s x -> D s diff j x = D s v j x-D t w j x.
Proof.
move=> st smooth_v smooth_w.
have subset : U s `<=` U t.
  move=> x Us; apply: lt_le_trans Us _.
  by rewrite ler_pM2l ?ltr0n.
have smooth_ws j := @norm_class_open_restriction R X Y NX NY GX GY (U t) (U s) w j subset (interior s)
  (smooth_w j).
have smooth_diff j := norm_class_subtract (smooth_v j) (smooth_ws j).
split; first exact smooth_diff.
move=> j x Ux.
have first z Uz := @regularity_jet_actual R m Y _ JP (U s) v j z (smooth_v j) Uz.
have second z (Uz : U s z) := (@norm_higher_differential_open_restriction R X Y NX NY GX GY
  Z ev ZN laws j (U t) (U s) w subset (interior s) z Uz _).1
  (@regularity_jet_actual R m Y _ JP (U t) w j z (smooth_w j) (subset z Uz)).
have negated := @norm_higher_differential_field_scale R X Y NX NY GX GY Z ev ZN laws (U s)
  j w (D t w j) (-1) second.
have sum := @norm_higher_differential_field_add R X Y NX NY GX GY Z ev ZN laws (U s)
  j v (fun z => (-1)*:w z) (D s v j) (fun z => (-1)*:D t w j z) first negated x Ux.
rewrite scaleN1r in sum.
have function_eq : (fun z => v z+(-1)*:w z)=diff by apply: funext=> z; rewrite scaleN1r.
rewrite function_eq in sum.
exact: (@norm_higher_differential_unique R X Y NX NY GX GY Z ev ZN laws (U s) diff j x _ _
  (@regularity_jet_actual R m Y _ JP (U s) diff j x (smooth_diff j) Ux) sum).
Qed.

End DecayJetDifference.
