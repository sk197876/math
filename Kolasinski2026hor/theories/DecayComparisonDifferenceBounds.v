(** Kolasiński, Lemma 9.22, equations (ip:Dv) and (ip:v1).
    Restrict the comparison-gradient estimate from the large
    ball and use the triangle inequality for the two height errors. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  CoveringFamilyUP MeasureUP MeasureRestriction EuclideanHomInnerCharts Hom InnerNormInequalities
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayMeanComparisonEnergy VectorSobolevTrace EllipticOperators EnergyTestGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDifferenceBounds.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation NX := (inner_norm (IP m)).
Local Notation NY := (inner_norm (IP l)).
Local Notation H := (Hom (R_n R m) (R_n R l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation U r := [set x : X m | NX (x-0) < r].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation L r p := (total_scalar_lp (mu r) (p:R)%:E).
Local Notation N r p := (finite_total_scalar_lp_norm (mu r) (p:R)%:E).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation W r := (@mk2_6_2_vector_w1p R m l (U r) (hU r) 2).
Local Notation Action r := (@mk2_6_2_L_action R m l (U r) (hU r) (U r)).
Variables (g v w : X m -> X l) (Dg Dv Dw : X m -> H).
Local Notation error u v := (fun x : X m => NY (u x-v x)).
Local Notation derivative D E := (fun x : X m => NH (D x-E x)).

Theorem mk2_9_22_comparison_difference_gradient (s r : R) (dG : H -> Hom H R^o) :
  s <= r -> W r v Dv -> W r g Dg -> W r w Dw -> Action r dG Dw 0 ->
  L r 2 (derivative Dg Dw) ->
  (forall z Dz, W r z Dz -> Action r dG Dz 0 -> N r 2 (derivative Dv Dg) <= 3*N r 2 (derivative Dg Dz)) ->
  L s 2 (derivative Dv Dw) /\ N s 2 (derivative Dv Dw) <= 4*N r 2 (derivative Dg Dw).
Proof.
move=> sr sob_v sob_g sob_w stationary_w energy comparison.
have [_ bound] := @mk2_9_23_mean_comparison_energy R m l r r v g w Dv Dg Dw dG
  (lexx r) sob_v sob_g sob_w stationary_w energy comparison.
have Lvw := @mk2_6_16_hom_difference_l2 R m l (U r) Dv Dw
  sob_v.2.1 sob_w.2.1 sob_v.2.2.2.1 sob_w.2.2.2.1.
have two1 : (1:R) <= 2 by rewrite ler1n.
have [member small] := @gt_ball_lp_restriction R m 0 2 s r (derivative Dv Dw) two1 sr Lvw.
by split=> //; exact: le_trans small bound.
Qed.

Theorem mk2_9_22_comparison_difference_mean s :
  L s 1 (error v w) -> L s 1 (error g v) -> L s 1 (error g w) ->
  N s 1 (error v w) <= N s 1 (error g v)+N s 1 (error g w).
Proof.
move=> Lvw Lgv Lgw.
have measure_mu := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U s).
have sum := @total_scalar_lp_add R (X m) (mu s) measure_mu (1:R)%:E _ _ Lgv Lgw.
have compare : N s 1 (error v w) <= N s 1 (fun x => NY (g x-v x)+NY (g x-w x)).
  apply: (@finite_total_scalar_lp_norm_order R (X m) (mu s) measure_mu (1:R)%:E _ _ Lvw sum)=> x.
  rewrite !ger0_norm ?inner_norm_nonnegative ?addr_ge0 ?inner_norm_nonnegative //.
  have pointwise := inner_norm_triangle (IP l) (v x-g x) (g x-w x).
  by rewrite addrA subrK -[v x-g x]opprB inner_normN in pointwise.
exact: le_trans compare (function_seminorm_triangle (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) Lgv Lgw).
Qed.

End DecayComparisonDifferenceBounds.
