(** Kolasiński, Lemma 9.23, eq:L1:3t. Apply the energy
    comparison from Lemma 7.6 to the restricted competitor.
    Restriction decreases its gradient error, and the triangle
    inequality gives the factor four for the two solutions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP Hom
  EuclideanLebesgueDimensions MeasureRestriction TotalScalarLpUP TotalScalarLpNormLaws
  TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators EnergyTestGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMeanComparisonEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NH := (inner_norm HP).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation L r f := (total_scalar_lp (mu r) (2:R)%:E f).
Local Notation N r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E f).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Local Notation grad_error D E := (fun x : T => NH (D x-E x)).

Theorem mk2_9_23_mean_comparison_energy (r Rlarge : R) (u g w : X -> Y) (F G Wd : X -> H)
    (dG : H -> Hom H R^o) :
  r <= Rlarge -> W r u F -> W r g G -> W r w Wd ->
  Act r dG Wd 0 -> L Rlarge (grad_error G Wd) ->
  (forall z Dz, W r z Dz -> Act r dG Dz 0 -> N r (grad_error F G) <= 3*N r (grad_error G Dz)) ->
  N r (grad_error G F) <= 3*N Rlarge (grad_error G Wd) /\
  N r (grad_error F Wd) <= 4*N Rlarge (grad_error G Wd).
Proof.
move=> r_le sob_u sob_g sob_w stationary_w error_large compare.
have h_measure := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U r).
have p_ge : (1 <= 2 :> R) by rewrite ler1n.
have [error_gw cap] := @gt_ball_lp_restriction R m 0 2 r Rlarge (grad_error G Wd)
  p_ge r_le error_large.
have error_ug := @mk2_6_16_hom_difference_l2 R m k (U r) F G
  sob_u.2.1 sob_g.2.1 sob_u.2.2.2.1 sob_g.2.2.2.1.
have error_uw := @mk2_6_16_hom_difference_l2 R m k (U r) F Wd
  sob_u.2.1 sob_w.2.1 sob_u.2.2.2.1 sob_w.2.2.2.1.
have first := compare w Wd sob_w stationary_w.
have three0 : (0 <= 3 :> R) by rewrite ler0n.
have first_large := le_trans first (@ler_wpM2l R 3 three0 _ _ cap).
split.
- have same : grad_error G F = grad_error F G by apply: funext=> x; rewrite -opprB inner_normN.
  by rewrite same.
have sum := @total_scalar_lp_add R T (mu r) h_measure (2:R)%:E _ _ error_ug error_gw.
have triangle := function_seminorm_triangle (@finite_total_scalar_lp_norm_laws R T (mu r) h_measure (2:R)%:E)
  error_ug error_gw.
have compare_norm : N r (grad_error F Wd) <= N r (fun x => NH (F x-G x)+NH (G x-Wd x)).
  apply: (@finite_total_scalar_lp_norm_order R T (mu r) h_measure (2:R)%:E _ _ error_uw sum)=> x.
  rewrite !ger0_norm ?inner_norm_nonnegative ?addr_ge0 ?inner_norm_nonnegative //.
  have pointwise := inner_norm_triangle HP (F x-G x) (G x-Wd x).
  by rewrite addrA subrK in pointwise.
apply: le_trans (le_trans compare_norm triangle) _.
have total := lerD first_large cap.
have scale : 3*N Rlarge (grad_error G Wd)+N Rlarge (grad_error G Wd) = 4*N Rlarge (grad_error G Wd) by ring.
by rewrite scale in total.
Qed.

End DecayMeanComparisonEnergy.
