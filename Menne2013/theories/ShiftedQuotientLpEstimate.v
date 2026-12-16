(** Menne (2013), Lemma 3.6, p. 725. Apply Theorem 3.4 on
    U(a,r-h) to the weak quotient after the affine function
    has been subtracted. Its gradient is the same shifted
    gradient as that of the original field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  FiniteCoordinates NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanGramDifferentialAlgebra
  RealMetricBackground BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower SummableRealFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative PotentialMorreyMollification.
From Menne2013 Require Import InteriorQuadraticHalfBall.
From Menne2013 Require Import BallWeakDifferenceQuotient ExactWeakDifferenceQuotientLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedQuotientLpEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation I W f c := (is_measure_integral (mu W) (real_total_integrand f) c%:E).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation L2 W := (L W (2:R)).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Dq z h F := (fun x : X => h^-1*:(F (z+x)-F x)).
Local Notation Len F := (fun x : X => NH (F x)).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmp : m%:R < p).

Theorem menne_3_6_shifted_quotient_lp_estimate :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (a : T) r h (z : X) (v : X -> Y) (F : X -> H) (C : X -> A) b,
    0 < h -> h < r -> NX z <= h ->
    (forall x, B a (r-h) x -> (op (A0-C x)%R <= eps%:E)%E) ->
    (forall w1 w2, is_borel_function (fun x : T => (elliptic_form_value (C x) w1 w2 : RT))) ->
    (forall j, L2 (B a r) (fun x => v x j)) ->
    (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
      has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => F x (ex i) j)) ->
    I (B a r) (Len F) b ->
    (forall phi, is_elliptic_system_test (B a (r-h)) phi ->
      I (B a (r-h)) (fun x => elliptic_form_value (C x) (Dq z h F x) (d (B a (r-h)) phi x)) 0) ->
    L (B a ((r-h)/2)) p (Len (Dq z h F)) /\
    N (B a ((r-h)/2)) p (Len (Dq z h F)) <= Gamma*real_power (r-h) (-m%:R-1+m%:R/p)*b.
Proof.
have [A0 [eps [Gamma [hRef [he [hGamma hInterior]]]]]] :=
  @menne_3_4_homogeneous_quadratic_half_ball_estimate R n k p hp hmp.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> a r h z v F C b hh hhr hz hClose hBorel hv hWeak hb hEq.
have hw : 0 < r-h by rewrite subr_gt0.
have hm0 : (0 < m)%N by [].
have [hV [hF _]] := @menne_3_6_ball_weak_difference_quotient R m k a r h z v F hm0 hh hhr hz hv hWeak.
have [c [hc hC]] := @menne_3_6_weak_quotient_lone_bound R m k a r h z v F b
  hm0 hh hhr hz hv hWeak hb.
have [hLp hBound] := hInterior a (r-h) C _ (Dq z h F) c hw hClose hBorel hV hF hc hEq.
split; first exact hLp.
exact: le_trans hBound (ler_wpM2l (mulr_ge0 (ltW hGamma) (real_power_nonnegative _ _)) hC).
Qed.
End ShiftedQuotientLpEstimate.
