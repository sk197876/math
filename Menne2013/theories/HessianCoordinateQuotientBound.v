(** Menne (2013), Lemma 3.6, p. 725. The uniform bound for the
    Hilbert length of the quotient gradient bounds each actual
    weak Hessian coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanStiefelInnerSplitting
  EuclideanHomInnerCharts EuclideanCoordinateMetric DifferenceQuotientBasics
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates SphereIntegralParametric NormDifferentialUP MeasureUP MeasureRestriction
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevQuotientIntegration PotentialMorreyMollification.
From Menne2013 Require Import HalfBallWeakHessianFromQuotients.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianCoordinateQuotientBound.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation Q d h f := (@gt_7_24_difference_quotient R m (ex d) h f).
Local Notation Dq d h F := (fun x : X => h^-1*:(F (h*:ex d+x)-F x)).
Local Notation Entry F i j := (fun x : X => F x (ex i) j).
Local Notation Len F := (fun x : X => NH (F x)).

Lemma menne_3_6_gradient_coordinate_length (Z : H) (i : 'I_m) (j : 'I_k) :
  `|Z (ex i) j| <= NH Z.
Proof.
apply: le_trans (@euclidean_coordinate_norm_bound R k j (Z (ex i))) _.
by move: (@hilbert_hom_apply_bound R m k Z (ex i)); rewrite coordinate_basis_inner_norm mulr1.
Qed.

Theorem menne_3_6_hessian_coordinates_from_quotient_bounds
    (r p K : R) (F : X -> H) :
  0 < r -> 2 <= p -> 0 <= K ->
  (forall i j, L (B r) (2:R) (Entry F i j)) ->
  (forall h d, 0 < h -> h < r/2 ->
    L (B ((r-h)/2)) p (Len (Dq d h F)) /\ N (B ((r-h)/2)) p (Len (Dq d h F)) <= K /\
    forall i j, L (B ((r-h)/2)) (2:R) (Entry (Dq d h F) i j)) ->
  forall d i j, exists w : X -> R, L (B (r/2)) p w /\ N (B (r/2)) p w <= K /\
    has_weak_derivative (hB (r/2)) (gt_one_coordinate_multiindex d) (Entry F i j) w.
Proof.
move=> hr hp hK hF hQuot d i j.
have hHalf : r/2 <= r.
  rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl; exact: ltW hr.
have hIn := (@gt_ball_lp_restriction R m a 2 (r/2) r _ (ler1n R 2) hHalf (hF i j)).1.
apply: (@menne_3_6_half_ball_weak_derivative_from_quotients R m a r p K
  (Entry F i j) d hr hp hK hIn).
move=> h hh hhr.
pose U := B ((r-h)/2).
pose G := Dq d h F.
have [hL [hBnd hQ]] := hQuot h d hh hhr.
have hQ2 := hQ i j.
have eQ : Q d h (Entry F i j) = Entry G i j.
  apply: funext=> x.
  rewrite /gt_7_24_difference_quotient /G hom_scaleE ffunE [x+(h*:ex d)]addrC.
  have e : (F (h*:ex d+x)-F x) (ex i)=F (h*:ex d+x) (ex i)-F x (ex i).
    by rewrite -[(-F x)]scaleN1r hom_addE hom_scaleE scaleN1r.
  by rewrite e !ffunE.
rewrite eQ; split; first exact hQ2.
have hDom x : `|Entry G i j x| <= `|Len G x|.
  by rewrite (ger0_norm (inner_norm_nonnegative hH _)); exact: menne_3_6_gradient_coordinate_length.
have hGP := @total_scalar_lp_domination R T (mu U) (hm U) p%:E _ _ hL hQ2.2.1 hDom.
split; first exact hGP.
exact: le_trans (@finite_total_scalar_lp_norm_order R T (mu U) (hm U) p%:E _ _ hGP hL hDom) hBnd.
Qed.
End HessianCoordinateQuotientBound.
