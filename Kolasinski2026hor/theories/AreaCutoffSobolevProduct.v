(** MK2, Lemma 7.6. Differentiate the product of the cutoff
    and the affine error twice using Gilbarg and Trudinger (7.18). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP
  EuclideanLebesgueDimensions FiniteCoordinates NormClassOneUP
  MeasureUP MeasureRestriction MeasurableFunctionUP TotalScalarArithmetic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative SobolevSmoothProduct SobolevWeakFiniteSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffSobolevProduct.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation M f := (@is_measure_measurable_function R T (real_norm_metric_space GS) mu
  (@total_scalar_function R T f)).
Local Notation W i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation C1 f D := (is_norm_class_one_field NX NS U f D).
Local Notation Smooth f := (norm_class_all_orders GX GS U f).

Local Lemma scalar_multiplier_norm (a f : X -> R) C :
  0 <= C -> (forall x, `|a x| <= C) -> M a -> L f ->
  L (fun x => a x*f x) /\ N (fun x => a x*f x) <= C*N f.
Proof.
move=> hC hA ha hf.
have hB := @total_scalar_lp_scale R T mu hm p%:E C f hf.
have hF := ((@total_scalar_lp_finite_equivalence R T mu hm p f).1 hf).2.1.1.
have hMeas := @measurable_total_scalar_product R T mu hm a f ha hF.
have hDom x : `|a x*f x| <= `|C*f x|.
  rewrite !normrM (ger0_norm hC); exact (ler_wpM2r (normr_ge0 _) (hA x)).
have hLp := @total_scalar_lp_domination R T mu hm p%:E _ _ hB hMeas hDom.
split; first exact hLp.
have hNorm := @finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ hLp hB hDom.
rewrite (function_seminorm_scale (@finite_total_scalar_lp_norm_laws R T mu hm p%:E) C hf)
  (ger0_norm hC) in hNorm.
exact hNorm.
Qed.

Theorem mk2_7_6_cutoff_weak_hessian (phi u : X -> R^o) (Dphi : X -> Hom X R^o)
    (D2 : 'I_m -> X -> Hom X R^o) (F : 'I_m -> X -> R^o)
    (Hess : 'I_m -> 'I_m -> X -> R^o) (A1 A2 : R) :
  let phi1 i x := Dphi x (ex i) in
  let phi2 i j x := D2 i x (ex j) in
  Smooth phi -> C1 phi Dphi -> (forall i, Smooth (phi1 i) /\ C1 (phi1 i) (D2 i)) ->
  0 <= A1 -> 0 <= A2 ->
  (forall x, `|phi x| <= 1) -> (forall i x, `|phi1 i x| <= A1) ->
  (forall i j x, `|phi2 i j x| <= A2) -> M phi ->
  (forall i, M (phi1 i)) -> (forall i j, M (phi2 i j)) ->
  L u -> (forall i, L (F i) /\ W i u (F i)) ->
  (forall i j, L (Hess i j) /\ W j (F i) (Hess i j)) ->
  let v x := phi x*u x in
  let G i x := phi x*F i x+phi1 i x*u x in
  let K i j x := (phi x*Hess i j x+phi1 j x*F i x)+(phi1 i x*F j x+phi2 i j x*u x) in
  (forall i, L (G i) /\ W i v (G i)) /\
  forall i j, L (K i j) /\ W j (G i) (K i j) /\
    N (K i j) <= N (Hess i j)+A1*(N (F i)+N (F j))+A2*N u.
Proof.
move=> phi1 phi2 hSmooth hPhi hP hA1 hA2 hB hB1 hB2 hMeas hM1 hM2 hu hF hH v G K.
have hRule f w i : L f -> L w -> W i f w ->
    L (fun x => phi x*f x) /\ L (fun x => phi x*w x+phi1 i x*f x) /\
    W i (fun x => phi x*f x) (fun x => phi x*w x+phi1 i x*f x).
  exact: (@gt_7_18_weak_smooth_coefficient_product R m U hU hM p mass hp hMass0 hMass
    phi f w Dphi i 1 A1 hSmooth hPhi ler01 hA1 hB (hB1 i) hMeas (hM1 i)).
split.
- move=> i; exact (hRule u (F i) i hu (hF i).1 (hF i).2).2.
move=> i j.
have [hLp [hLeft hWLeft]] := hRule (F i) (Hess i j) j (hF i).1 (hH i j).1 (hH i j).2.
have [hRp [hRight hWRight]] := @gt_7_18_weak_smooth_coefficient_product R m U hU hM p mass hp hMass0 hMass
  (phi1 i) u (F j) (D2 i) j A1 A2 (hP i).1 (hP i).2 hA1 hA2 (hB1 i) (hB2 i j) (hM1 i)
  (hM2 i j) hu (hF j).1 (hF j).2.
split; first exact: (@total_scalar_lp_add R T mu hm p%:E _ _ hLeft hRight).
split.
- exact: (@weak_derivative_add R m U hU 1%N (gt_one_coordinate_multiindex j) _ _ _ _ hWLeft hWRight).
have [ph phN] := @scalar_multiplier_norm phi (Hess i j) 1 ler01 hB hMeas (hH i j).1.
have [pl plN] := @scalar_multiplier_norm (phi1 j) (F i) A1 hA1 (hB1 j) (hM1 j) (hF i).1.
have [pr prN] := @scalar_multiplier_norm (phi1 i) (F j) A1 hA1 (hB1 i) (hM1 i) (hF j).1.
have [pu puN] := @scalar_multiplier_norm (phi2 i j) u A2 hA2 (hB2 i j) (hM2 i j) hu.
pose S := @finite_total_scalar_lp_norm_laws R T mu hm p%:E.
have h1 := function_seminorm_triangle S ph pl.
have h2 := function_seminorm_triangle S pr pu.
have h3 := function_seminorm_triangle S hLeft hRight.
apply: le_trans h3 (le_trans (lerD h1 h2) _).
have hBnd := lerD (lerD phN plN) (lerD prN puN).
rewrite mul1r in hBnd.
apply: le_trans hBnd _.
have e : (N (Hess i j)+A1*N (F i))+(A1*N (F j)+A2*N u) =
    N (Hess i j)+A1*(N (F i)+N (F j))+A2*N u by ring.
by rewrite e.
Qed.
End CutoffSobolevProduct.
