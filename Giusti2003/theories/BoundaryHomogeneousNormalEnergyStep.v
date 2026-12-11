(** Giusti (2003), section 10.2, equations (10.18) and (10.21).
    Apply the recovery of the pure normal derivative to the actual
    weak gradient and obtain its squared integral from the moments
    of the differentiated tangential fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHomogeneousNormalStep BoundaryHomogeneousStrongEquation.
From Giusti2003 Require Import BoundaryNormalGradientEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousNormalEnergyStep.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation Weak s := (has_weak_derivative hU (gt_one_coordinate_multiindex s)).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (A : S_m H R^o 2) (mass c M : R).
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E)
  (hc : 0 < c) (hM : 0 <= M) (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation equation F := (forall theta, is_elliptic_system_test U theta ->
  Int (fun x => elliptic_form_value A (F x) (D theta x)) 0).
Local Notation coord F i j := (fun x => F x (e i) j).
Local Notation entry u j := (fun x : X => (u x : Y) j).
Local Notation w_count := (((n * k + n * m * k)%N)%:R : R).
Local Notation C := (c^-1*(k%:R*(w_count*M))).

Theorem giusti_10_21_homogeneous_normal_energy_step (u : X -> Y) (F : X -> H) (Q : 'I_n -> X -> H) b :
  (forall i j, LP (coord F i j) /\ Weak i (entry u j) (coord F i j)) ->
  (forall s i j, LP (coord (Q s) i j) /\ Weak (lift ord0 s) (coord F i j) (coord (Q s) i j)) ->
  (forall s, Int (fun x => (NH (Q s x))^+2) (b s)) -> equation F ->
  exists (G : X -> H) (d : R),
    (forall i j, LP (coord G i j) /\ Weak ord0 (coord F i j) (coord G i j) /\
      Weak i (coord F ord0 j) (coord G i j)) /\ equation G /\
    Int (fun x => (NH (G x))^+2) d /\ d <= (2*C^+2+1)*(\sum_(s < n) b s).
Proof.
move=> hF hQ hB hEq.
have [G [hG [hMixed hEqG]]] := @giusti_10_5_homogeneous_normal_step R n k U hU hUM A mass c M
  hMass hMassE hc hM hA hStrong u F Q hF hQ hEq.
pose W (i l : 'I_m) x := if unlift ord0 i is Some s then Q s x (e l) else G x (e l).
have eW0 x l : W ord0 l x = G x (e l) by rewrite /W unlift_none.
have eWt x s l : W (lift ord0 s) l x = Q s x (e l) by rewrite /W liftK.
have eMix x s : W ord0 (lift ord0 s) x = W (lift ord0 s) ord0 x.
  by rewrite eW0 eWt hMixed.
have hW i l j : LP (fun x => W i l x j) /\ Weak i (coord F l j) (fun x => W i l x j).
  case: (unliftP ord0 i)=> [s ->|->]; first by rewrite /W liftK; exact: hQ s l j.
  rewrite /W unlift_none; exact (conj (hG l j).1 (hG l j).2.1).
have hP : (1:R) < 2 by rewrite ltr1n.
have hSE := @giusti_10_18_homogeneous_strong_equation R n k U hU hUM A 2 mass M hP hMass hMassE hM hA
  F (fun i l j x => W i l x j) (fun l j => (hF l j).1) hW hEq.
have [d [hd hBound]] := @giusti_10_21_normal_gradient_energy_control R E n k A c M hM hA hStrong G Q W
  mu hm b eW0 eWt eMix hSE (fun l j => (hG l j).1) hB.
by exists G,d.
Qed.
End BoundaryHomogeneousNormalEnergyStep.
