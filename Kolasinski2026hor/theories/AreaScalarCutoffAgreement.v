(** MK2, Lemma 7.6. Identify the cutoff's two weak
    differentiations with its actual classical derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerNorm InnerMetric
  InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormOpenDomainLaws FiniteCoordinates EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality MeasurableFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation PotentialMorreyMollification
  SobolevSmoothProduct WeakDerivative.
From MK2 Require Import AreaClassicalHessianAgreement AreaCutoffSobolevProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarCutoffAgreement.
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
Local Notation e := (@coordinate_basis R m).
Variables (s p : R).
Local Notation U := [set x : T | NX (x-(0:T)) < s].
Local Notation hU := (@gt_ball_norm_domain_interior R m (0:T) s).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation mass := (@euclidean_unit_ball_volume R m*s^+m).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation M f := (@is_measure_measurable_function R T (real_norm_metric_space GS) mu
  (@total_scalar_function R T f)).
Local Notation W j := (has_weak_derivative hU (gt_one_coordinate_multiindex j)).
Local Notation C1 O f D := (is_norm_class_one_field NX NS O f D).
Local Notation Smooth O f := (norm_class_all_orders GX GS O f).
Local Notation AE f g := (measure_almost_everywhere mu [set x : T | f x=g x]).

Theorem mk2_7_6_scalar_cutoff_hessian_agreement (phi u : X -> R^o) (Dphi : X -> Hom X R^o)
    (D2 : 'I_m -> X -> Hom X R^o) (F : 'I_m -> X -> R^o)
    (Hess : 'I_m -> 'I_m -> X -> R^o) (A1 A2 : R)
    (Dv : X -> Hom X R^o) (D2v : 'I_m -> X -> Hom X R^o) :
  (0 < m)%N -> m%:R < p -> 0 < s ->
  let phi1 i x := Dphi x (e i) in
  let phi2 i j x := D2 i x (e j) in
  let v x := phi x*u x in
  Smooth U phi -> C1 U phi Dphi -> (forall i, Smooth U (phi1 i) /\ C1 U (phi1 i) (D2 i)) ->
  0 <= A1 -> 0 <= A2 ->
  (forall x, `|phi x| <= 1) -> (forall i x, `|phi1 i x| <= A1) ->
  (forall i j x, `|phi2 i j x| <= A2) -> M phi ->
  (forall i, M (phi1 i)) -> (forall i j, M (phi2 i j)) ->
  L u -> (forall i, L (F i) /\ W i u (F i)) ->
  (forall i j, L (Hess i j) /\ W j (F i) (Hess i j)) ->
  C1 setT v Dv ->
  (forall i, C1 setT (fun x => Dv x (e i)) (D2v i)) ->
  forall i j, L (fun x => D2v i x (e j)) /\
    N (fun x => D2v i x (e j)) <= N (Hess i j)+A1*(N (F i)+N (F j))+A2*N u.
Proof.
move=> hm0 hmP hs phi1 phi2 v hPhi hDphi hD2 hA1 hA2 hB hB1 hB2 hMP hM1 hM2 hu hF hH hDv hD2v.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have hM := @gt_ball_lebesgue_measurable R m (0:T) s.
have hMass0 : 0 <= mass by rewrite mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R m).2.
have hMass : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eU : U=[set x : T | `|x-(0:T)| < s] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite eU euclidean_ball_measure.
have [hW h2W] := @mk2_7_6_cutoff_weak_hessian R m U hU hM p mass hp hMass0 hMass
  phi u Dphi D2 F Hess A1 A2 hPhi hDphi hD2 hA1 hA2 hB hB1 hB2 hMP hM1 hM2 hu hF hH.
pose i0 := Ordinal hm0.
have hv := (@gt_7_18_weak_smooth_coefficient_product R m U hU hM p mass hp hMass0 hMass
  phi u (F i0) Dphi i0 1 A1 hPhi hDphi ler01 hA1 hB (hB1 i0) hMP (hM1 i0)
  hu (hF i0).1 (hF i0).2).1.
have hvAE : AE v v.
  apply: (@measure_almost_everywhere_mono R T mu hm setT _ _ (measure_almost_everywhere_true hm)).
  by move=> x _.
pose G i x := phi x*F i x+phi1 i x*u x.
pose H i j x := (phi x*Hess i j x+phi1 j x*F i x)+(phi1 i x*F j x+phi2 i j x*u x).
have [_ hEq1] := @mk2_7_6_classical_hessian_coordinate_agreement R m (0:T) s p setT
  (fun x _ => @norm_full_domain_interior R X NX x) v v Dv G hm0 hmP hs (fun _ _ => Logic.I) hDv hv hvAE hW.
move=> i j.
have hEq1' : AE (G i) (fun x => Dv x (e i)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (hEq1 i).2).
  by move=> x hx; exact: esym hx.
have [_ hEq2] := @mk2_7_6_classical_hessian_coordinate_agreement R m (0:T) s p setT
  (fun x _ => @norm_full_domain_interior R X NX x) _ (G i) (D2v i) (H i) hm0 hmP hs
  (fun _ _ => Logic.I) (hD2v i) (hW i).1 hEq1'
  (fun l => conj (h2W i l).1 (h2W i l).2.1).
split; first exact (hEq2 j).1.
rewrite /finite_total_scalar_lp_norm
  (@total_scalar_lp_norm_almost_equal R T mu hm p%:E _ _ (hEq2 j).1 (h2W i j).1 (hEq2 j).2).
exact (h2W i j).2.2.
Qed.
End ScalarCutoffAgreement.
