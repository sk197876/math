(** Giusti (2003), Theorem 10.5, p. 354, for constant homogeneous
    coefficients. The normal derivative inherits the equation. Its
    mixed entries are obtained by commuting weak derivatives and its
    normal-normal entry is recovered from the normal flux equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates CoordinateProjection CoefficientCoordinates InnerNorm InnerMetric RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP EuclideanLebesgueDimensions CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanRankOneInner
  Distributions SmoothTestEvaluation DistributionIteratedDerivative SymmetricMonomialTuples
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralAgreement
  RestrictedIntegralIdentity LatticeL1ApproximationLaws TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevMixedWeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryNormalEquation.
From Giusti2003 Require Import BoundaryHomogeneousVectorEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousNormalStep.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Definition giusti_10_5_homogeneous_normal_gradient (W : 'I_k -> X -> R)
    (Q : 'I_n -> X -> H) (x : X) : H :=
  rank (e ord0) [ffun j : 'I_k => W j x] + \sum_(s < n) rank (e (lift ord0 s)) (Q s x (e ord0)).

Lemma giusti_10_5_homogeneous_normal_gradientE (W : 'I_k -> X -> R)
    (Q : 'I_n -> X -> H) (x : X) (j : 'I_k) :
  let G := giusti_10_5_homogeneous_normal_gradient W Q x in
  G (e ord0) j = W j x /\ forall s, G (e (lift ord0 s)) = Q s x (e ord0).
Proof.
have ev (z : X) a w : rank (e a) w z = z a *: w.
  by change (@euclidean_inner_product R m z (e a) *: w = z a *: w); rewrite euclidean_inner_basis.
have es (z : X) (w : 'I_n -> Y) :
    (\sum_(s < n) rank (e (lift ord0 s)) (w s)) z = \sum_(s < n) z (lift ord0 s) *: w s.
  rewrite hom_sum_coefficientsE.
  by apply: eq_bigr=> s _; rewrite ev.
have eb a b : e a b = (if b == a then 1 else 0).
  by rewrite /coordinate_basis ffunE.
rewrite /giusti_10_5_homogeneous_normal_gradient; split.
- rewrite hom_addE ev es eb eqxx scale1r.
  have ez : (\sum_(s < n) (e ord0) (lift ord0 s) *: Q s x (e ord0)) = 0.
    apply: big1=> s _.
    by rewrite eb lift_eqF scale0r.
  by rewrite ez addr0 ffunE.
move=> s; rewrite hom_addE ev es eb [ord0 == lift ord0 s]eq_sym lift_eqF scale0r add0r.
rewrite (bigD1 s) //= eb eqxx scale1r.
rewrite [X in _+X=_]big1 ?addr0 // => t ht.
by rewrite eb (inj_eq (@lift_inj m ord0)) (negPf ht) scale0r.
Qed.

Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation Weak s := (has_weak_derivative hU (gt_one_coordinate_multiindex s)).
Local Notation D f := (@current_map_differential R m k setT f).
Variables (A : S_m H R^o 2) (mass c M : R).
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E)
  (hc : 0 < c) (hM : 0 <= M) (hA : (norm A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation equation F := (forall theta, is_elliptic_system_test U theta ->
  is_measure_integral mu (real_total_integrand (fun x => elliptic_form_value A (F x) (D theta x))) 0%:E).
Local Notation coord F i j := (fun x => F x (e i) j).
Local Notation entry u j := (fun x : X => (u x : Y) j).

Theorem giusti_10_5_homogeneous_normal_step (u : X -> Y) (F : X -> H) (Q : 'I_n -> X -> H) :
  (forall i j, LP (coord F i j) /\ Weak i (entry u j) (coord F i j)) ->
  (forall s i j, LP (coord (Q s) i j) /\ Weak (lift ord0 s) (coord F i j) (coord (Q s) i j)) ->
  equation F ->
  exists G : X -> H,
    (forall i j, LP (coord G i j) /\ Weak ord0 (coord F i j) (coord G i j) /\
      Weak i (coord F ord0 j) (coord G i j)) /\
    (forall s x, G x (e (lift ord0 s))=Q s x (e ord0)) /\ equation G.
Proof.
move=> hF hQ hEq.
have hp : (1:R) < 2 by rewrite ltr1n.
have hLip x y (hx : U x) (hy : U y) : (norm (A-A)%R <= (0*NX (x-y))%:E)%E.
  rewrite subrr mul0r.
  apply: (@symmetric_operator_norm_bound R H R^o (inner_norm hH) GH.1 (fun z : R^o => `|z|) 2 _ 0).2=> t _.
  by rewrite sform_zeroE normr0.
have h0 j : LP (entry (fun _ => 0) j).
  have e0 : entry (fun _ => 0) j = (fun _ : X => (0:R)) by apply: funext=> x; rewrite ffunE.
  by rewrite e0; apply: (@total_scalar_lp_zero R T mu hm); rewrite lee_fin (ltW hp).
have hNormal : exists W : 'I_k -> X -> R, forall j, LP (W j) /\ Weak ord0 (coord F ord0 j) (W j).
  apply: (@giusti_10_3_recover_normal_from_weak_equation R n k U hU hUM 2 mass hp hMass hMassE
    (fun _ => A) u F (fun s i j => coord (Q s) i j) (fun _ => 0) c M 0 hc hM (lexx _)
    (fun _ _ => hA) (fun _ _ => hStrong) hLip hF hQ h0).
  move=> j theta; exists 0; split; last rewrite oppr0.
  - apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
      ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hUM).1 (@real_total_zero_integral R T mu hm))).
    by move=> x _; rewrite ffunE mul0r.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
    (@giusti_10_5_homogeneous_coordinates_from_vector R m k U hU hUM A F hEq j theta))=> x _.
  apply: eq_bigr=> i _; rewrite mulr_suml; apply: eq_bigr=> l _.
  by rewrite mulr_suml.
have [W hW] := hNormal.
pose G x := giusti_10_5_homogeneous_normal_gradient W Q x.
have eG0 j : coord G ord0 j = W j.
  by apply: funext=> x; exact: (giusti_10_5_homogeneous_normal_gradientE W Q x j).1.
have eGs s x : G x (e (lift ord0 s))=Q s x (e ord0).
  have h := giusti_10_5_homogeneous_normal_gradientE W Q x.
  suff : forall j : 'I_k, G x (e (lift ord0 s)) j = Q s x (e ord0) j by move=> he; apply/ffunP.
  by move=> j; rewrite (h j).2.
have eGt s j : coord G (lift ord0 s) j = coord (Q s) ord0 j.
  by apply: funext=> x; rewrite eGs.
have hG : forall i j, LP (coord G i j) /\ Weak ord0 (coord F i j) (coord G i j) /\
      Weak i (coord F ord0 j) (coord G i j).
  move=> i j; case: (unliftP ord0 i)=> [s ->|->].
  - rewrite eGt.
    have [hLP hTan] := hQ s ord0 j.
    split=> //; split; last exact hTan.
    exact: (@gt_7_3_mixed_coordinate_weak_derivative R m U hU ord0 (lift ord0 s)
      (entry u j) (coord F ord0 j) (coord F (lift ord0 s) j) (coord (Q s) ord0 j)
      (hF ord0 j).2 (hF (lift ord0 s) j).2 hTan).
  by rewrite eG0; have [hh hg] := hW j; split=> //.
exists G; split=> //; split=> //.
apply: (@giusti_10_5_homogeneous_vector_partial R m k U hU hUM A ord0 F G mass hMass hMassE _ hEq)=> i j.
exact (conj (hF i j).1 (conj (hG i j).1 (hG i j).2.1)).
Qed.
End BoundaryHomogeneousNormalStep.
