(** Giusti (2003), Theorem 10.5, p. 354. For constant
    coefficients, the missing normal derivative is recovered
    from the already differentiated right side of (10.10). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateTopology EuclideanHomInnerCharts FiniteCoordinates
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP
  RealSubsetIntegralAgreement TotalScalarLpUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLocalIntegrability SobolevLipschitzProduct SobolevWeakFiniteSum.
From Federer Require Import SymmetricForms EllipticSystemForms MeasureAlmostUP MeasureAlmostBasic
  SubsetIntegralAlmostAgreement PartialFunctionBasic SummableRealFunctionUP TotalScalarLpClosure.
From Giusti2003 Require Import BoundaryNormalWeakDerivative BoundaryNormalBlock BoundaryNormalFluxIdentity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryConstantNormalDerivative.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation v := (@coordinate_basis R k).
Local Notation e := (@coordinate_basis R n.+1 ord0).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation LP := (total_scalar_lp mu p%:E).
Local Notation Weak := (has_weak_derivative hU (gt_one_coordinate_multiindex ord0)).
Variables (A : S_m H R^o 2) (G Z Z0 : X -> Y).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation hMu := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation S := (elliptic_symbol_hom A e).
Local Notation F := (fun x => S (G x)).
Local Notation component f i := (fun x : X => f x i).

Theorem giusti_10_5_normal_derivative_of_constant_flux (c M : R) :
  0 < c -> (norm A <= M%:E)%E -> is_strong_ellipticity_bound A c ->
  measure_almost_everywhere_on Leb U [set x : T | F x=Z x] ->
  (forall j, LP (component G j)) ->
  (forall j, LP (component Z0 j) /\ Weak (component Z j) (component Z0 j)) ->
  exists W : 'I_k -> X -> R, forall i, LP (W i) /\ Weak (component G i) (W i).
Proof.
move=> hc hA hStrong hEq hG hZ.
have hOp0 : (norm (0%R : S_m H R^o 2) <= (0:R)%:E)%E.
  apply: (@symmetric_operator_norm_bound R H R^o (inner_norm hH) GH.1 (fun z : R^o => `|z|) 2 _ 0).2=> t _.
  by rewrite sform_zeroE normr0.
have hLip x y (hx : U x) (hy : U y) : (norm (A-A)%R <= (0*NX (x-y))%:E)%E.
  by rewrite subrr mul0r.
apply: (@giusti_10_3_normal_weak_derivative_of_flux R n k U hU hUM p mass hp hMass0 hMass
  (fun _ => A) G Z0 c M 0 hc (lexx _) (fun _ _ => hA) (fun _ _ => hStrong) hLip hG).
move=> j.
have hF : LP (component F j).
  have eF : component F j = fun x => \sum_(b < k) elliptic_coefficient A ord0 j ord0 b*(G x b).
    by apply: funext=> x; rewrite elliptic_symbol_homE giusti_10_3_normal_symbol_coordinates.
  rewrite eF.
  apply: (@giusti_10_3_finite_scalar_lp_sum R T mu hMu p hp [the finType of 'I_k])=> b.
  exact: (@total_scalar_lp_scale R T mu hMu p%:E _ _ (hG b)).
split; first exact hF.
split; first exact: (hZ j).1.
have [_ hLocal hWeak] := (hZ j).2.
split.
- exact: (@gt_7_22_lp_locally_integrable R n.+1 U p mass _ hp hMass0 hMass hF).
- exact hLocal.
move=> theta; have [q [hq hQ]] := hWeak theta.
exists q; split; last exact hQ.
apply: (@subset_integral_almost_agreement R T Leb hLeb U _ _ _ _ hq).
apply: (@measure_almost_everywhere_on_implication R T Leb U _).2.
apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _
  ((@measure_almost_everywhere_on_implication R T Leb U _).1 hEq))=> x hOn hx.
have h := congr1 (fun v : Y => v j) (hOn hx).
eexists; rewrite !real_total_integrand_graph; split; first reflexivity.
by rewrite h.
Qed.
End BoundaryConstantNormalDerivative.
