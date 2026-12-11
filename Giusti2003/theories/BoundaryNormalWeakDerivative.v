(** Giusti (2003), Theorem 10.3, p. 353, from (10.10) to
    (10.12). Once the normal flux has its weak partial, multiply
    it by the bounded Lipschitz inverse of the normal coefficient
    to obtain the missing weak normal derivative. *)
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
From Giusti2003 Require Import BoundaryNormalInverseField.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalWeakDerivative.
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
Variables (A : X -> S_m H R^o 2) (G Z : X -> Y).
Local Notation S x := (elliptic_symbol_hom (A x) e).
Local Notation F x := (S x (G x)).
Local Notation Jentry J i j := (fun x : X => J x (v j) i).
Local Notation component f i := (fun x : X => f x i).

Local Lemma giusti_10_3_normal_hom_component (P : Hom Y Y) (w : Y) i :
  P w i = \sum_(j < k) P (v j) i * w j.
Proof.
rewrite -{1}(euclidean_coordinate_expansion w) -hom_as_linearE linear_sum.
rewrite sum_ffunE; apply: eq_bigr=> j _.
by rewrite linearZ hom_as_linearE ffunE mulrC.
Qed.

Theorem giusti_10_3_normal_weak_derivative_of_flux (c M L : R) :
  0 < c -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall j, LP (component G j)) ->
  (forall j, LP (fun x => F x j) /\ LP (component Z j) /\
    Weak (fun x => F x j) (component Z j)) ->
  exists W : 'I_k -> X -> R, forall i, LP (W i) /\ Weak (component G i) (W i).
Proof.
move=> hc hL hA hStrong hLip hG hF.
have [J [hJ [hJB hJL]]] := @giusti_10_3_normal_inverse_entries R n k U A c M L hc hL hA hStrong hLip.
have hC : 0 <= (c^-1)^+2*L by rewrite mulr_ge0 ?sqr_ge0.
have hC0 : 0 <= c^-1 by rewrite invr_ge0 ltW.
have hEach i j : exists d : X -> R^o,
    LP (fun x => J x (v j) i*F x j) /\
    LP (fun x => J x (v j) i*Z x j+d x*F x j) /\
    Weak (fun x => J x (v j) i*F x j) (fun x => J x (v j) i*Z x j+d x*F x j).
  have [d [_ [_ [_ hProd]]]] := @gt_7_18_weak_lipschitz_coefficient_product R n.+1 U hU hUM ord0
    (Jentry J i j) c^-1 ((c^-1)^+2*L) hC0 hC
    (fun x hx => @hJB x i j hx) (fun x y hx hy => @hJL x y i j hx hy).
  have [hFj [hZj hD]] := hF j.
  exists d; exact: (hProd _ _ _ _ hp hMass0 hMass hFj hZj hD).
have hChoose i : exists D : 'I_k -> X -> R^o, forall j,
    LP (fun x => J x (v j) i*F x j) /\
    LP (fun x => J x (v j) i*Z x j+D j x*F x j) /\
    Weak (fun x => J x (v j) i*F x j) (fun x => J x (v j) i*Z x j+D j x*F x j).
  have [d hd] := choice (hEach i).
  exists d; exact hd.
have [D hD] := choice hChoose.
pose W i x := \sum_(j < k) (J x (v j) i*Z x j+D i j x*F x j).
exists W=> i.
have [_ [hLP [_ hLocal hTest]]] :=
  @gt_7_3_finite_weak_sum R n.+1 U hU p mass hp hMass0 hMass ord0
    [the finType of 'I_k] (fun j x => J x (v j) i*F x j)
    (fun j x => J x (v j) i*Z x j+D i j x*F x j) (hD i).
split=> //; split.
- exact: (@gt_7_22_lp_locally_integrable R n.+1 U p mass _ hp hMass0 hMass (hG i)).
- exact: hLocal.
move=> theta; have [q [hLhs hRhs]] := hTest theta.
have hOn x (hx : U x) : \sum_(j < k) J x (v j) i*F x j = G x i.
  by rewrite -giusti_10_3_normal_hom_component ((@hJ x hx).1 (G x)).
exists q; split; last exact hRhs.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hLhs).
by move=> x hx; rewrite hOn.
Qed.
End BoundaryNormalWeakDerivative.
