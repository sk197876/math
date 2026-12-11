(** Giusti (2003), Theorem 10.9, p. 361, proof of (10.39).
    The polynomial (x_n^2/2) A_nn^{-1} (g)_R vanishes on the
    flat face and subtracts exactly the constant load (g)_R. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional CoordinateProjection
  InnerNorm InnerNormedTopology Hom RealNormUP HilbertFormCompactness NormDifferentialUP
  NormOpenDomainLaws NormedPrimitiveCell NormDifferentialLinear NormDifferentialScalarProduct NormHigherCurveDerivativeUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator EllipticSymbolInverse
  EllipticLegendreSufficiency.
From Giusti2003 Require Import BoundaryNormalBlock.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalQuadratic.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation f := (@field_coordinate_functional R m ord0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation L b := (rank (e ord0) b).

Definition giusti_10_9_normal_quadratic (b : Y) (x : X) : Y := ((x ord0)^+2/2)*:b.
Definition giusti_10_9_normal_gradient (b : Y) : Hom X H :=
  hom_comp (scalar_coefficient_linear_map (L b)) f.
Local Notation D b := (giusti_10_9_normal_gradient b).

Local Lemma giusti_10_9_rank_coordinate (b : Y) x : L b x = (x ord0)*:b.
Proof. change (@euclidean_inner_product R m x (e ord0)*:b = (x ord0)*:b); by rewrite euclidean_inner_basis. Qed.

Local Lemma giusti_10_9_normal_coordinate_bound : norm_bounded_linear NX NS f.
Proof.
exists 1; split; first exact: ler01.
by move=> x; rewrite /field_coordinate_functional /= mul1r; exact: euclidean_coordinate_norm_bound.
Qed.

Lemma giusti_10_9_normal_quadratic_differential (b : Y) x :
  has_norm_differential NX NY setT (giusti_10_9_normal_quadratic b) x (D b x).
Proof.
have hComp y : hom_comp (scalar_coefficient_linear_map ((2:R)^-1*:b)) f y = L ((2:R)^-1*:b) y.
  by rewrite hom_compE giusti_10_9_rank_coordinate.
have eComp : hom_comp (scalar_coefficient_linear_map ((2:R)^-1*:b)) f = L ((2:R)^-1*:b) by apply: hom_ext.
have hb := @norm_bounded_linear_compose R X R^o Y NX NS NY f
  (scalar_coefficient_linear_map ((2:R)^-1*:b)) giusti_10_9_normal_coordinate_bound
  (@scalar_coefficient_linear_bound R Y NY GY ((2:R)^-1*:b)).
rewrite eComp in hb.
have hx := @norm_full_domain_interior R X NX x.
have h1 := @norm_differential_linear R X R^o NX NS GX GS setT x f hx giusti_10_9_normal_coordinate_bound.
have h2 := @norm_differential_linear R X Y NX NY GX GY setT x _ hx hb.
have h := @norm_differential_scalar_product R X Y NX NY GX GY setT f _ x f _ h1 h2.
have eQ : (fun y => f y*:L ((2:R)^-1*:b) y) = giusti_10_9_normal_quadratic b.
  apply: funext=> y; rewrite /giusti_10_9_normal_quadratic giusti_10_9_rank_coordinate !scalerA.
  by rewrite expr2.
have eD : scalar_vector_product_linear_term (f x) (L ((2:R)^-1*:b) x) f (L ((2:R)^-1*:b)) = D b x.
  apply: hom_ext=> y.
  rewrite /scalar_vector_product_linear_term /giusti_10_9_normal_gradient
    hom_addE !hom_compE hom_scaleE !giusti_10_9_rank_coordinate !scalerA.
  rewrite /scalar_coefficient_linear_map /field_coordinate_functional /=.
  rewrite !scalerA -scalerDl.
  change ((y ord0*(x ord0/2)+x ord0*y ord0/2)*:b =
    (x ord0)*:(@euclidean_inner_product R m y (e ord0)*:b)).
  rewrite euclidean_inner_basis scalerA.
  have e : y ord0*(x ord0/2)+x ord0*y ord0/2 = (x ord0*y ord0)*((2:R)^-1+2^-1) by ring.
  have hInv : ((2:R)^-1)*2 = 1 by rewrite mulVf ?pnatr_eq0.
  have hTwo : (2:R)^-1+2^-1 = 1 by move: hInv; rewrite mulr_natr mulr2n.
  by rewrite e hTwo mulr1.
by rewrite eQ eD in h.
Qed.

Lemma giusti_10_9_normal_gradient_differential (b : Y) x :
  has_norm_differential NX NH setT (D b) x (D b).
Proof.
apply: (@norm_differential_linear R X H NX NH GX GH setT x _ (@norm_full_domain_interior R X NX x)).
exact: (@norm_bounded_linear_compose R X R^o H NX NS NH f (scalar_coefficient_linear_map (L b))
  giusti_10_9_normal_coordinate_bound (@scalar_coefficient_linear_bound R H NH GH (L b))).
Qed.

Local Notation second b i j := (D b (e i) (e j)).

Theorem giusti_10_9_normal_quadratic_load (A : S_m H R^o 2) (c B : R) (g0 : Y) :
  (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R) A <= B%:E)%E ->
  is_strong_ellipticity_bound A c ->
  exists b : Y,
    (forall x : X, x ord0=0 -> giusti_10_9_normal_quadratic b x=0) /\
    elliptic_symbol_core A (fun i j => second b i j) = g0 /\
    forall second_w load, elliptic_symbol_core A second_w = load ->
      elliptic_symbol_core A (fun i j => second_w i j-second b i j) = load-g0.
Proof.
move=> hA hc.
have [inverse [_ [hInv _]]] := @giusti_10_3_recover_normal_derivative R n k A c B hA hc.
pose b := inverse g0.
have eD i j : second b i j = ((e i ord0)*(e j ord0))*:b.
  rewrite /giusti_10_9_normal_gradient hom_compE.
  change ((e i ord0)*:L b (e j) = ((e i ord0)*(e j ord0))*:b).
  by rewrite giusti_10_9_rank_coordinate scalerA.
have e0 (i : 'I_n) : e (lift ord0 i) ord0 = (0:R).
  by rewrite /coordinate_basis ffunE eq_sym lift_eqF.
have e1 : e ord0 ord0 = (1:R) by rewrite /coordinate_basis ffunE eqxx.
have hNormal : elliptic_symbol_core A (fun i j => second b i j) = g0.
  rewrite giusti_10_3_normal_decomposition eD e1 mul1r scale1r /b hInv /giusti_10_3_tangential_contribution.
  have hA0 : (\sum_(j < n) elliptic_symbol_block A ord0 (lift ord0 j) (second b ord0 (lift ord0 j))) = 0.
    by apply: big1=> j _; rewrite eD e0 mulr0 scale0r linear0.
  have hA1 : (\sum_(i < n) \sum_(j < m) elliptic_symbol_block A (lift ord0 i) j (second b (lift ord0 i) j)) = 0.
    by apply: big1=> i _; apply: big1=> j _; rewrite eD e0 mul0r scale0r linear0.
  by rewrite hA0 hA1 !addr0.
exists b; split; first by move=> x hx; rewrite /giusti_10_9_normal_quadratic hx expr0n mul0r scale0r.
split=> // second_w load hLoad.
have eq0 : (fun i j => second_w i j-second b i j) = (fun i j => (-1)*:second b i j+second_w i j).
  by apply: funext=> i; apply: funext=> j; rewrite scaleN1r addrC.
by rewrite eq0 elliptic_symbol_core_linear hNormal hLoad scaleN1r addrC.
Qed.
End BoundaryNormalQuadratic.
