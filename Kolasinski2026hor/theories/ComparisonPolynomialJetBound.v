(** Kolasiński, Lemma 10.16(a). The norm of the actual jth
    differential of a polynomial at zero is bounded by a
    constant times the integral of its norm on the unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  Hom BoundedHom SubspaceCarrier RealNormUP FiniteBasisInnerWitness FiniteCoordinates NormFiniteLinearBound
  PolynomialFunctions PolynomialRepresentations PolynomialTaylorExactExpansion SymmetricAlgebra SymmetricForms SymmetricFormSum
  NormDifferentialUP NormOpenDomainLaws NormHigherDifferentialUP NormHigherDifferentialUnique FiniteInnerPolynomialSmoothness
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm CoveringFamilyUP
  EuclideanLebesgueDimensions MeasureSubsetIntegral SummableRealFunctionUP.
From MK2 Require Import ComparisonPolynomialSpace ComparisonPolynomialIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonPolynomialJetBound.
Variables (R : realType) (m l b j : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z i := (@ContinuousMultilinear.space R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ i := (@ContinuousMultilinear.laws R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation space := (subspace_space (@mk2_comparison_polynomial_subspace R m l b)).
Local Notation U := (@metric_open_ball R (X m) 0 1).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation diff f d := (has_norm_higher_differential (N m) (fun i => ev i) (fun i => ZN i) setT f j 0 d).

Theorem mk2_10_16_polynomial_differential_lone_bound :
  exists C : R, 0 <= C /\ forall (P : PolynomialFunction (E m) (E l)) d a,
    (polynomial_degree P < b)%N -> diff P d ->
    is_measure_subset_integral Leb U (real_total_integrand (fun x => N l (P x))) a%:E ->
    ZN j d <= C*a.
Proof.
pose forms := @subspace_inclusion R _ (@mk2_comparison_polynomial_subspace R m l b).
pose polynomial p := polynomial_from_forms (forms p).
have at_zero p : exists d : Z j,
    (forall u, ev j u d = sform_component j (forms p) [tuple u i | i<j]) /\ diff (polynomial p) d.
  have interior x : setT x -> norm_domain_interior (N m) setT x by move=> _; exact: norm_full_domain_interior.
  have [D [values actual]] := @finite_inner_polynomial_differential_fields R (E m) (E l) _ (IP m) (N l) (hN l)
    m (@coordinate_basis R m) (@coordinate_basisP R m)
    (fun i => Z i) (fun i => ev i) (fun i => ZN i) (fun i => hZ i) setT interior (polynomial p).
  exists (D j 0); split; last exact: actual j 0 I.
  by move=> u; rewrite values (polynomial_taylor_coefficient_at_zero (@pchar_num R))
    (polynomial_from_formsK (@pchar_num R)).
pose d0 p := projT1 (cid (at_zero p)).
have values p := (projT2 (cid (at_zero p))).1.
have linear_d0 : linear d0.
  move=> c p q; apply: (continuous_multilinear_extensional (hZ j))=> u.
  have evaluated z : ev j u (d0 z) = forms z (symmetric_word [tuple u i | i<j]).
    by rewrite /d0 values sform_componentE.
  change (ev j u (d0 (c*:p+q)) = ev j u (c*:d0 p+d0 q)).
  rewrite (linearP (ev j u)) (evaluated (c*:p+q)) (linearP forms) hom_finite_addE hom_finite_scaleE.
  exact (f_equal2 (fun a b => c*:a+b) (esym (evaluated p)) (esym (evaluated q))).
pose L := @HomMap R space (Z j) d0 (introT (asboolP _) linear_d0).
have [s [e basis]] := @mk2_comparison_polynomial_finite_basis R m l b.
have [B [product_B _]] := finite_basis_inner_product_witness basis.
pose G := inner_norm product_B.
have norm_G := inner_norm_real_norm product_B.
have norm_Z := continuous_multilinear_norm_is_norm (hN l) (hZ j).
have [D [D0 bound_D]] := @norm_finite_linear_bounded R space (Z j) G (ZN j) norm_G norm_Z s e basis L.
have [C [C0 bound_C]] := @mk2_10_16_polynomial_integral_comparison R m l b G norm_G.
exists (D*C); split; first exact: mulr_ge0 D0 (ltW C0).
move=> P d a degree_P actual integral_P.
have [p same] := @mk2_comparison_polynomial_lift R m l b P degree_P.
change (polynomial p = P) in same.
have diff_p := (projT2 (cid (at_zero p))).2.
have same_d : d = d0 p.
  apply: (@norm_higher_differential_unique R (E m) (E l) (N m) (N l) (hN m) (hN l) (fun i => Z i)
    (fun i => ev i) (fun i => ZN i) (fun i => hZ i) setT P j 0 d (d0 p)).
  - exact actual.
  by rewrite -same.
rewrite same_d; apply: le_trans (bound_D p) _.
rewrite -mulrA; apply: (@ler_wpM2l R D D0).
apply: bound_C.
change (is_measure_subset_integral Leb U (real_total_integrand (fun x => N l ((polynomial p) x))) a%:E).
by rewrite same.
Qed.

End ComparisonPolynomialJetBound.
