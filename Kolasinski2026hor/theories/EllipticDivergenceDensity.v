(** MK2, Remark 6.4, p. 16. The printed coordinate divergence
    agrees almost everywhere with the density in the weak equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRankOneInner FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormDifferentialUP
  LocalUniquenessExample Distributions CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureAlmostUP MeasureSubsetIntegral SummableRealFunctionUP
  EllipticSystemForms SymmetricForms.
From MK2 Require Import EllipticOperators EllipticDivergenceAction.
From MK2 Require Import EllipticDensityUniqueness.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DivergenceDensity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation dv := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (S : DD) (DF : 'I_m -> 'I_k -> X -> Hom X R^o) (f : X -> Y).
Hypothesis hDensity : forall theta, Int (fun x => dot (tv theta x) (f x)) (dv S theta).
Local Notation eqdiv := (measure_almost_everywhere_on Leb (U : set T)
  [set x : T | forall j : 'I_k, \sum_(i < m) DF i j x (ex i) = f x j]).

Local Lemma mk2_6_4_divergence_density_of_signed_integrals :
  (forall theta, Int (fun x => \sum_(j < k) ((\sum_(i < m) DF i j x (ex i)) * tv theta x j))
    (dv S theta)) ->
  eqdiv.
Proof.
move=> hDiv.
pose div x : Y := [ffun j => \sum_(i < m) DF i j x (ex i)].
have hPair theta : Int (fun x => dot (tv theta x) (div x)) (dv S theta).
  have e : (fun x => dot (tv theta x) (div x)) =
      fun x => \sum_(j < k) ((\sum_(i < m) DF i j x (ex i)) * tv theta x j).
    apply: funext=> x; rewrite /dot.
    apply: eq_bigr=> j _.
    by rewrite /div ffunE mulrC.
  by rewrite e; exact: hDiv.
have hEq := @mk2_6_4_distribution_density_unique R m k U hU div f (dv S) hPair hDensity.
have eSet : [set x : T | div x = f x] =
    [set x : T | forall j : 'I_k, \sum_(i < m) DF i j x (ex i) = f x j].
  apply/seteqP; split=> x.
  - move=> h j.
    change (div x = f x) in h.
    have e := congr1 (fun v : Y => v j) h.
    by move: e; rewrite /div ffunE.
  move=> h; apply/ffunP=> j.
  by rewrite /div ffunE; exact: h.
by rewrite -eSet.
Qed.

Theorem mk2_6_4_T_coordinate_divergence_density
    (A : X -> S_m H R^o 2) (Du : X -> H) :
  (forall i j, is_norm_class_one_field NX NS U
    (fun x => elliptic_form_value (A x) (r1 i j) (Du x)) (DF i j)) ->
  @mk2_6_2_T_action R m k U hU U A Du S -> eqdiv.
Proof.
move=> hF hT; apply: mk2_6_4_divergence_density_of_signed_integrals.
exact: (@mk2_6_4_T_divergence_action R m k U hU S DF A Du hF hT).
Qed.

Theorem mk2_6_4_L_coordinate_divergence_density
    (dF : H -> Hom H R^o) (Dw : X -> H) :
  (forall i j, is_norm_class_one_field NX NS U (fun x => dF (Dw x) (r1 i j)) (DF i j)) ->
  @mk2_6_2_L_action R m k U hU U dF Dw S -> eqdiv.
Proof.
move=> hF hL; apply: mk2_6_4_divergence_density_of_signed_integrals.
exact: (@mk2_6_4_L_divergence_action R m k U hU S DF dF Dw hF hL).
Qed.
End DivergenceDensity.
