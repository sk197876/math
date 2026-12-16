(** MK2, Definition 6.2 and Remark 6.5, pp. 16–17.
    Integral actions on the smooth compactly supported tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormDifferentialUP
  CurrentMapDifferential EuclideanLebesgueDimensions Distributions
  ContinuousRealDual LinearSubspaceRepresentationUP MeasureSubsetIntegral
  MeasureIntegralUniqueness RealSubsetIntegralAgreement
  SummableRealFunctionUP SymmetricForms EllipticSystemForms.
From MK2 Require Import Ellipticity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EllipticOperators.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Xmu := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Q := (@euclidean_hom_inner_product R m k).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).

(** Source for [mk2_6_2_L_action]: Definition 6.2(a), p. 16.
    [dF] denotes the differential of the integrand and [Du] a
    representative of the weak differential of u. *)
Definition mk2_6_2_L_action (D : set X) (dF : H -> Hom H R^o)
    (Du : X -> H) (S : DD) :=
  forall theta : DT,
    is_measure_subset_integral Leb (D `&` U)
      (real_total_integrand (fun x : Xmu => dF (Du x) (grad theta x)))
      (- value S theta)%:E.

(** Source for [mk2_6_2_T_action]: Definition 6.2(b), p. 16. *)
Definition mk2_6_2_T_action (D : set X) (A : X -> S_m H R^o 2)
    (Du : X -> H) (S : DD) :=
  forall theta : DT, is_elliptic_energy (D `&` U) A (grad theta) Du
    (- value S theta).

Local Lemma distribution_test_ext (S S' : DD) :
  (forall theta, value S theta = value S' theta) -> S = S'.
Proof.
move=> h; apply: (subspace_representation_injective
  (continuous_real_dual_model_laws _)).
exact: hom_ext.
Qed.

(** Source for [mk2_6_3_L_common_domain]: Remark 6.3, p. 17.
    On the common open domain U, the nonlinear action depends on
    the weak gradient only where the measure in the definition
    is restricted. *)
Lemma mk2_6_3_L_common_domain D D' dF Du Du' (S : DD) :
  D `&` U = D' `&` U ->
  (forall x, (D' `&` U) x -> Du x = Du' x) ->
  mk2_6_2_L_action D dF Du S ->
  mk2_6_2_L_action D' dF Du' S.
Proof.
move=> hD hDu hS theta.
have h := hS theta; rewrite hD in h.
by apply: (real_subset_integral_agreement _ h)=> x hx; rewrite hDu.
Qed.

(** Source for [mk2_6_3_T_common_domain]: Remark 6.3, p. 17,
    for the coefficient and the weak gradient on the common domain. *)
Lemma mk2_6_3_T_common_domain D D' A A' Du Du' (S : DD) :
  D `&` U = D' `&` U ->
  (forall x, (D' `&` U) x -> A x = A' x /\ Du x = Du' x) ->
  mk2_6_2_T_action D A Du S ->
  mk2_6_2_T_action D' A' Du' S.
Proof.
move=> hD hData hS theta.
have h := hS theta; rewrite /is_elliptic_energy hD in h.
rewrite /is_elliptic_energy; apply: (real_subset_integral_agreement _ h).
by move=> x hx; have [-> ->] := hData x hx.
Qed.

(** Source for [mk2_6_2_L_unique]: the action of Definition 6.2(a)
    determines the distribution. *)
Lemma mk2_6_2_L_unique D dF Du (S S' : DD) :
  mk2_6_2_L_action D dF Du S -> mk2_6_2_L_action D dF Du S' -> S = S'.
Proof.
move=> hS hS'; apply: distribution_test_ext=> theta.
apply: oppr_inj.
exact: (congr1 (@fine R) (measure_integral_unique (hS theta) (hS' theta))).
Qed.

(** Source for [mk2_6_2_T_unique]: the action of Definition 6.2(b)
    determines the distribution. *)
Lemma mk2_6_2_T_unique D A Du (S S' : DD) :
  mk2_6_2_T_action D A Du S -> mk2_6_2_T_action D A Du S' -> S = S'.
Proof.
move=> hS hS'; apply: distribution_test_ext=> theta.
apply: oppr_inj.
exact: (congr1 (@fine R) (measure_integral_unique (hS theta) (hS' theta))).
Qed.

(** Source for [mk2_6_5_laplacian_actions]: Remark 6.5, p. 17.
    The quadratic integrand and the constant Hilbert coefficient
    have the same distributional action. *)
Theorem mk2_6_5_laplacian_actions D (dF : H -> Hom H R^o) Du (S : DD) :
  (forall s t, dF s t = Q s t) ->
  mk2_6_2_L_action D dF Du S <->
  mk2_6_2_T_action D (fun _ => @mk2_6_5_laplacian_form R m k) Du S.
Proof.
move=> hDF.
have hPair theta :
    (fun x : Xmu => dF (Du x) (grad theta x)) =
    (fun x : Xmu => elliptic_form_value (@mk2_6_5_laplacian_form R m k)
      (grad theta x) (Du x)).
  apply: funext=> x; rewrite hDF mk2_6_5_laplacian_form_value.
  exact: (inner_symmetric hH).
by rewrite /mk2_6_2_L_action /mk2_6_2_T_action
  /is_elliptic_energy; split=> h theta; [rewrite -hPair | rewrite hPair].
Qed.

(** Source for [mk2_6_5_quadratic_laplacian]: Remark 6.5, p. 17.
    The differential of the quadratic integrand gives exactly
    the action using the constant form Upsilon. *)
Corollary mk2_6_5_quadratic_laplacian D Du (S : DD) :
  mk2_6_2_L_action D (@mk2_6_5_quadratic_gradient R m k) Du S <->
  mk2_6_2_T_action D (fun _ => @mk2_6_5_laplacian_form R m k) Du S.
Proof. exact: mk2_6_5_laplacian_actions (@mk2_6_5_quadratic_gradient_value R m k). Qed.

End EllipticOperators.
