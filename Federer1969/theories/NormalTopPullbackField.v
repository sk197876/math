(** Federer (1969), 4.5.8, p. 481: the pulled back form p^# psi of the
    boundary formula "(dT)(psi) = (dS)(Y_{n+1} ^ p^# psi) -
    S(DY_{n+1} ^ p^# psi) for psi in D^{n-1}(R^n)".
    For a test q-form psi on R^n, (p^# psi)(x) = A^q(p)(psi(p(x))) for x
    in R^{n+1} (1.4.1, 4.1.6); p is linear, hence p^# psi is the form of
    4.1.6.  This file defines the field x |-> (p^# psi)(x) and proves
    that it is continuous, bounded by sup ||psi|| (p is nonexpansive,
    1.8.1) and zero off p^{-1}(spt psi), so that the integrals of
    NormalTopCylinderLimit.v apply to it.  Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms AlternatingDual CurrentCoefficientNorms CurrentDomain
  CurrentSpaces NormBoundedLinearTopology CurrentFormNonexpansivePullback
  CoareaPerturbationBound ContinuousVectorFamily CompactSupportFunctionUP
  CompactContinuousVectorFields SmoothTestEvaluation
  DistributionVariationDomain DistributionSubspaceTestValues
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopFunctional NormalTopCoefficient NormalTopIntegrable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopPullbackField.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n q : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation NY := (@current_form_comass R h2 (n + 1) q).
Local Notation hNY := (@current_form_comass_real_norm R h2 (n + 1) q).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (A_m Z R^o q).
Local Notation NA := (@current_form_comass R h2 n q).
Local Notation hNA := (@current_form_comass_real_norm R h2 n q).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E := (@current_smooth_space R h2 n setT hV q).
Local Notation ev := (@current_smooth_value R h2 n setT hV q).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV q).
Local Notation DT := (@current_test_space R h2 n setT hV q).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).
Local Notation p := (@normal_top_projection R n).
Local Notation point := (@normal_top_point R n).
Local Notation cyl := (@normal_top_cylinder R n).

(** Source for [normal_top_pullback_dual]: the linear map
    A^q(p) : A^q(R^n) -> A^q(R^{n+1}) of 1.4.1, pp. 17-18, which gives
    p^# psi in Federer 4.5.8, p. 481.  Definition. *)
Definition normal_top_pullback_dual : Hom A (A_m X R^o q) :=
  @HomMap R A (A_m X R^o q) (@A_m_dual R X Z R^o (hom_as_linear p) q)
    (introT (asboolP _) (@A_m_dual_linear R X Z R^o (hom_as_linear p) q)).

(** Source for [normal_top_pullback_dual_bound]: ||A^q(p) a|| <= ||a||
    for the comass, since |p(x)| <= |x| (1.8.1, p. 38), as used for
    p^# psi in Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_pullback_dual_bound (a : A) :
  NY (normal_top_pullback_dual a) <= NA a.
Proof.
apply: (@current_comass_nonexpansive_pullback R h2 (n + 1) n
  (hom_as_linear p)) => x.
exact: (coarea_block_projection_norms x).1.
Qed.

(** Source for [normal_top_pullback_field]: the field
    x |-> (p^# psi)(x) = A^q(p)(psi(p(x))) on R^{n+1}, Federer 4.5.8,
    p. 481 (4.1.6, p. 354).  Definition. *)
Definition normal_top_pullback_field (psi : DT) (x : UT) : A_m X R^o q :=
  normal_top_pullback_dual (dvalues psi (point (p (set_val x)))).

Variable psi : DT.

(** Source for [normal_top_pullback_support]: the compact set spt psi
    of R^n (as a subset of the domain R^n), Federer 4.5.8, p. 481
    (4.1.1, p. 344).  Definition. *)
Definition normal_top_pullback_support : set VT :=
  real_function_support (fun v : VT => NA (dvalues psi v)).

(** Source for [normal_top_pullback_support_compact]: spt psi is
    compact, Federer 4.1.1, p. 344, as used in 4.5.8, p. 481.
    Supporting lemma. *)
Lemma normal_top_pullback_support_compact :
  compact normal_top_pullback_support.
Proof.
exact: (@smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE psi).2.
Qed.

(** Source for [normal_top_pullback_field_bound]:
    ||(p^# psi)(x)|| <= ||psi(p(x))||, Federer 4.5.8, p. 481 (1.8.1).
    Supporting lemma. *)
Lemma normal_top_pullback_field_bound x :
  NY (normal_top_pullback_field psi x) <=
    NA (dvalues psi (point (p (set_val x)))).
Proof. exact: normal_top_pullback_dual_bound. Qed.

(** Source for [normal_top_pullback_field_zero]: p^# psi vanishes off
    p^{-1}(spt psi), Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_pullback_field_zero x :
  ~ cyl normal_top_pullback_support x ->
  normal_top_pullback_field psi x = 0.
Proof.
move=> hx; rewrite /normal_top_pullback_field.
suff -> : dvalues psi (point (p (set_val x))) = 0 by rewrite linear0.
apply: (compact_continuous_vector_zero_off_norm_support hNA) => hs.
by apply: hx; exists (point (p (set_val x))).
Qed.

(** Source for [normal_top_pullback_field_continuous]: p^# psi is
    continuous, Federer 4.5.8, p. 481 (psi is continuous, 4.1.1, and p
    and A^q(p) are bounded linear maps).  Supporting lemma. *)
Lemma normal_top_pullback_field_continuous :
  continuous (normal_top_pullback_field psi : UT -> real_norm_metric_space hNY).
Proof.
have hField := @smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE psi.
have hDual : norm_bounded_linear NA NY normal_top_pullback_dual.
  exists 1; split; first exact: ler01.
  by move=> a; rewrite mul1r; exact: normal_top_pullback_dual_bound.
have hc := @norm_bounded_linear_continuous R _ _ NA NY hNA hNY _ hDual.
move=> x.
have h1 := continuous_comp (@normal_top_lower_continuous R n x)
  (@normal_top_point_continuous R n (p (set_val x))).
have h3 := continuous_comp h1 (hField.1 (point (p (set_val x)))).
exact: (continuous_comp h3 (hc _)).
Qed.

End NormalTopPullbackField.
