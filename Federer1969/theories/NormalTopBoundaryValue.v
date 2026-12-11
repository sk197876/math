(** Federer (1969), 4.5.8, p. 481: the right side of the boundary
    formula "(dT)(psi) = (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi)
    for psi in D^{n-1}(R^n)", with n = d + 1.
    As for T (NormalTopExists.v), the two terms are read through the
    integral representations of the d-currents P1 = (dS) restricted
    Y_{n+1} and P2 = S restricted DY_{n+1} (4.1.7, p. 358):
    (dS)(Y_{n+1} ^ p^# psi) = int <P1->, p^# psi> d||P1|| and
    S(DY_{n+1} ^ p^# psi) = int <P2->, p^# psi> d||P2||, since p^# psi is
    not of compact support.  This file defines these values and proves
    that the integrals exist under the hypotheses of 4.5.8 (p_# ||P1||
    and p_# ||P2|| are Radon measures).  Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentCoefficientNorms MultivectorDualUP MultivectorDualSealed
  CurrentDomain CurrentSpaces CurrentContraction CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentRepresentableSmoothProducts NormalCurrentsUP MeasureUP
  RadonMeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP
  DistributionVariationDomain NormalTopSlab NormalTopSlabForm
  NormalTopForms NormalTopStatement NormalTopFunctional
  NormalTopCoefficient NormalTopIntegrable NormalTopCylinderLimit
  NormalTopPullbackField FunctionLatticeUP CompactSupportFunctionUP
  ContinuousVectorFamily CompactContinuousVectorFields SmoothTestEvaluation
  DistributionSubspaceTestValues NormalTopGauge.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopBoundaryValue.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed := (@MultivectorDual.evaluation R X d).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DT := (@current_test_space R h2 n setT hV d).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation A := (A_m Z R^o d).
Local Notation NA := (@current_form_comass R h2 n d).
Local Notation hNA := (@current_form_comass_real_norm R h2 n d).
Local Notation NY := (@current_form_comass R h2 (n + 1) d).
Local Notation E := (@current_smooth_space R h2 n setT hV d).
Local Notation ev := (@current_smooth_value R h2 n setT hV d).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV d).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R VT)).

(** Source for [normal_top_pullback_field_bounded]: p^# psi is bounded
    by sup ||psi||, Federer 4.5.8, p. 481 (psi is continuous with
    compact support, 4.1.1, and p is nonexpansive).  Supporting lemma. *)
Lemma normal_top_pullback_field_bounded (psi : DT) :
  exists B : R, 0 <= B /\ forall x, NY (field psi x) <= B.
Proof.
have hField := @smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE psi.
have hKp : Kplus (fun v => NA (dvalues psi v)).
  split; first exact: (@compact_continuous_vector_field_norm R VT A NA hNA
    (dvalues psi) hField).
  by move=> v; exact: (real_seminorm_nonnegative hNA.1).
have [hs h0] := normal_top_kplus_sup hKp.
exists (sup (range (fun v => NA (dvalues psi v)))); split=> // x.
apply: le_trans (@normal_top_pullback_field_bound R h2 n d psi x) _.
by apply: ub_le_sup; [exact: hs.2 | eexists].
Qed.

(** Source for [normal_top_boundary_current]: the d-current
    P1 = (dS) restricted Y_{n+1} for S in D_n(R^{n+1}), n = d + 1,
    Federer 4.5.8, p. 481 (4.1.7, p. 355).  Definition. *)
Definition normal_top_boundary_current (S : C n) : C d :=
  @current_contraction R h2 (n + 1) 0 d setT hU (normal_top_height_form h2 n)
    (@current_boundary R h2 (n + 1) d setT hU S).

(** Source for [normal_top_last_current]: the d-current
    P2 = S restricted DY_{n+1} for S in D_n(R^{n+1}), n = d + 1,
    Federer 4.5.8, p. 481 (4.1.7, p. 355).  Definition. *)
Definition normal_top_last_current (S : C n) : C d :=
  @current_contraction R h2 (n + 1) 1 d setT hU (normal_top_last_form h2 n) S.

(** Source for [normal_top_boundary_variation_current]: ||(dS)
    restricted Y_{n+1}|| is the variation of P1, Federer 4.5.8, p. 481.
    Supporting lemma (unfolding for n = d + 1). *)
Lemma normal_top_boundary_variation_current (S : C n) :
  normal_top_boundary_variation S =
  normal_top_variation (normal_top_boundary_current S).
Proof. by []. Qed.

(** Source for [normal_top_last_variation_current]: ||S restricted
    DY_{n+1}|| is the variation of P2, Federer 4.5.8, p. 481.
    Supporting lemma (unfolding for n = d + 1). *)
Lemma normal_top_last_variation_current (S : C n) :
  normal_top_last_variation S =
  normal_top_variation (normal_top_last_current S).
Proof. by []. Qed.

(** Source for [normal_top_form_value]: the value
    [P](Phi) = int <P->(x), Phi(x)> d||P|| x of a d-current P at a
    d-form field Phi, as in "(dS)(Y_{n+1} ^ p^# psi)" and
    "S(DY_{n+1} ^ p^# psi)", Federer 4.5.8, p. 481 (4.1.7, p. 358); 0 if
    the integral does not exist.  Definition. *)
Definition normal_top_form_value (P : C d) (Phi : UT -> A_m X R^o d) : R :=
  xget 0 [set a : R | is_measure_integral (normal_top_variation P)
    (real_total_integrand (fun x => ed (normal_top_density P x) (Phi x)))
    a%:E].

(** Source for [normal_top_form_value_eq]: if the integral exists and
    equals a, then [P](Phi) = a, Federer 4.5.8, p. 481 (uniqueness of
    integrals, 2.4.2).  Supporting lemma. *)
Lemma normal_top_form_value_eq (P : C d) Phi (a : R) :
  is_measure_integral (normal_top_variation P)
    (real_total_integrand (fun x => ed (normal_top_density P x) (Phi x)))
    a%:E ->
  normal_top_form_value P Phi = a.
Proof.
move=> ha; rewrite /normal_top_form_value.
case: xgetP => [b _ hb|hn]; last by have := hn a ha.
by have [] := measure_integral_unique hb ha.
Qed.

(** Source for [normal_top_boundary_side]: the right side
    (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi) of the boundary
    formula of Federer 4.5.8, p. 481.  Definition. *)
Definition normal_top_boundary_side (S : C n) (psi : DT) : R :=
  normal_top_form_value (normal_top_boundary_current S) (field psi) -
  normal_top_form_value (normal_top_last_current S) (field psi).

(** Source for [normal_top_boundary_side_integrals]: under the
    hypotheses of Federer 4.5.8, p. 481, both integrals
    int <P1->, p^# psi> d||P1|| and int <P2->, p^# psi> d||P2|| exist
    and give the values of [normal_top_boundary_side].  Supplied proof
    detail. *)
Lemma normal_top_boundary_side_integrals (S : C n) (psi : DT) :
  @is_locally_normal_current R h2 (n + 1) setT hU n S ->
  @normal_top_radon_hypotheses R h2 n S ->
  [/\ rep d (normal_top_boundary_current S), rep d (normal_top_last_current S),
    is_measure_integral (normal_top_variation (normal_top_boundary_current S))
      (real_total_integrand (fun x =>
        ed (normal_top_density (normal_top_boundary_current S) x)
          (field psi x)))
      (normal_top_form_value (normal_top_boundary_current S) (field psi))%:E &
    is_measure_integral (normal_top_variation (normal_top_last_current S))
      (real_total_integrand (fun x =>
        ed (normal_top_density (normal_top_last_current S) x) (field psi x)))
      (normal_top_form_value (normal_top_last_current S) (field psi))%:E].
Proof.
move=> [hS hdS] [_ hR2 hR1].
have h1 : rep d (normal_top_boundary_current S).
  exact: (@current_contraction_represented R h2 (n + 1) 0 d setT hU).
have h2' : rep d (normal_top_last_current S).
  exact: (@current_contraction_represented R h2 (n + 1) 1 d setT hU).
have hint (P : C d) : rep d P ->
    is_radon_measure (normal_top_image (normal_top_variation P)) ->
    is_measure_integral (normal_top_variation P)
      (real_total_integrand (fun x =>
        ed (normal_top_density P x) (field psi x)))
      (normal_top_form_value P (field psi))%:E.
  move=> hP hRP.
  have [B [_ hB]] := normal_top_pullback_field_bounded psi.
  have [a [ha _]] := @normal_top_form_integral R h2 n d P hP hRP (field psi)
    (normal_top_pullback_support psi) B
    (@normal_top_pullback_support_compact R h2 n d psi)
    (@normal_top_pullback_field_continuous R h2 n d psi)
    hB (@normal_top_pullback_field_zero R h2 n d psi).
  by rewrite (normal_top_form_value_eq ha).
split=> //; first exact: hint.
exact: hint.
Qed.

End NormalTopBoundaryValue.
