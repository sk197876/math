(** Federer (1969), 4.5.8, pp. 481-482: existence and uniqueness of the
    current T in D_n(R^n) with T(phi) = S(Y_{n+1} ^ p^# phi) for
    phi in D^n(R^n).  Here S(Y_{n+1} ^ p^# phi) is read as
    Q(f_phi o p) = int <Q->(x), f_phi(p(x))> d||Q|| x with
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1} (a 0-current) and
    f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>, as in the last display of
    p. 482.  T is a current representable by integration, by 4.1.5,
    p. 350, with the monotone gauge of NormalTopGauge.v.  Federer's
    route through T_j = p_#(S_j restricted Y_{n+1}) and the limit
    T(phi) = lim T_j(phi) is replaced by this direct integral; the
    limit is the dominated convergence of the same integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms ExteriorGrading CurrentCoefficientNorms
  MultivectorDualUP MultivectorDualSealed CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP NormalCurrentsUP MeasureUP
  RadonMeasureUP FunctionLatticeUP CompactSupportFunctionUP
  PartialFunctionUP ExtendedRealOrderTopology MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  CurrentZeroCovectorMaps ContinuousVectorFamily
  CompactContinuousVectorFields SmoothTestEvaluation
  DistributionVariationDomain DistributionSubspaceTestValues
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopFunctional NormalTopBoundedCurrent NormalTopCoefficient
  NormalTopIntegrable NormalTopGauge.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopExists.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E := (@current_smooth_space R h2 n setT hV n).
Local Notation ev := (@current_smooth_value R h2 n setT hV n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R VT)).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation pairing Q phi :=
  (real_total_integrand (fun x : UT => ed 0 (normal_top_density Q x)
    (zf (coef phi (p (set_val x)))))).

Section Functional.
Variables (Q : C 0) (hQ : rep 0 Q).
Hypothesis hRadon :
  is_radon_measure (normal_top_image (normal_top_variation Q)).

(** Source for [normal_top_functional_value]: T(phi) = S(Y_{n+1} ^ p^#
    phi) = Q(f_phi o p), Federer 4.5.8, pp. 481-482 (last display of
    p. 482).  Definition. *)
Definition normal_top_functional_value (phi : DT) : R :=
  normal_top_extension Q (fun x : UT => coef phi (p (set_val x))).

(** Source for [normal_top_functional_integral]: T(phi) is the integral
    int <Q->(x), f_phi(p(x))> d||Q|| x and |T(phi)| <= M(||phi||),
    Federer 4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_functional_integral (phi : DT) :
  is_measure_integral (normal_top_variation Q) (pairing Q phi)
    (normal_top_functional_value phi)%:E /\
  normal_top_functional_value phi <=
    normal_top_gauge Q (fun v => NA (dvalues phi v)).
Proof.
have hField := @smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE phi.
have hKp : Kplus (fun v => NA (dvalues phi v)).
  split; first exact: (@compact_continuous_vector_field_norm R VT A NA hNA
    (dvalues phi) hField).
  by move=> v; exact: (real_seminorm_nonnegative hNA.1).
have [hs h0] := normal_top_kplus_sup hKp.
have hb v : NA (dvalues phi v) <= sup (range (fun v => NA (dvalues phi v))).
  by apply: ub_le_sup; [exact: hs.2 | exists v].
have [c [hc hcB]] := @normal_top_pairing_integral R h2 n Q hQ hRadon phi _
  h0 hb.
rewrite /normal_top_functional_value (normal_top_extension_value hc).
split; first exact: hc.
exact: le_trans (ler_norm c) hcB.
Qed.

(** Source for [normal_top_functional_linear]: T is linear, Federer
    4.5.8, p. 482 (linearity of the integral, 2.4.4).  Supporting
    lemma. *)
Lemma normal_top_functional_linear :
  linear (normal_top_functional_value : DT -> R^o).
Proof.
move=> a phi psi.
have hm : is_measure (normal_top_variation Q).
  rewrite (normal_top_variation_represented hQ).
  exact: (distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU Q hQ))).
have [h1 _] := normal_top_functional_integral phi.
have [h3 _] := normal_top_functional_integral psi.
have h4 := real_total_integral_add hm
  (real_total_integral_scale hm a h1) h3.
suff hI : is_measure_integral (normal_top_variation Q)
    (pairing Q (a *: phi + psi))
    (a * normal_top_functional_value phi +
      normal_top_functional_value psi)%:E.
  exact: normal_top_extension_value hI.
suff -> : (fun x : UT => ed 0 (normal_top_density Q x)
    (zf (coef (a *: phi + psi) (p (set_val x))))) =
  (fun x => a * ed 0 (normal_top_density Q x) (zf (coef phi (p (set_val x))))
    + ed 0 (normal_top_density Q x) (zf (coef psi (p (set_val x))))).
  exact: h4.
apply: funext => x.
by rewrite normal_top_coefficient_linear -[a * _]/(a *: _) !linearP.
Qed.

(** Source for [normal_top_functional]: the linear functional
    phi |-> S(Y_{n+1} ^ p^# phi) on D^n(R^n), Federer 4.5.8, p. 482.
    Definition. *)
Definition normal_top_functional : Hom DT R^o :=
  @HomMap R DT R^o normal_top_functional_value
    (introT (asboolP _) normal_top_functional_linear).

End Functional.

(** Source for [federer_4_5_8_exists]: "there exists a T in
    N_n^loc(R^n) such that T(phi) = S(Y_{n+1} ^ p^# phi) for phi in
    D^n(R^n)", Federer 4.5.8, p. 481; here T is a current
    representable by integration (the normality of T is
    [federer_4_5_8_boundary]) and S(Y_{n+1} ^ p^# phi) is the integral
    of <Q->, f_phi o p> against ||Q||, Q = S restricted DY_1 ^ ... ^
    DY_n ^ Y_{n+1}, as in the last display of p. 482.  Direct
    formalisation (existence part). *)
Theorem federer_4_5_8_exists (S : C n) :
  @is_locally_normal_current R h2 (n + 1) setT hU n S ->
  @normal_top_radon_hypotheses R h2 n S ->
  exists T : CB, @is_integration_representable_current R h2 n n setT hV T /\
    forall phi : DT, is_measure_integral
      (normal_top_variation (normal_top_lower_current S))
      (pairing (normal_top_lower_current S) phi) (action T phi)%:E.
Proof.
move=> [hS _] [hRadon _ _].
have hQ := normal_top_lower_represented hS.
have [T [hT hTr]] := @normal_top_bounded_current R h2 n n setT hV
  (normal_top_functional hQ hRadon)
  (normal_top_gauge (normal_top_lower_current S))
  (@normal_top_gauge_monotone R h2 n _ hQ hRadon)
  (fun phi => (normal_top_functional_integral hQ hRadon phi).2).
exists T; split; first exact: hTr.
move=> phi; rewrite hT.
exact: (normal_top_functional_integral hQ hRadon phi).1.
Qed.

(** Source for [federer_4_5_8_unique]: "there exists a unique T",
    Federer 4.5.8, p. 481: two currents with the property of
    [federer_4_5_8_exists] agree on D^n(R^n) (uniqueness of integrals,
    2.4.2), hence are equal.  Direct formalisation (uniqueness part). *)
Theorem federer_4_5_8_unique (S : C n) (T T' : CB) :
  (forall phi : DT, is_measure_integral
    (normal_top_variation (normal_top_lower_current S))
    (pairing (normal_top_lower_current S) phi) (action T phi)%:E) ->
  (forall phi : DT, is_measure_integral
    (normal_top_variation (normal_top_lower_current S))
    (pairing (normal_top_lower_current S) phi) (action T' phi)%:E) ->
  T = T'.
Proof.
move=> hT hT'; apply: current_values_extensional => phi.
by have [] := measure_integral_unique (hT phi) (hT' phi).
Qed.

End NormalTopExists.
