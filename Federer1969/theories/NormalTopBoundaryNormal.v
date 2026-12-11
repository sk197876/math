(** Federer (1969), 4.5.8, p. 482: "clearly T is a locally normal
    current".  With n = d + 1, if T in D_n(R^n) is representable by
    integration and satisfies the boundary formula
    (dT)(psi) = (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi) for psi in
    D^d(R^n) (NormalTopBoundaryValue.v), then
    |(dT)(psi)| <= sup ||psi|| (||P1|| + ||P2||) p^{-1}(spt psi), with
    P1 = (dS) restricted Y_{n+1} and P2 = S restricted DY_{n+1}; the right
    side is a monotone gauge on K(R^n)^+ (p_# ||P1||, p_# ||P2|| are
    Radon), so dT is representable by integration (4.1.5, p. 350) and T
    belongs to N_n^loc(R^n).  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentCoefficientNorms MultivectorDualUP MultivectorDualSealed
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentBoundary
  CurrentTestExteriorDerivative
  CurrentIntegrationCriterion NormalisedCurrentSealed MeasureBasic
  NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP NormalCurrentsUP MeasureUP
  RadonMeasureUP MeasureIntegralUP FunctionLatticeUP
  CompactSupportFunctionUP ContinuousVectorFamily
  CompactContinuousVectorFields SmoothTestEvaluation
  DistributionVariationDomain DistributionSubspaceTestValues
  ExtendedRealOrderTopology NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopStatement NormalTopFunctional NormalTopBoundedCurrent
  NormalTopCoefficient NormalTopIntegrable NormalTopGauge
  NormalTopCylinderLimit NormalTopPullbackField NormalTopBoundaryValue.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopBoundaryNormal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation A := (A_m Z R^o d).
Local Notation NA := (@current_form_comass R h2 n d).
Local Notation hNA := (@current_form_comass_real_norm R h2 n d).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E := (@current_smooth_space R h2 n setT hV d).
Local Notation ev := (@current_smooth_value R h2 n setT hV d).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV d).
Local Notation DT := (@current_test_space R h2 n setT hV d).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R VT)).
Local Notation cyl := (@normal_top_cylinder R n).
Local Notation CB m := (@current_space R h2 n setT hV m).
Local Notation action m := (@current_value R h2 n setT hV m).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).

(** Source for [normal_top_measure_gauge]: the gauge
    M(f) = sup f mu p^{-1}(spt f) on K(R^n)^+ for a measure mu over
    R^{n+1}, Federer 4.5.8, p. 482 (the bound of dT, with
    mu[p^{-1}(K)] < oo, p. 481).  Definition. *)
Definition normal_top_measure_gauge (mu : set UT -> \bar R) (f : VT -> R) :
  R := sup (range f) * fine (mu (cyl (real_function_support f))).

(** Source for [normal_top_measure_gauge_monotone]: M is monotone on
    K(R^n)^+ if mu is a measure with mu p^{-1}(K) < oo for compact K,
    Federer 4.5.8, pp. 481-482, as required by 4.1.5, p. 350.
    Supplied proof detail. *)
Lemma normal_top_measure_gauge_monotone (mu : set UT -> \bar R) f g :
  is_measure mu -> (forall K, compact K -> (mu (cyl K) < +oo)%E) ->
  Kplus f -> Kplus g -> function_le f g ->
  normal_top_measure_gauge mu f <= normal_top_measure_gauge mu g.
Proof.
move=> hm hcyl hf hg hfg.
have [hsf hf0] := normal_top_kplus_sup hf.
have [hsg hg0] := normal_top_kplus_sup hg.
have hsup : sup (range f) <= sup (range g).
  have hdown : range f `<=` down (range g).
    move=> _ [v _ <-]; apply/downP.
    by exists (g v); [exists v | exact: hfg].
  exact: sup_le hdown hsf.1 hsg.
have hspt : real_function_support f `<=` real_function_support g.
  apply: closureS => v hv hgv; apply: hv; apply/eqP.
  by rewrite eq_le (hf.2 v) andbT -hgv; exact: hfg.
have hfin := hcyl _ hg.1.2.
have hc : cyl (real_function_support f) `<=`
    cyl (real_function_support g).
  by move=> x [v hv hvx]; exists v => //; exact: hspt.
have hle := measure_mono hm hc.
have hfinf := le_lt_trans hle hfin.
apply: ler_pM => //; first exact: fine_ge0 (measure_nonnegative hm _).
apply: fine_le => //; rewrite ge0_fin_numE //; exact: measure_nonnegative.
Qed.

(** Source for [normal_top_current_measure_laws]: for a current P
    representable by integration with p_# ||P|| Radon, ||P|| is a
    measure with ||P|| p^{-1}(K) < oo for compact K, Federer 4.5.8,
    p. 481.  Supporting lemma. *)
Lemma normal_top_current_measure_laws m (P : C m) : rep m P ->
  is_radon_measure (normal_top_image (normal_top_variation P)) ->
  is_measure (normal_top_variation P) /\
  forall K, compact K -> (normal_top_variation P (cyl K) < +oo)%E.
Proof.
move=> hP hR; split; last exact: normal_top_form_cylinder_finite.
rewrite (normal_top_variation_represented hP).
exact: (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n + 1) m setT hU P hP))).
Qed.

Variable S : C n.
Hypothesis hS : @is_locally_normal_current R h2 (n + 1) setT hU n S.
Hypothesis hRadon : @normal_top_radon_hypotheses R h2 n S.

Local Notation P1 := (normal_top_boundary_current S).
Local Notation P2 := (normal_top_last_current S).

(** Source for [normal_top_boundary_gauge]: the gauge
    M(f) = sup f (||P1|| + ||P2||) p^{-1}(spt f) bounding dT, Federer
    4.5.8, pp. 481-482.  Definition. *)
Definition normal_top_boundary_gauge (f : VT -> R) : R :=
  normal_top_measure_gauge (normal_top_variation P1) f +
  normal_top_measure_gauge (normal_top_variation P2) f.

(** Source for [normal_top_side_bound]:
    (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi) <=
    sup ||psi|| (||P1|| + ||P2||) p^{-1}(spt psi), Federer 4.5.8,
    p. 482.  Supplied proof detail. *)
Lemma normal_top_side_bound (psi : DT) :
  normal_top_boundary_side S psi <=
  normal_top_boundary_gauge (fun v => NA (dvalues psi v)).
Proof.
have [h1 h2' _ _] := normal_top_boundary_side_integrals psi hS hRadon.
have [_ hR2 hR1] := hRadon.
have hField := @smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE psi.
have hKp : Kplus (fun v => NA (dvalues psi v)).
  split; first exact: (@compact_continuous_vector_field_norm R VT A NA hNA
    (dvalues psi) hField).
  by move=> v; exact: (real_seminorm_nonnegative hNA.1).
have [hs _] := normal_top_kplus_sup hKp.
pose B := sup (range (fun v => NA (dvalues psi v))).
have hB x : current_form_comass h2 (normal_top_pullback_field psi x) <= B.
  apply: le_trans (@normal_top_pullback_field_bound R h2 n d psi x) _.
  by apply: ub_le_sup; [exact: hs.2 | eexists].
have hval (P : C d) : rep d P ->
    is_radon_measure (normal_top_image (normal_top_variation P)) ->
    `|normal_top_form_value P (normal_top_pullback_field psi)| <=
    normal_top_measure_gauge (normal_top_variation P)
      (fun v => NA (dvalues psi v)).
  move=> hP hRP.
  have [a [ha haB]] := @normal_top_form_integral R h2 n d P hP hRP
    (normal_top_pullback_field psi) (normal_top_pullback_support psi) B
    (@normal_top_pullback_support_compact R h2 n d psi)
    (@normal_top_pullback_field_continuous R h2 n d psi) hB
    (@normal_top_pullback_field_zero R h2 n d psi).
  by rewrite (normal_top_form_value_eq ha).
rewrite /normal_top_boundary_side /normal_top_boundary_gauge.
apply: le_trans (ler_norm _) _; apply: le_trans (ler_normB _ _) _.
by apply: lerD; apply: hval.
Qed.

(** Source for [normal_top_boundary_normal]: "clearly T is a locally
    normal current", Federer 4.5.8, p. 482: if T in D_n(R^n) is
    representable by integration and T(d psi) =
    (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi) for psi in
    D^{n-1}(R^n), then dT is representable by integration (4.1.5, p. 350,
    with the gauge [normal_top_boundary_gauge]) and T in N_n^loc(R^n).
    Supplied proof detail. *)
Theorem normal_top_boundary_normal (T : CB n) :
  @is_integration_representable_current R h2 n n setT hV T ->
  (forall psi : DT, action n T (dtest psi) = normal_top_boundary_side S psi) ->
  @is_locally_normal_current R h2 n setT hV n T.
Proof.
move=> hT hdT; split=> //=.
have [h1 h2' _ _] := normal_top_boundary_side_integrals (0 : DT) hS hRadon.
have [_ hR2 hR1] := hRadon.
have [hm1 hc1] := normal_top_current_measure_laws h1 hR1.
have [hm2 hc2] := normal_top_current_measure_laws h2' hR2.
have hmono f g : Kplus f -> Kplus g -> function_le f g ->
    normal_top_boundary_gauge f <= normal_top_boundary_gauge g.
  move=> hf hg hfg; apply: lerD.
  + exact: normal_top_measure_gauge_monotone hm1 hc1 hf hg hfg.
  + exact: normal_top_measure_gauge_monotone hm2 hc2 hf hg hfg.
have hbd (psi : DT) : action d (@current_boundary R h2 n d setT hV T) psi <=
    normal_top_boundary_gauge (fun v => NA (dvalues psi v)).
  rewrite current_boundary_evaluation hdT.
  exact: normal_top_side_bound.
have [T' [hT' hrep]] := @normal_top_bounded_current R h2 n d setT hV
  (action d (@current_boundary R h2 n d setT hV T))
  normal_top_boundary_gauge hmono hbd.
suff -> : @current_boundary R h2 n d setT hV T = T' by [].
apply: current_values_extensional => psi.
by rewrite hT'.
Qed.

End NormalTopBoundaryNormal.
