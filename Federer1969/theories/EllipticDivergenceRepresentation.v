(** Federer (1969), 5.2.3, p. 537: the coordinate weak
    equation tested against an actual compact vector test
    has the negative-divergence action of the coordinate
    flux, when the flux is represented as distributions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormDifferentialUP Distributions
  CurrentMapDifferential SymmetricForms PartialFunctionUP PartialFunctionPair
  NormMetric SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport
  PartialFunctionSourcePostcomposition MeasureBasic MeasureUP MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness RestrictedIntegralIdentity
  SummableRealFunctionUP EllipticDistributionLimitUP EllipticSystemForms
  EllipticWeakDivergenceEquation EllipticDivergenceTestAction EllipticScalarTestValues
  EllipticCoordinateVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DivergenceRepresentation.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation S := [set x : T | U x].
Local Notation nu := (measure_restrict mu S).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation ex := (@coordinate_basis R m).
Local Notation DP i := (@distribution_test_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD (ex i)).
Local Notation Der i := (@distribution_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD (ex i)).
Local Notation I := ('I_m * 'I_k)%type.
Variable A : X -> S_m H R^o 2.
Variable lambda : R.
Variables (Omega : partial_function T H) (chi : partial_function T Y).
Variable f : X -> Y.
Variables (O : X -> H) (C : X -> Y).
Variables (P : 'I_m -> 'I_k -> DD) (Q : 'I_k -> DD).
Local Notation flux x j := (@elliptic_coordinate_flux R m k U A f x (O x) j).
Local Notation react x l := (lambda * f x l - C x l).
Local Notation hDensity := (@is_elliptic_scalar_distribution_density R m U hU).

(** Source for [elliptic_divergence_representation_test]: the
    coordinate identities in Federer 5.2.3, p. 537, when the
    printed flux and reaction are given by their distribution
    densities. Representatives agree almost everywhere with the
    original source graphs. *)
Theorem elliptic_divergence_representation_test (theta : X -> Y) :
  measure_measurable mu S -> is_elliptic_system_test U theta ->
  measure_almost_everywhere nu [set x | partial_function_graph Omega x (O x)] ->
  measure_almost_everywhere nu [set x | partial_function_graph chi x (C x)] ->
  (forall i j, hDensity (P i j) (fun x => flux x (i,j))) ->
  (forall j, hDensity (Q j) (fun x => react x j)) ->
  exists psi : 'I_k -> DT,
    (forall x j, U x -> tv (psi j) x = theta x j) /\
    (is_measure_integral nu (@elliptic_weak_divergence_integrand R m k U A lambda Omega chi f theta) 0%E <->
      \sum_(l < k) (- (\sum_(i < m) dv (Der i (P i l)) (psi l)) + dv (Q l) (psi l)) = 0).
Proof.
move=> hS hTheta hOm hC hP hQ.
have [psi [hValue hPartial]] := @elliptic_system_test_scalar_coordinates R m k U hU theta hTheta.
exists psi; split=> //.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
pose a := \sum_(l < k) (- (\sum_(i < m) dv (Der i (P i l)) (psi l)) + dv (Q l) (psi l)).
pose w (x : T) := \sum_(j < k)
  ((\sum_(i < m) flux x (i,j) * tv (DP i (psi j)) x) + react x j * tv (psi j) x).
have hInt : is_measure_subset_integral mu S (real_total_integrand w) a%:E :=
  @elliptic_divergence_action_integral R m k U hU P Q (fun i j x=>flux x (i,j))
    (fun j x=>react x j) psi hP hQ.
have hR := (@restricted_integral_zero_extension_iff R T mu hm S _ _ hS).2 hInt.
have hKnown := measure_almost_everywhere_and hn hOm hC.
have hDomain : measure_almost_everywhere nu S :=
  @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx=>hx).
have hAE := measure_almost_everywhere_and hn hDomain hKnown.
have hMixed : is_measure_integral nu (@elliptic_weak_divergence_integrand R m k U A lambda Omega chi f theta) a%:E.
  apply: (@measure_integral_almost_equal R T nu hn _ _ _ hR).
  apply: (measure_almost_everywhere_mono hn _ hAE)=> x [hx [ho hc]].
  exists (w x)%:E; split; first by apply/real_total_integrand_graph.
  apply/partial_function_source_postcompose_graph.
  exists (O x,C x); split; first by split.
  apply: (congr1 (@EFin R)).
  change ((\sum_(j : I) flux x j * @current_map_differential R m k U theta x (ex j.1) j.2) +
    (\sum_(l < k) react x l * theta x l) = w x).
  rewrite /w big_split /=.
  have hFlux : (\sum_(j : I) flux x j * @current_map_differential R m k U theta x (ex j.1) j.2) =
      \sum_(j < k) \sum_(i < m) flux x (i,j) * tv (DP i (psi j)) x.
    rewrite [RHS]exchange_big pair_bigA.
    apply: eq_bigr=> -[i j] _; by rewrite (hPartial x j (ex i) hx).
  rewrite hFlux; congr (_ + _); apply: eq_bigr=> l _.
  by rewrite (hValue x l hx).
split.
- move=> hZero; exact: (EFin_inj (measure_integral_unique hMixed hZero)).
- move=> hz.
  have hVal : a%:E=0%E := congr1 (@EFin R) hz.
  by rewrite -hVal.
Qed.

(** Source for [elliptic_scalar_tests_form_vector_test]: the
    independent scalar component tests of the coordinate system
    in Federer 5.2.3, p. 537, form one compact vector test.
    A finite union contains their supports. *)
Lemma elliptic_scalar_tests_form_vector_test (psi : 'I_k -> DT) :
  exists theta : X -> Y, is_elliptic_system_test U theta /\
    forall x j, tv (psi j) x=theta x j.
Proof.
have hSmooth j n := smooth_test_value_smooth hE (psi j) n.
have [theta [hTheta [hValue _]]] :=
  @elliptic_vector_of_scalar_fields R m k U (fun j=>tv (psi j)) hU hSmooth.
exists theta; split; last by move=> x j; rewrite hValue.
split; first exact: hTheta.
have hSupp j := smooth_test_support_bound hE (psi j).
have [K hK] := choice hSupp.
pose K0 := \bigcup_j smooth_compact_carrier (K j).
have hK0 : @compact (real_norm_metric_space GX) K0.
  rewrite /K0 -(@set_true 'I_k) bigcup_pred.
  by apply: bigsetU_compact=> j _; exact: smooth_compact_is_compact (K j).
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hK0.
change (@compact T ((fun x : X=>x) @` K0)) in hKT.
rewrite image_id in hKT.
exists K0; split; first exact: hKT.
split.
- move=> x [j _ hx]; exact: smooth_compact_in_domain (K j) x hx.
move=> x hx; apply/ffunP=> j; rewrite ffunE hValue.
have hxj : ~ smooth_compact_carrier (K j) x by move=> hj; apply: hx; by exists j.
exact: (smooth_function_compact_support_iff hE (K j) (smooth_test_inclusion hE (psi j))).1 (hK j) x hxj.
Qed.

(** Source for [elliptic_coordinate_distribution_equation_iff]:
    the divergence-form equation in Federer 5.2.3, p. 537,
    vanishes against every scalar coordinate test if and only
    if its combined integrand vanishes against every vector test. *)
Theorem elliptic_coordinate_distribution_equation_iff :
  measure_measurable mu S ->
  measure_almost_everywhere nu [set x | partial_function_graph Omega x (O x)] ->
  measure_almost_everywhere nu [set x | partial_function_graph chi x (C x)] ->
  (forall i j, hDensity (P i j) (fun x => flux x (i,j))) ->
  (forall j, hDensity (Q j) (fun x => react x j)) ->
  ((forall theta, is_elliptic_system_test U theta ->
      is_measure_integral nu (@elliptic_weak_divergence_integrand R m k U A lambda Omega chi f theta) 0%E) <->
    forall psi : 'I_k -> DT,
      \sum_(l < k) (- (\sum_(i < m) dv (Der i (P i l)) (psi l)) + dv (Q l) (psi l)) = 0).
Proof.
move=> hS hOm hC hP hQ.
split=> hweak.
- move=> psi.
  have [theta [hTheta hValue]] := elliptic_scalar_tests_form_vector_test psi.
  have [q [hq hAct]] := @elliptic_divergence_representation_test theta hS hTheta hOm hC hP hQ.
  have he : q = psi.
    apply: funext=> j; apply: (smooth_test_values_extensional hE)=> x hx.
    change (tv (q j) x=tv (psi j) x).
    exact (eq_trans (hq x j hx) (esym (hValue x j))).
  subst q.
  exact: hAct.1 (hweak theta hTheta).
move=> theta hTheta.
have [psi [_ hAct]] := @elliptic_divergence_representation_test theta hS hTheta hOm hC hP hQ.
exact: hAct.2 (hweak psi).
Qed.
End DivergenceRepresentation.
