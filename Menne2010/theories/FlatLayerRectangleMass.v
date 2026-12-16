(** Menne (2010), proof of 3.1, p. 379.
    Pass from the separated smooth test identity
    to the mass of each compact rectangle in
    the local product coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormRegularity RealMetricBackground
  CompactSupportFunctionUP EuclideanLebesgueDimensions MeasureUP MeasureBasic
  RadonMeasureUP RadonBorelRegularity RadonCompactRestriction MeasureRestriction
  MeasureRestrictionSupport MeasureIntegralUP MeasureCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionConstruction SummableRealFunctionUP.
From Allard Require Import AllardWeakTopology AllardRadialTestLimit.
From Menne2010 Require Import FlatLayerCutoffTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerRectangleMass.
Variables (R : realType) (k l n : nat).
Local Notation P d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (P n)).
Local Notation F d := (real_norm_metric_space (inner_norm_real_norm (P d))).
Local Notation S := (real_line_metric R).
Local Notation smooth d g := (norm_class_all_orders (inner_norm_real_norm (P d))
  (@scalar_absolute_value_norm R) setT g).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation measure_L := (@euclidean_lebesgue_is_measure R k).
Variables (mu : set X -> \bar R) (nu : set (F l) -> \bar R).
Variables (p : X -> F k) (q : X -> F l).
Variables (A : set (F k)) (B : set (F l)) (K : set X).
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu) (compact_K : compact K).
Hypotheses (radon_L : @is_radon_measure R (F k) L) (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Hypotheses (continuous_p : continuous p) (continuous_q : continuous q).
Hypothesis covers_rectangle : (p @^-1` A) `&` (q @^-1` B) `<=` K.
Local Notation muK := (measure_restrict mu K).

Local Lemma compact_indicator_limit (Y : topologicalType) (beta : set Y -> \bar R)
    (C K0 : set Y) (f : nat -> Y -> R) :
  is_measure beta -> is_radon_measure beta -> compact C -> compact K0 ->
  (forall i, compactly_supported_continuous_functions (f i)) ->
  (forall i y, 0 <= f i y <= 1) -> (forall i y, ~ K0 y -> f i y = 0) ->
  (forall i y, C y -> f i y = 1) ->
  (forall y, ~ C y -> exists j, forall i, (j <= i)%N -> f i y = 0) ->
  (fun i => (radon_value beta (f i) : S)) @ \oo --> (fine (beta C) : S).
Proof.
move=> measure_beta radon_beta compact_C compact_K0 compact_f range_f off_K0 on_C vanish.
have [chi spec] := @characteristic_function_exists R Y C.
have C_meas := radon_compact_measurable measure_beta radon_beta compact_C.
have C_finite : beta C \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_beta C)).
  exact (@radon_compact_finite R Y beta radon_beta C compact_C).
have chi_integral : is_measure_integral beta (real_total_integrand chi) (fine (beta C))%:E.
  rewrite fineK //.
  exact: (@measure_characteristic_integral R Y beta measure_beta C chi spec C_meas).
have bound_f i y : `|f i y| <= 1.
  by have /andP [nn upper] := range_f i y; rewrite ger0_norm.
have pointwise y : exists j, forall i, (j <= i)%N -> f i y = chi y.
  case: (pselect (C y))=> hy.
  - by exists 0%N=> i _; rewrite (characteristic_on_set spec hy) on_C.
  - by have [j hj] := vanish y hy; exists j=> i ij; rewrite (characteristic_off_set spec hy) hj.
have [_ converges] := @allard_radial_eventual_test_limit R Y beta f chi K0 1
  measure_beta radon_beta compact_K0 compact_f chi_integral.1 bound_f off_K0 pointwise.
by rewrite (@radon_valueP R Y beta chi _ chi_integral) in converges.
Qed.

Theorem menne_flat_layer_compact_rectangle_mass (CA : set (F k)) (CB : set (F l)) :
  open A -> open B -> compact CA -> compact CB -> A `<=` CA -> B `<=` CB ->
  (forall (C : set (F k)) (D : set (F l)) (phi : F k -> R^o) (psi : F l -> R^o),
    compact C -> C `<=` A -> smooth k phi -> compactly_supported_continuous_functions phi ->
    (forall x, ~ C x -> phi x = 0) ->
    compact D -> D `<=` B -> smooth l psi -> compactly_supported_continuous_functions psi ->
    (forall y, ~ D y -> psi y = 0) -> (forall y, 0 <= psi y) ->
    is_measure_integral muK (real_total_integrand (fun x => phi (p x)*psi (q x)))
      (radon_value L phi*radon_value nu psi)%:E) ->
  forall C D, compact C -> compact D -> C `<=` A -> D `<=` B ->
    mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E.
Proof.
move=> open_A open_B compact_CA compact_CB A_CA B_CB factor C D compact_C compact_D C_A D_B.
have [phi [phi_data phi_range phi_one phi_vanish]] :=
  @menne_flat_layer_cutoff_tests R k A C open_A compact_C C_A.
have [psi [psi_data psi_range psi_one psi_vanish]] :=
  @menne_flat_layer_cutoff_tests R l B D open_B compact_D D_B.
have phi_off i x : ~ CA x -> phi i x = 0.
  by move=> hx; apply: real_function_zero_off_support=> hs; exact: hx (A_CA x ((phi_data i).2.2 x hs)).
have psi_off i x : ~ CB x -> psi i x = 0.
  by move=> hx; apply: real_function_zero_off_support=> hs; exact: hx (B_CB x ((psi_data i).2.2 x hs)).
have phi_limit := @compact_indicator_limit (F k) L C CA phi measure_L radon_L compact_C compact_CA
  (fun i => (phi_data i).2.1) phi_range phi_off phi_one phi_vanish.
have psi_limit := @compact_indicator_limit (F l) nu D CB psi measure_nu radon_nu compact_D compact_CB
  (fun i => (psi_data i).2.1) psi_range psi_off psi_one psi_vanish.
pose E0 := (p @^-1` C) `&` (q @^-1` D).
have E0_K : E0 `<=` K by move=> x [hx hy]; apply: covers_rectangle; split; [exact: C_A | exact: D_B].
have closed_E0 : closed E0.
  apply: closedI.
  - exact: (continuous_closedP p).1 continuous_p C (compact_closed (@metric_hausdorff R (F k)) compact_C).
  - exact: (continuous_closedP q).1 continuous_q D (compact_closed (@metric_hausdorff R (F l)) compact_D).
have compact_E0 : compact E0 := subclosed_compact closed_E0 compact_K E0_K.
pose prod i (x : X) := phi i (p x) * psi i (q x).
have prod_off i x : ~ K x -> prod i x = 0.
  move=> hx.
  case: (pselect (A (p x)))=> px.
  - have hq : ~ B (q x) by move=> qx; apply: hx; exact: covers_rectangle x (conj px qx).
    rewrite /prod (_ : psi i (q x) = 0) ?mulr0 //.
    by apply: real_function_zero_off_support=> hs; apply: hq; exact: (psi_data i).2.2 _ hs.
  - rewrite /prod (_ : phi i (p x) = 0) ?mul0r //.
    by apply: real_function_zero_off_support=> hs; apply: px; exact: (phi_data i).2.2 _ hs.
have prod_compact i : compactly_supported_continuous_functions (prod i).
  split.
  - move=> x; exact: (@continuousM R X _ _ x
      (continuous_comp (@continuous_p x) ((phi_data i).2.1.1 (p x)))
      (continuous_comp (@continuous_q x) ((psi_data i).2.1.1 (q x)))).
  - exact: (@real_function_compact_support_in_closed_set R X (prod i) K compact_K
      (compact_closed (@metric_hausdorff R X) compact_K) (prod_off i)).
have prod_range i x : 0 <= prod i x <= 1.
  have /andP [p0 p1] := phi_range i (p x).
  have /andP [q0 q1] := psi_range i (q x).
  by apply/andP; split; [exact: mulr_ge0 p0 q0 | rewrite -[1]mul1r; exact: ler_pM p0 q0 p1 q1].
have prod_one i x : E0 x -> prod i x = 1.
  by move=> [hx hy]; rewrite /prod (phi_one i _ hx) (psi_one i _ hy) mulr1.
have prod_vanish x : ~ E0 x -> exists j, forall i, (j <= i)%N -> prod i x = 0.
  move=> hx; case: (pselect (C (p x)))=> pC.
  - have qD : ~ D (q x) by move=> hd; apply: hx; split.
    by have [j hj] := psi_vanish _ qD; exists j=> i ji; rewrite /prod hj // mulr0.
  - by have [j hj] := phi_vanish _ pC; exists j=> i ji; rewrite /prod hj // mul0r.
have measure_muK := measure_restrict_is_measure measure_mu K.
have radon_muK := radon_measure_compact_restriction measure_mu radon_mu compact_K.
have prod_limit := @compact_indicator_limit X muK E0 K prod measure_muK radon_muK compact_E0 compact_K
  prod_compact prod_range prod_off prod_one prod_vanish.
have separated i : radon_value muK (prod i) = radon_value L (phi i)*radon_value nu (psi i).
  apply: (@radon_valueP R X muK).
  exact: (factor _ _ (phi i) (psi i) (phi_data i).2.1.2 (phi_data i).2.2 (phi_data i).1 (phi_data i).2.1
    (fun x off => real_function_zero_off_support off) (psi_data i).2.1.2 (psi_data i).2.2 (psi_data i).1
    (psi_data i).2.1 (fun y off => real_function_zero_off_support off) (fun y => (andP (psi_range i y)).1)).
have same : (fun i => (radon_value muK (prod i) : S)) =
    (fun i => (radon_value L (phi i)*radon_value nu (psi i) : S)) by apply: funext=> i; exact: separated.
have component_limit : (fun i => (radon_value L (phi i)*radon_value nu (psi i) : S)) @ \oo -->
    (fine (L C)*fine (nu D) : S).
  exact: (@cvgM R nat \oo eventually_filter _ _ _ _ phi_limit psi_limit).
rewrite same in prod_limit.
have fine_eq : fine (muK E0) = fine (L C)*fine (nu D) :=
  @cvg_unique S (@metric_hausdorff R S) _ _ _ _ prod_limit component_limit.
have finite_muK : muK E0 \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_muK E0)).
  exact (@radon_compact_finite R X muK radon_muK E0 compact_E0).
have finite_L : L C \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_L C)).
  exact (@radon_compact_finite R (F k) L radon_L C compact_C).
have finite_nu : nu D \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_nu D)).
  exact (@radon_compact_finite R (F l) nu radon_nu D compact_D).
rewrite -(@measure_restrict_subset_value R X mu K E0 E0_K) -(fineK finite_muK) fine_eq EFinM !fineK //.
Qed.

End FlatLayerRectangleMass.
