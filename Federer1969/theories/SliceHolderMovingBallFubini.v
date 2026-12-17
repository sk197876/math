(** Federer (1969), 4.3.10, p. 447: interchange the time
    and transverse parameter in the moving-ball estimate.
    Apply 2.6.2(3)–(4), pp. 115–117, first to the joint
    ball relation and then to its variation profile. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormMetricSubtractContinuity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanNormClosedBalls
  EuclideanNormCountableBase EuclideanLebesgueDimensions MetricClosedBalls InnerMetric
  InnerOwnNormTopology HomeomorphismUP
  RealMetricBackground LebesgueScalarMeasure StieltjesBorelRegularity
  MeasureUP MeasureBasic MeasurePushforward BorelRegularMeasureUP BorelRegularHomeomorphicPushforward
  TopologicalBorel BorelFamilyBasic
  TopologicalProductMaps ContinuousBorelPreimages ProductCountableBaseConstruction
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  ProductMeasure ProductSections ProductSetFubini ProductBorelRegularity
  CountablyMeasurableUP CountablyMeasurableProduct CountablyMeasurableSubsets
  CountablyMeasurableFunctions CountablyMeasurableNullModification MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureDensityNullSets
  ParameterizedIntegral PartialProductSections ProductFunctionFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_holder_norm_borel_regular]: the same
    measures in the two Euclidean metric presentations of
    Federer 3.2.3, p. 243, and the Borel hull of 2.2.3,
    pp. 61–62, as used in the Fubini estimate of 4.3.10. *)
Lemma slice_holder_norm_borel_regular (R : realType) n
    (mu : set (R_n R n) -> \bar R) :
  is_measure mu ->
  @is_borel_regular_measure R (inner_metric_space (@euclidean_inner_productP R n)) mu <->
  @is_borel_regular_measure R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) mu.
Proof.
move=> hMu.
pose X := inner_metric_space (@euclidean_inner_productP R n).
pose Y := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose f (x : X) : Y := x.
pose g (y : Y) : X := y.
have h : is_homeomorphism_with_inverse f g :=
  inner_own_norm_homeomorphism (@euclidean_inner_productP R n).
have hf : measure_pushforward f mu = mu.
  by apply: funext=> A; rewrite /measure_pushforward /f preimage_id.
have hg : measure_pushforward g mu = mu.
  by apply: funext=> A; rewrite /measure_pushforward /g preimage_id.
split=> hReg.
- have h' := @borel_regular_homeomorphic_pushforward R X Y mu hMu f g (homeomorphism_left_inverse h)
    (homeomorphism_right_inverse h) (homeomorphism_continuous h)
    (homeomorphism_inverse_continuous h) hReg.
  by rewrite hf in h'.
- have h' := @borel_regular_homeomorphic_pushforward R Y X mu hMu g f (homeomorphism_right_inverse h)
    (homeomorphism_left_inverse h) (homeomorphism_inverse_continuous h)
    (homeomorphism_continuous h) hReg.
  by rewrite hg in h'.
Qed.

Section SliceHolderMovingBallFubini.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation T := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation B y r := (@metric_closed_ball R [the metricType R of T] y r).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation P := (product_measure hLeb hL1).
Local Notation hP := (product_measure_is_measure hLeb hL1).
Variable mu : set T -> \bar R.
Hypotheses (hMu : is_measure mu) (hReg : is_borel_regular_measure mu)
  (hCount : measure_countably_measurable mu setT).
Variable centre : T*S -> T.
Hypothesis hCentre : continuous (centre : T*S -> T).
Variables (A : set T) (I : set S).
Hypotheses (hA : borel_set A) (hI : borel_set I).
Variable rho : R.
Local Notation W z t := (mu (B (centre (z,t)) rho)).

(** Source for [slice_holder_moving_ball_fubini]: the two
    integrals over time and the midpoint ball in Federer
    4.3.10, p. 447. The set in the product records the
    two restrictions and the moving closed ball. *)
Lemma slice_holder_moving_ball_fubini :
  exists v : \bar R,
    is_measure_subset_integral Leb A (parameterized_integral L1 (fun z =>
      partial_function_zero_extension 0%E I (partial_function_total (fun t => W z t)))) v /\
    is_measure_subset_integral L1 I (parameterized_integral Leb (fun t =>
      partial_function_zero_extension 0%E A (partial_function_total (fun z => W z t)))) v.
Proof.
pose J : set ((T*S)*T) := [set p | (A p.1.1 /\ I p.1.2) /\ B (centre p.1) rho p.2].
have [DY hDY] := @euclidean_norm_countable_open_base R n.
have [DT hDT] := @real_line_countable_open_base_exists R.
have [DP hDP] := product_countable_open_base_exists hDY hDT.
have hLebReg := (@slice_holder_norm_borel_regular R n Leb hLeb).1
  (euclidean_lebesgue_borel_regular R n).
have hPReg := @product_measure_borel_regular R T S Leb L1 hLeb hL1
  DY DT hDY hDT hLebReg (lebesgue_scalar_borel_regular R).
have hJReg := @product_measure_borel_regular R [the topologicalType of (T*S)%type] T P mu
  hP hMu DP DY hDP hDY hPReg hReg.
pose X0 := [the topologicalType of (T*S)%type].
pose X1 := [the topologicalType of (X0*T)%type].
have hDiff : continuous (fun p : X1 => (centre p.1-p.2 : T)).
  have hPair := @first_factor_map_continuous X0 T T centre hCentre.
  move=> p; exact: (@continuous_comp X1 [the topologicalType of (T*T)%type] T
    (fun q : X1 => (centre q.1,q.2)) (fun q : T*T => q.1-q.2)
    p (hPair p) (@real_norm_metric_subtract_continuous R Y N hN (centre p.1,p.2))).
have hJ1 : continuous (fun p : X1 => (p.1.1 : T)).
  move=> p; exact: (@continuous_comp X1 X0 T (@fst X0 T) (@fst T S)
    p (@first_projection_continuous X0 T p) (@first_projection_continuous T S p.1)).
have hJ2 : continuous (fun p : X1 => (p.1.2 : S)).
  move=> p; exact: (@continuous_comp X1 X0 S (@fst X0 T) (@snd T S)
    p (@first_projection_continuous X0 T p) (@second_projection_continuous T S p.1)).
have hJ : borel_set J.
  change (borel_set (((fun p : (T*S)*T => p.1.1) @^-1` A `&`
    (fun p : (T*S)*T => p.1.2) @^-1` I) `&` [set p : (T*S)*T | B (centre p.1) rho p.2])).
  apply: (borel_family_binary_intersection (borel_sets_family _)).
  - apply: (borel_family_binary_intersection (borel_sets_family _)).
    + exact: (@continuous_borel_preimage X1 T _ hJ1 A hA).
    + exact: (@continuous_borel_preimage X1 S _ hJ2 I hI).
  - have hEq : [set p : (T*S)*T | B (centre p.1) rho p.2] =
        (fun p : (T*S)*T => (centre p.1-p.2 : T)) @^-1` B 0 rho.
      apply/seteqP; split=> p.
      + change (is_true (N (centre p.1-p.2) <= rho) ->
          is_true (N (0-(centre p.1-p.2)) <= rho)).
        by rewrite sub0r (real_seminorm_negate hN.1).
      + change (is_true (N (0-(centre p.1-p.2)) <= rho) ->
          is_true (N (centre p.1-p.2) <= rho)).
        by rewrite sub0r (real_seminorm_negate hN.1).
    have hBall : @borel_set T (B (0:T) rho) :=
      @closed_borel_set T _ (@metric_closed_ball_closed R T (0:T) rho).
    rewrite hEq.
    exact: (@continuous_borel_preimage X1 T (fun p : X1 => (centre p.1-p.2 : T))
      hDiff _ hBall).
have hWhole := product_whole_countably_measurable hLeb hL1 (euclidean_lebesgue_countably_measurable R n)
  (lebesgue_scalar_countably_measurable R).
have hJC : measure_countably_measurable (product_measure hP hMu) J.
  have hProd := product_measure_is_measure hP hMu.
  have hJM : measure_measurable (product_measure hP hMu) J :=
    @borel_regular_borel_measurable R X1 _ hProd hJReg J hJ.
  have hJT : measure_countably_measurable (product_measure hP hMu) setT :=
    product_whole_countably_measurable hP hMu hWhole hCount.
  exact (@measurable_subset_countably_measurable R [the choiceType of ((T*S)*T)%type]
    (product_measure hP hMu) hProd J setT hJM (subsetT J) hJT).
pose v := product_measure hP hMu J.
have hMass := (@product_set_fubini R [the choiceType of (T*S)%type]
  [the choiceType of T] P mu hP hMu J hJC).2.2.1.
pose F (p : T*S) := if pselect (A p.1 /\ I p.2) then W p.1 p.2 else 0%E.
have hMassF : is_measure_integral P (partial_function_total F) v.
  apply: (measure_integral_graph_equivalent _ hMass)=> p b.
  change (mu (product_vertical_section J p) = b <-> F p = b).
  rewrite /F; case: pselect=> hp.
  - have -> : product_vertical_section J p = B (centre p) rho.
      apply/seteqP; split=> x; first by move=> [_ hx].
      by move=> hx; split.
    have hEta : (p.1,p.2) = p by case: (p).
    change (mu (B (centre p) rho) = b <-> mu (B (centre (p.1,p.2)) rho) = b).
    by rewrite hEta.
  - have -> : product_vertical_section J p = set0.
      apply/seteqP; split=> x; first by move=> [hx _]; exact: hp hx.
      by move=> [].
    by rewrite measure_empty.
have hCountF := countably_measurable_function_on_countable_source hP
  (@extended_real_zero_closed R) hWhole hMassF.1.
have [hLeft hRight] := @product_function_fubini R [the choiceType of T] [the choiceType of S]
  Leb L1 hLeb hL1 (partial_function_total F) v hMassF hCountF.
pose V0 z := partial_function_zero_extension 0%E I (partial_function_total (fun t => W z t)).
pose H0 t := partial_function_zero_extension 0%E A (partial_function_total (fun z => W z t)).
exists v; split.
- rewrite /is_measure_subset_integral.
  apply: (measure_integral_graph_equivalent _ hLeft)=> z b.
  rewrite (@parameterized_integral_specification _ _ _ L1
    (partial_product_vertical_section (partial_function_total F)) z b).
  change (is_measure_integral L1 (partial_product_vertical_section (partial_function_total F) z) b <->
    partial_function_graph (partial_function_zero_extension 0%E A (parameterized_integral L1 V0)) z b).
  case: (pselect (A z))=> hz.
  + rewrite (@partial_function_zero_extension_on _ _ 0%E A (parameterized_integral L1 V0) z b hz)
      (@parameterized_integral_specification _ _ _ L1 V0 z b).
    have hG t u : partial_function_graph (partial_product_vertical_section (partial_function_total F) z) t u <->
        partial_function_graph (V0 z) t u.
      rewrite /V0; case: (pselect (I t))=> ht.
      + rewrite (@partial_function_zero_extension_on _ _ 0%E I (partial_function_total (fun t => W z t)) t u ht).
        change (F (z,t) = u <-> W z t = u).
        by rewrite /F; case: pselect=> // h; exfalso; apply: h.
      + rewrite (@partial_function_zero_extension_off _ _ 0%E I (partial_function_total (fun t => W z t)) t u ht).
        change ((if pselect (A z /\ I t) then W z t else 0%E) = u <-> u = 0%E).
        destruct (pselect (A z /\ I t)) as [h|h].
        * exfalso; exact: ht h.2.
        by simpl; split=> e; symmetry.
    split=> hb.
    * exact: (measure_integral_graph_equivalent hG hb).
    * exact: (measure_integral_graph_equivalent (fun t u => iff_sym (hG t u)) hb).
  + rewrite (@partial_function_zero_extension_off _ _ 0%E A (parameterized_integral L1 V0) z b hz).
    have hZ : is_measure_integral L1 (partial_product_vertical_section (partial_function_total F) z) 0%E.
      apply: (measure_integral_graph_equivalent _ (measure_extended_zero_integral hL1))=> t u.
      change (0%E = u <-> F (z,t) = u).
      by rewrite /F; case: pselect=> // -[].
    split; first by move=> hb; exact: measure_integral_unique hb hZ.
    by move=> ->.
- rewrite /is_measure_subset_integral.
  apply: (measure_integral_graph_equivalent _ hRight)=> t b.
  rewrite (@parameterized_integral_specification _ _ _ Leb
    (partial_product_horizontal_section (partial_function_total F)) t b).
  change (is_measure_integral Leb (partial_product_horizontal_section (partial_function_total F) t) b <->
    partial_function_graph (partial_function_zero_extension 0%E I (parameterized_integral Leb H0)) t b).
  case: (pselect (I t))=> ht.
  + rewrite (@partial_function_zero_extension_on _ _ 0%E I (parameterized_integral Leb H0) t b ht)
      (@parameterized_integral_specification _ _ _ Leb H0 t b).
    have hG z u : partial_function_graph (partial_product_horizontal_section (partial_function_total F) t) z u <->
        partial_function_graph (H0 t) z u.
      rewrite /H0; case: (pselect (A z))=> hz.
      + rewrite (@partial_function_zero_extension_on _ _ 0%E A (partial_function_total (fun z => W z t)) z u hz).
        change (F (z,t) = u <-> W z t = u).
        by rewrite /F; case: pselect=> // h; exfalso; apply: h.
      + rewrite (@partial_function_zero_extension_off _ _ 0%E A (partial_function_total (fun z => W z t)) z u hz).
        change ((if pselect (A z /\ I t) then W z t else 0%E) = u <-> u = 0%E).
        destruct (pselect (A z /\ I t)) as [h|h].
        * exfalso; exact: hz h.1.
        by simpl; split=> e; symmetry.
    split=> hb.
    * exact: (measure_integral_graph_equivalent hG hb).
    * exact: (measure_integral_graph_equivalent (fun z u => iff_sym (hG z u)) hb).
  + rewrite (@partial_function_zero_extension_off _ _ 0%E I (parameterized_integral Leb H0) t b ht).
    have hZ : is_measure_integral Leb (partial_product_horizontal_section (partial_function_total F) t) 0%E.
      apply: (measure_integral_graph_equivalent _ (measure_extended_zero_integral hLeb))=> z u.
      change (0%E = u <-> F (z,t) = u).
      by rewrite /F; case: pselect=> // -[].
    split; first by move=> hb; exact: measure_integral_unique hb hZ.
    by move=> ->.
Qed.
End SliceHolderMovingBallFubini.
