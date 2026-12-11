(** Allard (1972), proof of 5.1(1), p. 445.
    Apply the signed radial test identity on a
    half-open interval. A continuous cutoff
    sequence retains the atom at the right
    endpoint of each Radon measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground CumulativeIntegrationByParts CountableOrderIntervals
  CompactSupportFunctionUP CompactSupportFunctionLattice CompactSupportUniformBound
  MeasureUP MeasureBasic MeasureFiniteClosure RadonMeasureUP RadonBorelRegularity
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP ContinuousRealIntegrandMeasurable
  CompactSupportProducts
  MeasurableZeroExtension MeasurableGraphEquivalence PartialFunctionUP PartialZeroExtension ExtendedRealOrderTopology.
From Allard Require Import AllardWeakTopology AllardRadialIntervalCutoff AllardRadialTestLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialHalfOpenIdentity.
Variables (R : realType) (I : finType).
Local Notation S := (real_line_metric R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Variables (beta : I -> set S -> \bar R) (c : I -> R).
Hypotheses (measure_beta : forall i, is_measure (beta i)) (radon_beta : forall i, is_radon_measure (beta i)).

Theorem allard_radial_half_open_signed_identity_on (r s : R) (w : S -> R) (O : set S) :
  (forall phi : S -> R, KC phi -> real_function_support phi `<=` O ->
    \sum_i c i * radon_value (beta i) phi = 0) ->
  KC w -> real_function_support w `<=` O ->
  let g := right_half_open_integrand r s w in
  (forall i, is_measure_integral (beta i) (real_total_integrand g) (radon_value (beta i) g)%:E) /\
  \sum_i c i * radon_value (beta i) g = 0.
Proof.
move=> identity compact_w support_w g.
pose chi := @allard_radial_interval_cutoff R r s.
have [compact_chi range_chi _ eventual] := @allard_radial_interval_cutoff_laws R r s.
pose f j (t : S) := w t*chi j t.
pose K := real_function_support w.
have compact_f j : KC (f j).
  split.
  - move=> t; exact: (@continuousM R S w (chi j) t (compact_w.1 t) ((compact_chi j).1 t)).
  - by apply: (@compact_support_unary_operation R S w _ compact_w.2)=> t h; rewrite /f h mul0r.
have support_f j : real_function_support (f j) `<=` O.
  apply: subset_trans _ support_w.
  have -> : f j = (fun t => chi j t*w t) by apply: funext=> t; rewrite /f mulrC.
  exact: real_product_support_right.
have [M [_ bounded]] := compact_support_uniform_bound compact_w.
have uniform_bound j t : `|f j t| <= M.
  have /andP [nn upper] := range_chi j t.
  rewrite /f normrM (ger0_norm nn).
  by apply: le_trans _ (bounded t); rewrite -[leRHS]mulr1 ler_wpM2l // normr_ge0.
have off_K j t : ~ K t -> f j t = 0.
  by move=> off; rewrite /f (real_function_zero_off_support off) mul0r.
have eventually t : exists j, forall n, (j <= n)%N -> f n t = g t.
  have [j eq] := eventual t; exists j=> n hn.
  by rewrite /f /chi (eq n hn) /g /right_half_open_integrand; case: ifP=> _; rewrite ?mulr0 ?mulr1.
pose B := [set x : S | (r < x) && (x <= s)].
have measurable_B i : measure_measurable (beta i) B.
  have same : B = [set x : S | r < x] `&` (~` [set x : S | s < x]).
    apply/seteqP; split=> x.
    - move=> /andP [lo hi]; split; first exact: lo.
      by apply/negP; rewrite -leNgt.
    - move=> [lo /negP hi]; apply/andP; split; first exact: lo.
      by rewrite leNgt.
  rewrite same.
  exact: (measure_measurable_intersection (measure_beta i)
    (radon_open_measurable (radon_beta i) (order_strict_upper_ray_open r))
    (measure_measurable_complement (radon_open_measurable (radon_beta i) (order_strict_upper_ray_open s)))).
have measurable_g i : is_measure_measurable_function (beta i) (real_total_integrand g).
  have hw := @continuous_real_integrand_measurable R S (beta i) w (measure_beta i)
    (radon_borel_regular (measure_beta i) (radon_beta i)) compact_w.1.
  have hz := @measurable_zero_extension R S (extended_real_line R) (beta i) (measure_beta i)
    0%E B (real_total_integrand w) (measurable_B i) hw.
  apply: (measurable_function_graph_equivalent _ hz)=> t a.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph /g /right_half_open_integrand /=.
  case: ifP=> inside.
  - split.
    + by move=> [[_ eq]|[bad _]]; [exact: eq | exfalso; apply: bad].
    + by move=> eq; left; split.
  - split.
    + move=> [[bad _]|[_ ->]]; last reflexivity.
      by move: bad; rewrite /B /= inside.
    + move=> <-; right; split; last reflexivity.
      by rewrite /B /= inside.
have values i := @allard_radial_eventual_test_limit R S (beta i) f g K M (measure_beta i) (radon_beta i)
  compact_w.2 compact_f (measurable_g i) uniform_bound off_K eventually.
split; first by move=> i; exact: (values i).1.
have component_limit i : (fun j => (c i*radon_value (beta i) (f j) : S)) @ \oo -->
    (c i*radon_value (beta i) g : S).
  have limit_constant : (fun _ : nat => (c i : S)) @ \oo --> (c i : S) by exact: cvg_cst.
  exact (@cvgM R nat \oo eventually_filter _ _ _ _ limit_constant (values i).2).
have limit : (fun j => (\sum_i c i*radon_value (beta i) (f j) : S)) @ \oo -->
    (\sum_i c i*radon_value (beta i) g : S).
  have sum_limit (indices : seq I) :
      (fun j => (\sum_(i <- indices) c i*radon_value (beta i) (f j) : S)) @ \oo -->
      (\sum_(i <- indices) c i*radon_value (beta i) g : S).
    elim: indices=> [|i indices tail_limit].
    - rewrite big_nil; under eq_cvg do rewrite big_nil.
      exact: cvg_cst.
    - rewrite big_cons; under eq_cvg do rewrite big_cons.
      exact (@cvgD R [the pseudoMetricNormedZmodType R of R^o] nat \oo eventually_filter _ _ _ _
        (component_limit i) tail_limit).
  rewrite -big_enum; under eq_cvg do rewrite -big_enum.
  exact: sum_limit (enum I).
have zero_limit : (fun j => (\sum_i c i*radon_value (beta i) (f j) : S)) @ \oo --> (0 : S).
  have -> : (fun j => (\sum_i c i*radon_value (beta i) (f j) : S)) = (fun _ : nat => (0 : S)).
    by apply: funext=> j; exact: identity (f j) (compact_f j) (support_f j).
  exact: cvg_cst.
exact: (@cvg_unique S (@metric_hausdorff R S) _ _ _ _ limit zero_limit).
Qed.

Theorem allard_radial_half_open_signed_identity (r s : R) (w : S -> R) :
  (forall phi : S -> R, KC phi -> \sum_i c i * radon_value (beta i) phi = 0) ->
  KC w ->
  let g := right_half_open_integrand r s w in
  (forall i, is_measure_integral (beta i) (real_total_integrand g) (radon_value (beta i) g)%:E) /\
  \sum_i c i * radon_value (beta i) g = 0.
Proof.
move=> identity compact_w.
apply: (@allard_radial_half_open_signed_identity_on r s w setT _ compact_w (subsetT _)).
by move=> phi compact_phi _; exact: identity.
Qed.

End RadialHalfOpenIdentity.
