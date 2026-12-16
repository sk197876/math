(** Kolasiński, Lemma 9.19, equation (THXg-v).
    Apply Menne (2012), 2.3 to the very sheets chosen for the
    good base. Their full differentials agree with their
    approximate differentials at the simultaneous density points. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  HilbertFormCompactness Hom NormDifferentialUP LipschitzUP OrdinaryDifferentialOnDensityDomain
  ApproximateDifferentialUniqueness EuclideanApproximateContext DensityMeasurableSets
  CenteredBallRelations MeasureSetDensity PartialFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import MultiplePointAverage MultiplePointAverageDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreGradient.
Variables (R : realType) (n k Q : nat) (J : countType).
Local Notation m := n.+1.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E k)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of X m]).
Local Notation M := (menne_multiple_point_space (X k) Q).
Variables (G : set (X m)) (B A : J -> set (X m)) (u : J -> X m -> X k) (Du : J -> X m -> H).
Variables (f : X m -> M) (g : X m -> X k) (Dg : X m -> H).
Local Notation q := (Q%:R : R).

Theorem mk2_9_19_good_base_gradient :
  (0 < Q)%N -> measure_measurable mu G -> (forall j, measure_measurable mu (B j)) ->
  (forall j, is_metric_lipschitz setT (u j)) ->
  (forall x y, G x -> @counting_measure R J [set j | B j x /\ u j x=y] =
    (menne_multiplicity (f x) y)%:R%:E) ->
  (forall j, A j `<=` B j /\ mu (B j `\` A j)=0%E) ->
  (forall j x, A j x -> has_norm_differential (N m) (N k) setT (u j) x (Du j x)) ->
  (forall x, G x -> g x=menne_multiple_point_average (f x)) ->
  measure_almost_everywhere_on mu G [set x | has_norm_differential (N m) (N k) setT g x (Dg x)] ->
  measure_almost_everywhere_on mu G [set x |
    exists e : 'I_Q -> J, injective e /\ [set i | A i x]=e @` setT /\ Dg x=q^-1 *: (\sum_i Du (e i) x)].
Proof.
move=> Q0 measured_G measured_B lips counts domains full_Du agrees Dg_actual.
have measure_mu := euclidean_lebesgue_is_measure R m.
have lips_B j : is_metric_lipschitz (B j) (u j).
  have [L [L0 [L_nonnegative L_lip]]] := lips j.
  exists L; split=> //; split=> //.
  by move=> x y _ _; exact: L_lip x y I I.
have average := @menne_2_3_differential_of_average R n k Q J G f g B u Dg
  Q0 measured_G measured_B lips_B (fun x Gx y => counts x y Gx) agrees Dg_actual.
pose allowed j := [set x : X m | B j x -> A j x].
have allowed_ae j : measure_almost_everywhere mu (allowed j).
  apply: (@measure_null_subset R (X m) mu measure_mu _ (B j `\` A j) _ (domains j).2)=> x off.
  split.
  - apply: contrapT=> not_B; apply: off=> Bx; exfalso; exact: not_B Bx.
  by move=> Ax; apply: off=> _.
have all_allowed : measure_almost_everywhere mu (\bigcap_j allowed j).
  by apply: (measure_almost_everywhere_countable measure_mu (countableP _))=> j _.
pose density j := (density_complement_zero_points_conclusions (B j) (euclidean_approximate_context R m)).2.2.2.1 (measured_B j).
have all_density : measure_almost_everywhere mu (\bigcap_j [set x : X m | B j x ->
    partial_function_graph (measure_set_density mu V (~` B j)) x 0%E]).
  apply: (measure_almost_everywhere_countable measure_mu (countableP _))=> j _.
  exact: (measure_almost_everywhere_on_implication _ _ _).1 (density j).
have actual := (measure_almost_everywhere_on_implication _ _ _).1 average.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono measure_mu _
  (measure_almost_everywhere_and measure_mu actual (measure_almost_everywhere_and measure_mu all_allowed all_density)))=> x
  [representation [allowed_x density_x]] Gx.
have [e [D [injective_e [active_B [approximate average_D]]]]] := representation Gx.
have same : [set i | A i x]=[set i | B i x].
  apply/seteqP; split=> i; first exact: (domains i).1 x.
  exact: allowed_x i I.
have exact_D i : D i = Du (e i) x.
  have Bx : B (e i) x by change ([set j | B j x] (e i)); rewrite active_B; exists i.
  have full := full_Du (e i) x (allowed_x (e i) I Bx).
  have diff := @ordinary_differential_on_density_domain R n (E k) (N k) (hN k) (B (e i)) (u (e i)) (u (e i)) x
    (Du (e i) x) (fun _ _ => erefl _) Bx (density_x (e i) I Bx) full.
  exact: (@approximate_differential_unique R m (E k) (N k) (hN k) (B (e i)) (u (e i)) x _ _ (approximate i) diff).
exists e; split=> //; split; first by rewrite same.
by rewrite average_D; congr (_ *: _); apply: eq_bigr=> i _.
Qed.

End DecayGoodFibreGradient.
