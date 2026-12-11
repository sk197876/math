(** Federer (1969), 5.2.3, p. 534: the mixed energy and its
    bound for measurable functions with their original
    almost-everywhere domains. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import RealNormUP NormMetric Bilinear SymmetricForms SymmetricOperatorNorm
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair PartialFunctionSourcePostcomposition
  PartialSmoothingConvolutionUP ExtendedRealOrderTopology MeasureIntegralGraphEquivalence
  PartialAbsolutePartsGraph PartialExtendedOrderLoci MeasureUpperIntegralScale
  PartialNormProduct MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralScaleLaw
  MeasureAbsoluteSummability MeasureIntegralAbsolute MeasureIntegralComparison
  MeasureHolderNormProduct MeasureLpNorm EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_partial_energy_integrand]: the
    integrand defining B in Federer 5.2.3, p. 534. Its
    domain consists of points at which both original
    partial vector fields have values. *)
Definition elliptic_partial_energy_integrand (R : realType) (X : Type) (V : lmodType R)
    (A : X -> S_m V R^o 2) (f g : partial_function X V) :
    partial_function X (extended_real_line R) :=
  partial_function_source_postcompose (partial_function_pair f g)
    (fun x p => (elliptic_form_value (A x) p.1 p.2)%:E).

(** Source for [elliptic_partial_energy_integrand_graph]: the
    actual integrand in Federer 5.2.3, p. 534 evaluated at the
    two available field values. *)
Lemma elliptic_partial_energy_integrand_graph (R : realType) (X : Type) (V : lmodType R)
    (A : X -> S_m V R^o 2) (f g : partial_function X V) x z :
  partial_function_graph (elliptic_partial_energy_integrand A f g) x z <->
    exists u v, partial_function_graph f x u /\ partial_function_graph g x v /\
      (elliptic_form_value (A x) u v)%:E = z.
Proof.
split.
- move=> [[u v] [[hu hv] hz]]; by exists u, v.
- move=> [u [v [hu [hv hz]]]]; exists (u,v); by split; first split.
Qed.

(** Source for [elliptic_partial_energy_symmetric]: the
    symmetry of B in Federer 5.2.3, p. 534. *)
Lemma elliptic_partial_energy_symmetric (R : realType) (X : choiceType)
    (V : lmodType R) (A : X -> S_m V R^o 2)
    (mu : set X -> \bar R) (f g : partial_function X V) z :
  is_measure_integral mu (elliptic_partial_energy_integrand A f g) z ->
  is_measure_integral mu (elliptic_partial_energy_integrand A g f) z.
Proof.
move=> h.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ h)=> x y.
rewrite !elliptic_partial_energy_integrand_graph.
split=> [[u [v [hu [hv he]]]]|[u [v [hu [hv he]]]]];
  exists v, u; split=> //; split=> //;
  by rewrite (elliptic_form_symmetric_bilinear (A x)).2.
Qed.

(** Source for [elliptic_partial_energy_weight_transfer]: the
    scalar field can be moved between the slots of B, Federer
    5.2.3, p. 534, retaining their common domain. *)
Lemma elliptic_partial_energy_weight_transfer (R : realType) (X : choiceType)
    (V : lmodType R) (N : V -> R) (hN : is_real_norm N)
    (A : X -> S_m V R^o 2) (mu : set X -> \bar R) (phi : X -> R)
    (f g : partial_function X (real_norm_metric_space hN)) z :
  is_measure_integral mu
    (elliptic_partial_energy_integrand A (partial_scalar_vector_weight phi f) g) z ->
  is_measure_integral mu
    (elliptic_partial_energy_integrand A f (partial_scalar_vector_weight phi g)) z.
Proof.
move=> h.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ h)=> x y.
rewrite !elliptic_partial_energy_integrand_graph.
have hB := (elliptic_form_symmetric_bilinear (A x)).1.
split.
- move=> [q [v [[u [hu <-]] [hv he]]]].
  exists u, (phi x *: v); split=> //; split.
  + by exists v.
  + by rewrite (bilZr hB) -(bilZl hB).
- move=> [u [q [hu [[v [hv <-]] he]]]].
  exists (phi x *: u), v; split; first by exists u.
  split=> //.
  by rewrite (bilZl hB) -(bilZr hB).
Qed.

Section PartialEnergyBound.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : X -> S_m V R^o 2.
Variables f g : partial_function X (real_norm_metric_space hN).
Local Notation a := (elliptic_partial_energy_integrand A f g).
Local Notation p := (partial_norm_product N N f g).
Variable M : R.
Hypothesis hM : 0 < M.
Hypothesis hCoeff : forall x,
  (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E.
Hypotheses (hf : is_measure_measurable_function mu f)
  (hg : is_measure_measurable_function mu g)
  (ha : is_measure_measurable_function mu a).

(** Source for [elliptic_partial_energy_summable]: the first
    energy bound of Federer 5.2.3, p. 534. It applies whenever
    the product of the two pointwise lengths has a finite integral. *)
Theorem elliptic_partial_energy_summable (d : R) :
  is_measure_integral mu p d%:E ->
  exists b : R, is_measure_integral mu a b%:E /\ `|b| <= M * d.
Proof.
move=> hd.
pose majorant := partial_extended_function_scale M p.
have hScale := @measure_integral_positive_scale R X mu hm M p d%:E hM hd.
rewrite -EFinM in hScale.
have hCommon := @measure_almost_everywhere_and R X mu hm
  (partial_function_domain f) (partial_function_domain g)
  (measurable_function_domain hf) (measurable_function_domain hg).
have hDom : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value a) majorant).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hCommon).
  move=> x [[u hu] [v hv]].
  pose z := elliptic_form_value (A x) u v.
  exists (`|z|)%:E, (M * (N u * N v))%:E; split.
  - exists z%:E; split.
    + apply/elliptic_partial_energy_integrand_graph; by exists u, v.
    + by rewrite abse_EFin.
  - split.
    + exists (N u * N v)%:E; split.
      * apply/(@partial_norm_product_graph R X V V N N hN hN f g); by exists u, v.
      * by rewrite -EFinM.
    + rewrite lee_fin mulrA.
      exact: (@elliptic_form_value_bound R V N hN (A x) M (hCoeff x) u v).
have hSummable : is_measure_summable mu majorant by exists (M*d).
have [[b hb] _] := @measure_dominated_summable R X mu hm _ _ ha hSummable hDom.
have [c [hc hbc]] := @measure_integral_absolute_bound R X mu hm _ _ hb.
have hcd := @measure_integral_monotone R X mu hm _ _ _ _ hc hScale hDom.
have hbd := le_trans hbc hcd.
rewrite abse_EFin lee_fin in hbd.
by exists b.
Qed.

(** Source for [elliptic_partial_energy_l2_bound]: the second
    energy bound of Federer 5.2.3, p. 534, applies 2.4.14 to
    the two pointwise lengths. *)
Theorem elliptic_partial_energy_l2_bound (s t : R) :
  measure_lp_norm mu N 2%R f = s%:E -> measure_lp_norm mu N 2%R g = t%:E ->
  exists b : R, is_measure_integral mu a b%:E /\ `|b| <= M * s * t.
Proof.
move=> hs ht.
have hTwo : (1 <= 2 :> R) by rewrite ler1n.
have hConj : (2^-1 + 2^-1 = 1 :> R).
  transitivity ((2:R)^-1 * (1 + 1)); first by rewrite mulrDr !mulr1.
  have hOne : (1 + 1 = 2 :> R) by ring.
  by rewrite hOne mulVf // pnatr_eq0.
have [d [_ [hd hdt]]] := @measure_holder_finite_norms R X V V N N hN hN
  mu hm 2%R 2%R s t f g hTwo hTwo hConj hf hg hs ht.
have [b [hb hbd]] := elliptic_partial_energy_summable hd.
exists b; split=> //.
rewrite -mulrA; exact: le_trans hbd (ler_wpM2l (ltW hM) hdt).
Qed.
End PartialEnergyBound.
