(** OpenAI (2026), Lemma 4.1. Integrate the heat equation
    over a finite interval of scales. The Laplacian of the
    potential contains a term at each endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Heat.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).
Local Notation P := (@aer_contact_potential R X).
Local Notation I := (@aer_contact_integral R).

(** Source for [aer_contact_heat]: blueprint ct:new-periodised.
    Below the bottom scale a the kernel may be extended
    continuously, preserving its two spatial derivatives. *)
Record aer_contact_heat (a : R) (k : X * line -> line)
    (p q : 'I_n -> X * line -> line) : Prop := {
  (** Source for [aer_contact_heat_continuous]: ct:new-periodised. *)
  aer_contact_heat_continuous : continuous k;
  (** Source for [aer_contact_heat_first]: ct:new-periodised. *)
  aer_contact_heat_first : forall i, continuous (p i);
  (** Source for [aer_contact_heat_second]: ct:new-periodised. *)
  aer_contact_heat_second : forall i, continuous (q i);
  (** Source for [aer_contact_heat_dx]: ct:new-periodised. *)
  aer_contact_heat_dx : forall i x s t,
    der (fun h => k (x + h *: e i,s)) t (p i (x + t *: e i,s));
  (** Source for [aer_contact_heat_dxx]: ct:new-periodised. *)
  aer_contact_heat_dxx : forall i x s t,
    der (fun h => p i (x + h *: e i,s)) t (q i (x + t *: e i,s));
  (** Source for [aer_contact_heat_dt]: ct:new-periodised. *)
  aer_contact_heat_dt : forall x (s : R), a <= s ->
    der (fun t => k (x,t)) s (s * \sum_i q i (x,s))
}.

(** Source for [aer_contact_pair]: blueprint ct:contact.
    Compose a function on a product with its two arguments. *)
Lemma aer_contact_pair (U V W Z : topologicalType)
    (f : U * V -> W) (u : Z -> U) (v : Z -> V) :
    continuous f -> continuous u -> continuous v ->
    continuous (fun z => f (u z,v z)).
Proof.
move=> cf cu cv z.
exact (@continuous_comp Z (U * V)%type W (fun y => (u y,v y)) f z
  (@topological_pair_continuous Z U V u v cu cv z) (cf _)).
Qed.

(** Source for [aer_contact_line]: blueprint ct:contact.
    Restrict the weighted integrand to a coordinate line. *)
Lemma aer_contact_line (k : X * line -> line) (x : X) (i : 'I_n) :
    continuous k ->
    continuous (fun z : line * line => (z.1 * k (x + z.2 *: e i,z.1) : line)).
Proof.
move=> ck.
have c : continuous (fun z : line * line => (x + z.2 *: e i : X)).
  move=> z; exact (@continuous_comp (line * line)%type line X snd
    (fun t => x + t *: e i) z (@second_projection_continuous line line z)
    (@euclidean_coordinate_line_continuous R n i x z.2)).
have ct := @aer_contact_pair X line line (line * line)%type k _ fst ck c
  (@first_projection_continuous line line).
move=> z; exact (@continuousM R (line * line)%type fst _
  z (@first_projection_continuous line line z) (ct z)).
Qed.

(** Source for [aer_contact_potential_space]: blueprint ct:contact.
    Differentiate under the scale integral, for either the
    first or the second spatial derivative. *)
Theorem aer_contact_potential_space (k p : X * line -> line) (i : 'I_n)
    (T s : R) (x : X) (t : R) :
    continuous k -> continuous p -> 0 <= s -> s <= T ->
    (forall y v h, der (fun u => k (y + u *: e i,v)) h (p (y + h *: e i,v))) ->
    der (fun h => P k T (x + h *: e i,s)) t (P p T (x + t *: e i,s)).
Proof.
move=> ck cp sp st diff.
have eq : (fun h => P k T (x + h *: e i,s)) =
    (fun h => I s T (fun v => v * k (x + h *: e i,v))).
  apply: funext=> h.
  exact (@aer_contact_potential_formula R X k ck T _ s sp st).
rewrite eq (@aer_contact_potential_formula R X p cp T _ s sp st).
apply: (@aer_contact_action_derivative R line _ _ _
  (@aer_contact_interval_action R s T st)
  (fun z => z.1 * k (x + z.2 *: e i,z.1))
  (fun z => z.1 * p (x + z.2 *: e i,z.1)) t 1
  (@segment_compact R s T)
  (@aer_contact_line k x i ck) (@aer_contact_line p x i cp) ltr01).
move=> v h _ _; exact (@real_curve_derivative_scale R _ h _ v (diff x v h)).
Qed.

(** Source for [aer_contact_potential_laplacian]: blueprint ct:contact.
    The integral of the scale derivative gives the top value
    minus the bottom value. *)
Theorem aer_contact_potential_laplacian a k p q (T s : R) (x : X) :
    aer_contact_heat a k p q -> 0 < s -> a <= s -> s <= T ->
    \sum_i P (q i) T (x,s) = k (x,T) - k (x,s).
Proof.
move=> heat sp as' st.
pose g (i : 'I_n) (v : line) : line := v * q i (x,v).
have cg i : continuous (g i) := @aer_contact_density_section R X
  (q i) (@aer_contact_heat_second a k p q heat i) x.
have cf : continuous (fun v : line => (\sum_i g i v : R^o)).
  apply: continuous_big; first exact: add_continuous.
  move=> i _; exact: cg.
have eq i : P (q i) T (x,s) = I s T (g i).
  exact (@aer_contact_potential_formula R X (q i)
    (@aer_contact_heat_second a k p q heat i) T x s (ltW sp) st).
under eq_bigr do rewrite eq.
rewrite -(@aer_contact_action_sum R line _ _ _
  (@aer_contact_interval_action R s T st) n g cg).
apply: (@aer_contact_primitive_value R _ (fun t => k (x,t)) s T sp st cf).
move=> v /andP[sv _]; rewrite /g -mulr_sumr.
exact (@aer_contact_heat_dt a k p q heat x v (le_trans as' sv)).
Qed.
End Heat.
