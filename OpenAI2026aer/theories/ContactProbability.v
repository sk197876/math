(** OpenAI (2026), Lemma 4.1. Weak compactness of the
    probabilities on a compact metric space. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Probability.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation T := (@setT X).
Local Notation CC := (@compactly_supported_continuous_functions R X).
Local Notation M := (allard_weak_space R X).
Local Notation valm := (@radon_value R X).

(** Source for [aer_contact_probability]: blueprint ct:new-selfmax.
    The probabilities are Radon measures with total mass one. *)
Definition aer_contact_probability : set M :=
  [set mu | is_measure mu /\ is_radon_measure mu /\ mu T = 1%:E].

Hypothesis cx : compact T.

(** Source for [aer_contact_test]: blueprint ct:new-weak-uniform.
    On a compact space all continuous real functions are
    admissible tests for the weak topology. *)
Lemma aer_contact_test (f : X -> line) : continuous f -> CC f.
Proof.
move=> cf; split=> //.
exact: (subclosed_compact (@real_function_support_closed R X f) cx
  (@subsetT _ _)).
Qed.

(** Source for [aer_contact_mass]: blueprint ct:new-selfmax.
    Testing with one yields the total mass. *)
Lemma aer_contact_mass (mu : M) : is_measure mu -> is_radon_measure mu ->
    mu T = (valm mu (fun _ => 1))%:E.
Proof.
move=> hm hr.
have one : CC (fun _ => 1) by apply: aer_contact_test=> x; exact: cvg_cst.
have ht := radon_open_measurable hr (openT : open T).
have a := @radon_value_le_measure R X mu hm hr _ T 1 one ht
  ler01 (fun _ => lexx _) (fun _ h => False_rect _ (h I)).
have b := @radon_value_ge_measure R X mu hm hr _ T 1 one ht
  ler01 (fun _ _ => lexx _) (fun _ => ler01).
rewrite mul1e in a b; by apply/le_anti; rewrite a b.
Qed.

(** Source for [aer_contact_probability_compact]: blueprint ct:new-selfmax.
    Apply Allard (1972), 2.6(2)(a), to the cover by the whole
    space. Evaluation at the constant one is continuous. *)
Theorem aer_contact_probability_compact : compact aer_contact_probability.
Proof.
have [D [count denseD]] := compact_metric_countable_dense_set cx.
have lc := compact_space_locally_compact cx.
pose G : set (set X) := [set T].
have op U : G U -> open U by move=> ->; exact: openT.
have cover : T `<=` \bigcup_(U in G) U by move=> x _; exists T.
have cp := @allard_2_6_2_a R X D count denseD lc G (fun _ => 1)
  op cover (fun _ _ => ler01).
pose Z := [set mu : M | valm mu (fun _ => 1) = 1].
have cz : closed Z.
  have one : CC (fun _ => 1) by apply: aer_contact_test=> x; exact: cvg_cst.
  have -> : Z = (fun mu : M => valm mu (fun _ => 1)) @^-1`
      [set (1 : R)].
    by apply/seteqP; split=> x /= h; symmetry.
  apply: preimage_closed.
  - move=> mu _; exact: allard_weak_evaluation_continuous one mu.
  - apply: accessible_closed_set1; apply: hausdorff_accessible.
    exact: (@metric_hausdorff R [the metricType R of line]).
have eq : aer_contact_probability =
    [set mu : M | is_allard_radon_measure mu /\
      forall U, G U -> (mu U <= 1%:E)%E] `&` Z.
  apply/seteqP; split=> mu.
  - move=> [hm [hr mass]].
    split; first split; first exact: allard_2_6_2_federer_to_allard hm hr.
    + by move=> U ->; rewrite mass.
    + by rewrite (aer_contact_mass hm hr) in mass; case: mass.
  - move=> [[ha bound] h1].
    have [hm hr] := @allard_2_6_2_allard_to_federer R X D mu
      count denseD lc ha.
    have hv : valm mu (fun _ => 1) = 1 := h1.
    by split=> //; split=> //; rewrite (aer_contact_mass hm hr) hv.
rewrite eq; exact: compact_closedI cp cz.
Qed.

(** Source for [aer_contact_finite_probability]: blueprint ct:new-selfmax.
    A finite family of points with nonnegative weights of sum
    one represents a Radon probability. *)
Theorem aer_contact_finite_probability n (z : 'I_n -> X) (p : 'I_n -> R) :
    (forall i, 0 <= p i) -> \sum_i p i = 1 ->
    exists mu : M, aer_contact_probability mu /\
      forall f : X -> line, continuous f ->
        valm mu f = \sum_i f (z i) * p i.
Proof.
move=> pos sum1.
pose A (f : X -> R) := \sum_i f (z i) * p i.
have add f g : CC f -> CC g -> A (fun x => f x + g x) = A f + A g.
  move=> _ _; rewrite /A.
  under eq_bigr do rewrite mulrDl.
  by rewrite big_split.
have scale c f : CC f -> A (fun x => c * f x) = c * A f.
  move=> _; rewrite /A mulr_sumr; apply: eq_bigr=> i _.
  exact: esym (mulrA _ _ _).
have nonneg f : CC f -> (forall x, 0 <= f x) -> 0 <= A f.
  move=> _ h; apply: sumr_ge0=> i _; exact: mulr_ge0 (h _) (pos i).
have [mu [hm [hr repr]]] := @radon_value_representation R X A
  (@metric_hausdorff R X) (compact_space_locally_compact cx) add scale nonneg.
exists mu; split.
- split=> //; split=> //.
  have one : CC (fun _ => 1) by apply: aer_contact_test=> x; exact: cvg_cst.
  rewrite (aer_contact_mass hm hr) (repr _ one) /A.
  under eq_bigr do rewrite mul1r.
  by rewrite sum1.
- move=> f cf; exact: repr f (aer_contact_test cf).
Qed.
End Probability.
