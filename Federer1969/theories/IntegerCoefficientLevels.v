(** Federer (1969), 4.1.28, p. 386:
    decompose an integer L1 coefficient into its
    disjoint measurable integer levels. Natural codes
    only enumerate the levels; no enumeration defines
    the coefficient or its integral. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  RealNormUP NormMetric PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureFiniteClosure MeasurableFunctionUP
  MeasurableFunctionBorel TopologicalBorel VitaliNonmeasurableSet
  RectifiableChartFinitePrefixes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [integer_level_coefficient]: the signed
    integer attached to a natural code in the
    level decomposition of 4.1.28, p. 386.
    Missing codes contribute the zero coefficient. *)
Definition integer_level_coefficient (R : realType) i : R :=
  if @pickle_inv int i is Some j then j%:~R else 0.

(** Source for [integer_coefficient_level]: the actual
    coefficient level inside the original compact
    carrier, as used in 4.1.28, p. 386. *)
Definition integer_coefficient_level (R : realType) (X : Type)
    (C : set X) (a : X -> R) i : set X :=
  [set x | exists j : int, @pickle_inv int i=Some j /\ C x /\ a x=j%:~R].

(** Source for [integer_coefficient_level_value]: a point
    of the original level has exactly its
    signed integer coefficient, 4.1.28, p. 386. *)
Lemma integer_coefficient_level_value (R : realType) (X : Type)
    (C : set X) (a : X -> R) i x :
  integer_coefficient_level C a i x -> a x=integer_level_coefficient R i.
Proof.
move=> [j [hCode [_ hValue]]].
by rewrite /integer_level_coefficient hCode.
Qed.

(** Source for [integer_level_coefficient_integer]: every
    finite prefix uses genuine integer coefficients,
    including unused zero codes, 4.1.28, p. 386. *)
Lemma integer_level_coefficient_integer (R : realType) i :
  @real_integers R (integer_level_coefficient R i).
Proof.
rewrite /integer_level_coefficient; case: (@pickle_inv int i)=> [j|].
- by exists j.
- exists 0%Z; by rewrite mulr0z.
Qed.

(** Source for [integer_coefficient_levels_disjoint]: the
    original integer levels are disjoint; natural
    coding introduces no repetitions, 4.1.28, p. 386. *)
Lemma integer_coefficient_levels_disjoint (R : realType) (X : Type)
    (C : set X) (a : X -> R) i j :
  i!=j -> forall x,
  integer_coefficient_level C a i x -> integer_coefficient_level C a j x -> False.
Proof.
move=> hIJ x [k [hK [_ hAK]]] [l [hL [_ hAL]]].
have hKL : k=l := intr_inj (eq_trans (esym hAK) hAL).
have hKI : pickle k = i by have h:=@pickle_invK int i; by rewrite hK in h.
have hLJ : pickle l=j by have h:=@pickle_invK int j; by rewrite hL in h.
by move: hIJ; rewrite -hKI -hLJ hKL eqxx.
Qed.

(** Source for [integer_coefficient_level_measurable]: each
    level is the inverse image of a scalar
    singleton, intersected with the original measurable
    carrier, 4.1.28, p. 386. *)
Lemma integer_coefficient_level_measurable (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hMu : is_measure mu)
    (C : set X) (a : X -> R) :
  measure_measurable mu C ->
  is_measure_measurable_function mu
    (partial_function_total (fun x =>
      (a x : real_norm_metric_space (scalar_absolute_value_norm R)))) ->
  forall i, measure_measurable mu (integer_coefficient_level C a i).
Proof.
move=> hC hA i; case hCode: (@pickle_inv int i)=> [j|].
- have hClosed : @closed (real_norm_metric_space (scalar_absolute_value_norm R))
      [set (j%:~R : real_norm_metric_space (scalar_absolute_value_norm R))].
    apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
  have hPre := @measurable_function_borel_preimage R X
    (real_norm_metric_space (scalar_absolute_value_norm R)) mu hMu
    (partial_function_total (fun x => (a x : real_norm_metric_space (scalar_absolute_value_norm R)))) hA
    [set (j%:~R : real_norm_metric_space (scalar_absolute_value_norm R))] (closed_borel_set hClosed).
  have hSet : integer_coefficient_level C a i=C `&`
      partial_function_preimage (partial_function_total
        (fun x => (a x : real_norm_metric_space (scalar_absolute_value_norm R))))
        [set (j%:~R : real_norm_metric_space (scalar_absolute_value_norm R))].
    apply/seteqP; split=> x.
    + move=> [k [hK [hCX hAX]]].
      have hKJ : k=j by move: hK; rewrite hCode; by move=> [->].
      split; first exact: hCX.
      exists (a x); split; first reflexivity.
      by rewrite hAX hKJ.
    + move=> [hCX [v [hV hJ]]].
      change (a x=v) in hV; change (v=j%:~R) in hJ.
      exists j; split; first exact: hCode.
      split; first exact: hCX; exact: eq_trans hV hJ.
  rewrite hSet.
  apply (@measure_measurable_intersection R X mu hMu C _ hC).
  exact hPre.
- have hEmpty : integer_coefficient_level C a i=set0.
    apply/seteqP; split=> x; last by move=> [].
    by move=> [j [hJ _]]; rewrite hCode in hJ.
  rewrite hEmpty; exact: measure_measurable_empty hMu.
Qed.

(** Source for [integer_coefficient_level_coverage]: the
    increasing finite level prefixes cover every
    nonzero integer coefficient almost everywhere.
    The complement may contain arbitrary null values,
    4.1.28, p. 386. *)
Lemma integer_coefficient_level_coverage (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hMu : is_measure mu)
    (C : set X) (a : X -> R) :
  (forall x, ~C x -> a x=0) ->
  measure_almost_everywhere mu [set x | @real_integers R (a x)] ->
  measure_almost_everywhere mu [set x | a x=0 \/ exists N,
    rectifiable_chart_prefix (integer_coefficient_level C a) N x].
Proof.
move=> hOff hInteger.
apply: (measure_almost_everywhere_mono hMu _ hInteger)=> x [j hValue].
case: (eqVneq (a x) 0)=> [hZero|hNonzero]; first by left.
have hCX : C x.
  apply: contrapT=> hNot; by move: hNonzero; rewrite (@hOff x hNot) eqxx.
right; exists (pickle j).+1,(pickle j); split; first exact: ltnSn.
exists j; split; first exact: pickleK_inv.
by split.
Qed.
