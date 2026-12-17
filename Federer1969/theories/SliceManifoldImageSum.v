(** Federer (1969), 4.3.13, p. 452: recombine the finitely
    many localised inputs and their Hausdorff densities. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSpaces FlatCurrentsUP FlatCurrentUnion FlatCurrentUnionSpace
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic LipschitzUP
  MeasureUP MeasureIntegralUP MeasurableFunctionUP MeasurablePairs MeasurablePostcomposition
  MeasurableGraphEquivalence CountableOpenBaseUP SeparableMetricBaseSealed VectorDaniellHypotheses
  MeasurableTotalBasic BorelFunctionBasic PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP RealMetricBackground
  TotalScalarMeasurability ScalarCountableEmbedding
  VectorDaniellPairingMeasurability FiniteSignedRealIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldPushforwardSum.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N D m : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R D).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R D)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation FullZ := (fun _ : Z => True).
Local Notation hFullZ := (fun (z : Z) (_ : True) => norm_full_domain_interior NZ z).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Z.
Hypothesis hf : @is_locally_metric_lipschitz R XT ZT U f.
Local Notation C := (@current_space R h2 N U hU m).
Local Notation CZ := (@current_space R h2 D FullZ hFullZ m).
Local Notation Flat := (@is_flat_current R h2 N m U hU).
Local Notation FC := (@flat_current_union_space R h2 N m U hU).
Local Notation inc := (@flat_current_union_inclusion R h2 N m U hU).
Local Notation hFlat q := (@flat_current_union_inclusion_member R h2 N m U hU q).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 N D m U FullZ
  hU hFullZ f (fun _ _ => Logic.I) hf).

(** Source for [slice_manifold_pushforward_sum]: linearity of the
    original pushforward for Federer 4.3.13, p. 451, from 4.1.14,
    p. 371, on the full compact flat space from 4.1.12, p. 368. *)
Theorem slice_manifold_pushforward_sum (I : finType) (S : I -> C) (hS : forall i, Flat (S i))
    (T : C) (hT : Flat T) : T = \sum_i S i -> Push T hT = \sum_i Push (S i) (hS i).
Proof.
move=> hSum.
pose P q := Push (inc q) (hFlat q).
have hLinear : linear P.
  move=> a q t.
  pose hCombination := @flat_current_linear_combination R h2 N m U hU a (inc q) (inc t)
    (hFlat q) (hFlat t).
  rewrite /P (@current_flat_lipschitz_pushforward_congruence R h2 N D m U FullZ hU hFullZ
    f _ hf (inc (a*:q+t)) (a*:inc q+inc t) (hFlat (a*:q+t)) hCombination (linearP inc _ _ _)).
  exact: (@current_flat_lipschitz_pushforward_linear R h2 N D m U FullZ hU hFullZ
    f _ hf a (inc q) (inc t) (hFlat q) (hFlat t)).
pose L := @HomMap R FC CZ P (introT (asboolP _) hLinear).
have hRep i : exists q : FC, inc q = S i.
  exact: (@flat_current_union_inclusion_full R h2 N m U hU (S i) (hS i)).
have [q hq] := choice hRep.
have hSource : inc (\sum_i q i) = T by rewrite linear_sum hSum; apply: eq_bigr=> i _; exact: hq i.
have hSourceImage : L (\sum_i q i) = Push T hT.
  exact: (@current_flat_lipschitz_pushforward_congruence R h2 N D m U FullZ hU hFullZ
    f _ hf _ T _ hT hSource).
rewrite -hSourceImage linear_sum; apply: eq_bigr=> i _.
exact: (@current_flat_lipschitz_pushforward_congruence R h2 N D m U FullZ hU hFullZ
  f _ hf _ (S i) _ (hS i) (hq i)).
Qed.
End SliceManifoldPushforwardSum.

Section SliceManifoldSummableFieldSum.
Variable R : realType.
Variables X : choiceType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation VM := (real_norm_metric_space hN).
Hypothesis hSep : is_separable_normed_space hN.
Variable I : finType.
Variable w : I -> X -> V.

(** Source for [slice_manifold_summable_field_sum]: the finite sum of
    vector densities in Federer 4.3.13, p. 451, is measurable and
    has summable mass, using 2.3.8, p. 79, and 2.4.4, p. 82. *)
Theorem slice_manifold_summable_field_sum :
  (forall i, is_measure_measurable_function mu (partial_function_total (fun x => (w i x : VM)))) ->
  (forall i, is_measure_summable mu (real_total_integrand (fun x => N (w i x)))) ->
  is_measure_measurable_function mu (partial_function_total (fun x => (\sum_i w i x : VM))) /\
  is_measure_summable mu (real_total_integrand (fun x => N (\sum_i w i x))).
Proof.
move=> hWM hWS.
have [D [hD hDense]] := hSep.
pose U := @SeparableMetricBase.value R VM D hD hDense.
have hU := @SeparableMetricBase.laws R VM D hD hDense.
have hAdd (u v : X -> VM) : is_measure_measurable_function mu (partial_function_total u) ->
    is_measure_measurable_function mu (partial_function_total v) ->
    is_measure_measurable_function mu (partial_function_total (fun x => (u x + v x : VM))).
  move=> hu hv.
  have hPair := @measurable_partial_function_pair R X VM VM nat nat mu hm
    (partial_function_total u) (partial_function_total v) U U
    (countable_base_open hU) (countable_base_refines hU)
    (countable_base_open hU) (countable_base_refines hU) hu hv.
  have hM := @measurable_function_borel_postcomposition R X [the topologicalType of (VM * VM)%type]
    VM mu hm _ (fun p : VM * VM => (p.1+p.2 : VM)) hPair
    (continuous_borel_function (@real_norm_metric_add_continuous R V N hN)).
  apply: (measurable_function_graph_equivalent _ hM)=> x y; split.
  - by move=> [[a b] [[<- <-] hab]].
  - by move=> hy; exists (u x,v x); split=> //; split.
have hFinite (s : seq I) : is_measure_measurable_function mu
    (partial_function_total (fun x => (\sum_(i <- s) w i x : VM))).
  elim: s=> [|i s hTail].
  - have hEq : (fun x => (\sum_(i <- [::]) w i x : VM)) = (fun _ : X => (0 : VM)).
      by apply: funext=> x; rewrite big_nil.
    rewrite hEq; exact: (@measurable_total_constant R X VM mu hm 0).
  - have hEq : (fun x => (\sum_(j <- i :: s) w j x : VM)) =
        (fun x => (w i x + \sum_(j <- s) w j x : VM)).
      by apply: funext=> x; rewrite big_cons.
    rewrite hEq; exact: (@hAdd (fun x => (w i x : VM)) (fun x => (\sum_(j <- s) w j x : VM)) (hWM i) hTail).
have hTotal := hFinite (index_enum I).
split; first exact: hTotal.
have hNorm := @measurable_total_borel_postcomposition R X VM (real_line_metric R) mu hm
  (fun x => (\sum_i w i x : VM)) (fun v => (N v : real_line_metric R)) hTotal
  (continuous_borel_function (@real_norm_metric_norm_continuous R V N hN)).
have hNM := @scalar_real_integrand_measurable R X mu hm (fun x => N (\sum_i w i x))
  (real_total_scalar_measurable hm hNorm).
have [b hb] := choice hWS.
have hSum := @finite_signed_real_sum_integral R X I mu hm (index_enum I)
  (fun i x => N (w i x)) b (fun i _ => hb i).
have hBound x : `|N (\sum_i w i x)| <= \sum_i N (w i x).
  rewrite (ger0_norm (real_seminorm_nonnegative hN.1 (\sum_i w i x))).
  apply: (big_ind2 (fun (v : V) (b : R) => N v <= b)).
  - by rewrite (real_seminorm_zero hN.1).
  - move=> v a u c hv hu; exact: (le_trans (real_seminorm_triangle hN.1 v u) (lerD hv hu)).
  - by move=> i _.
have [a [ha _]] := @real_total_dominated_integral R X mu hm (fun x => N (\sum_i w i x))
  (fun x => \sum_i N (w i x)) (\sum_i b i) hNM hSum hBound.
by exists a.
Qed.
End SliceManifoldSummableFieldSum.
