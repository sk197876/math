(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 2.3.2(4)–(5), pp. 73–74,
    and 4.1.30, p. 388: pair a
    measurable density with a measurable finite-dimensional
    orientation. Countable bases and the already proved
    bilinear continuity law suffice. No measurable choice
    of a differential is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import TensorUP RealNormUP NormMetric InnerProductUP InnerNorm
  InnerNormInequalities InnerMetric HilbertFormCompactness HomeomorphismUP
  InnerOwnNormTopology InnerSpaceCountableBase LinearBasis TopologicalProductMaps
  NormBoundedBilinearUP BoundedBilinearContinuity ScalarNormExtendedEmbedding RealMetricBackground
  BorelFunctionUP BorelFunctionBasic PartialFunctionUP PartialFunctionBasic
  PartialFunctionPair PartialFunctionPostcomposition MeasureUP MeasurableFunctionUP
  MeasurablePostcomposition MeasurableGraphEquivalence CountableBaseMeasurablePair.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [inner_pairing_joint_continuous]: the inner
    product of 1.7.1, pp. 27–28,
    is jointly continuous by its original Cauchy
    bound, as used for the measurable chart
    coefficient in 4.1.30, p. 388. *)
Theorem inner_pairing_joint_continuous (R:realType) (V:lmodType R)
    (B:V->V->R) (hB:is_inner_product B):
  continuous (fun p:inner_metric_space hB*inner_metric_space hB=>
    (B p.1 p.2:real_line_metric R)).
Proof.
pose M:=inner_metric_space hB.
pose N:=inner_norm hB.
pose hN:=inner_norm_real_norm hB.
have hBound : @norm_bounded_bilinear R V V R^o N N (fun c : R^o => `|c|%R) B.
  split;first exact:inner_bilinear hB.
  exists 1%R;split;first exact:ler01.
  move=>x y;rewrite mul1r;exact:inner_cauchy hB x y.
have hFirst:continuous (fun p:M*M=>(p.1:real_norm_metric_space hN)).
  move=> p; exact (@continuous_comp (M*M)%type M (real_norm_metric_space hN)
    (@fst M M) (fun x : M => (x : real_norm_metric_space hN)) p
    (@first_projection_continuous M M p)
    (@homeomorphism_continuous _ _ _ _ (inner_own_norm_homeomorphism hB) p.1)).
have hSecond:continuous (fun p:M*M=>(p.2:real_norm_metric_space hN)).
  move=> p; exact (@continuous_comp (M*M)%type M (real_norm_metric_space hN)
    (@snd M M) (fun x : M => (x : real_norm_metric_space hN)) p
    (@second_projection_continuous M M p)
    (@homeomorphism_continuous _ _ _ _ (inner_own_norm_homeomorphism hB) p.2)).
have hPair:=@bounded_bilinear_continuous_factors R V V R^o N N
  (fun c:R=>`|c|) hN hN (scalar_absolute_value_norm R) B hBound
  [the topologicalType of (M * M)%type] (fun p=>p.1) (fun p=>p.2) hFirst hSecond.
move=> p; exact (@continuous_comp (M*M)%type
  (real_norm_metric_space (scalar_absolute_value_norm R)) (real_line_metric R)
  (fun p : M*M => B p.1 p.2) (fun x => x) p (hPair p)
  (@scalar_norm_real_identity_continuous R (B p.1 p.2))).
Qed.

(** Source for [finite_inner_pairing_measurable]: the scalar
    coefficient in the reduction of 4.1.30,
    p. 388, is measurable for an arbitrary
    measured source. Partial factor domains are retained
    until their common pairing graph is formed. *)
Theorem finite_inner_pairing_measurable (R:realType) (X:choiceType)
    (V:lmodType R) (B:V->V->R) (hB:is_inner_product B)
    q (e:'I_q->V) (he:is_basis e)
    (mu:set X->\bar R) (hMu:is_measure mu)
    (f g:partial_function X (inner_metric_space hB)):
  is_measure_measurable_function mu f->
  is_measure_measurable_function mu g->
  is_measure_measurable_function mu
    (partial_function_postcompose (partial_function_pair f g)
      (fun p=>(B p.1 p.2:real_line_metric R))).
Proof.
move=>hF hG.
have[O hO]:=@inner_space_countable_open_base R V B hB q e he.
have hPair:=countable_base_measurable_pair hMu hO hO hF hG.
pose P := [the topologicalType of (inner_metric_space hB * inner_metric_space hB)%type].
pose k := fun p : P => (B p.1 p.2 : real_line_metric R).
have hK : is_borel_function k :=
  @continuous_borel_function P (real_line_metric R) k (@inner_pairing_joint_continuous R V B hB).
exact (@measurable_function_borel_postcomposition R X P (real_line_metric R)
  mu hMu (partial_function_pair f g) k hPair hK).
Qed.

(** Source for [finite_inner_total_pairing_measurable]: the total
    representative form of the preceding original measurable
    pairing law, 2.3.2(4)–(5), pp. 73–74,
    used in 4.1.30, p. 388. *)
Theorem finite_inner_total_pairing_measurable (R:realType) (X:choiceType)
    (V:lmodType R) (B:V->V->R) (hB:is_inner_product B)
    q (e:'I_q->V) (he:is_basis e)
    (mu:set X->\bar R) (hMu:is_measure mu) (f g:X->V):
  is_measure_measurable_function mu
    (partial_function_total (fun x=>(f x:inner_metric_space hB)))->
  is_measure_measurable_function mu
    (partial_function_total (fun x=>(g x:inner_metric_space hB)))->
  is_measure_measurable_function mu
    (partial_function_total (fun x=>(B (f x) (g x):real_line_metric R))).
Proof.
move=>hF hG.
have hPair:=@finite_inner_pairing_measurable R X V B hB q e he mu hMu
  (partial_function_total (fun x=>(f x:inner_metric_space hB)))
  (partial_function_total (fun x=>(g x:inner_metric_space hB))) hF hG.
apply:(measurable_function_graph_equivalent _ hPair)=>x z.
split.
- move=>[[v w] [[hV hW] hZ]].
  change (f x=v) in hV;change (g x=w) in hW.
  change (B (f x) (g x) = z); change (B v w = z) in hZ.
  by rewrite hV hW.
- move=> hZ; exists (f x,g x); split; last exact hZ.
  by split.
Qed.
