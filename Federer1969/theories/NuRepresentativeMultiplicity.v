(** Federer (1969), 4.2.26, p. 430. Measurable changes of the
    integer multiplicity of a rectifiable current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealMetricBackground BorelFunctionUP
  BorelFunctionBasic TopologicalBorel BorelDisjointFunctionGluing
  MeasureUP PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  NormMetric NormMetricContinuity
  RealNormUP VectorDaniellHypotheses MeasurableScalarVectorProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuRepresentativeMultiplicity.
Variable R : realType.
Variable a : nat -> int.

(** Source for [nu_multiplicity_factor]: the scalar by which a
    multiplicity q is multiplied in the reduction on p. 430. *)
Definition nu_multiplicity_factor (r : R) : R :=
  if pselect (exists q : nat, r = q%:R) is left h then
    let q := projT1 (cid h) in (a q)%:~R / q%:R
  else 0.

(** Source for [nu_multiplicity_factor_nat]: the value in the integer
    coefficient case of Federer 4.2.26, p. 430. *)
Lemma nu_multiplicity_factor_nat q :
  nu_multiplicity_factor q%:R = (a q)%:~R / q%:R.
Proof.
rewrite /nu_multiplicity_factor.
case: pselect => [h|h]; last by exfalso; apply: h; exists q.
have e : q = projT1 (cid h).
  apply/eqP; rewrite -(@eqr_nat R).
  by apply/eqP; exact: (projT2 (cid h)).
by rewrite -e.
Qed.

(** Source for [nu_multiplicity_factor_off]: the multiplier vanishes
    outside the integer norm levels used in Federer 4.2.26, p. 430. *)
Lemma nu_multiplicity_factor_off r :
  (forall q : nat, r <> q%:R) -> nu_multiplicity_factor r = 0.
Proof.
move=> h; rewrite /nu_multiplicity_factor.
case: pselect => [[q hq]|_]; last reflexivity.
exact: False_rect _ (h q hq).
Qed.

(** Source for [nu_multiplicity_factor_borel]: the countable
    multiplicity reduction of Federer 4.2.26, p. 430 is measurable. *)
Lemma nu_multiplicity_factor_borel :
  is_borel_function
    (nu_multiplicity_factor : real_line_metric R -> real_line_metric R).
Proof.
pose L := real_line_metric R.
pose B (q : nat) : set L := [set q%:R].
pose f (q : nat) (_ : L) : L := (a q)%:~R / q%:R.
have hCount : countable (@setT nat) := countableP _.
apply: (@borel_disjoint_function_gluing R L
  [the choiceType of (nat : Type)] setT B f nu_multiplicity_factor hCount).
- move=> q _; apply: closed_borel_set; apply: accessible_closed_set1.
  apply: hausdorff_accessible; exact: metric_hausdorff.
- move=> q _; apply: continuous_borel_function; exact: cst_continuous.
split.
- move=> q x _ hx; change (x = (q%:R : R)) in hx.
  by rewrite hx nu_multiplicity_factor_nat.
move=> x hx; apply: nu_multiplicity_factor_off => q hq.
apply: hx; exists q; first exact I.
exact hq.
Qed.

Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.

(** Source for [nu_multiplicity_vector]: the original orientation
    vector with its integer multiplicity replaced on p. 430. *)
Definition nu_multiplicity_vector (v : V) : V :=
  nu_multiplicity_factor (N v) *: v.

(** Source for [nu_multiplicity_vector_weight]: the absolute reduced
    integer coefficient is the new mass norm, Federer 4.2.26, p. 430. *)
Lemma nu_multiplicity_vector_weight (v : V) q :
  (0 < q)%N -> N v = q%:R ->
  N (nu_multiplicity_vector v) = `|((a q)%:~R : R)|.
Proof.
move=> hq hNorm; rewrite /nu_multiplicity_vector.
rewrite (real_seminorm_scale hN.1) hNorm nu_multiplicity_factor_nat.
have hq0 : (0 : R) < q%:R by rewrite ltr0n.
have hqN := lt0r_neq0 hq0.
rewrite normrM normrV ?unitfE //.
by rewrite (ger0_norm (ltW hq0)) divfK.
Qed.

(** Source for [nu_multiplicity_vector_zero]: no mass is added at
    a zero or noninteger norm level, Federer 4.2.26, p. 430. *)
Lemma nu_multiplicity_vector_zero (v : V) :
  (forall q, (0 < q)%N -> N v <> q%:R) -> nu_multiplicity_vector v = 0.
Proof.
move=> h; rewrite /nu_multiplicity_vector.
have [hv|hv] := pselect (N v = 0).
- by rewrite hv (nu_multiplicity_factor_nat 0%N) invr0 mulr0 scale0r.
rewrite nu_multiplicity_factor_off ?scale0r //.
by case=> [|q]; [exact hv|exact: (h q.+1 (ltn0Sn q))].
Qed.

(** Source for [nu_multiplicity_vector_bound]: a linear bound on the
    new coefficient bounds the new mass norm, Federer 4.2.26, p. 430. *)
Lemma nu_multiplicity_vector_bound (v : V) C :
  0 <= C -> (forall q, `|((a q)%:~R : R)| <= C * q%:R) ->
  N (nu_multiplicity_vector v) <= C * N v.
Proof.
move=> hC hA.
have [h|h] := pselect (exists q, (0 < q)%N /\ N v = q%:R).
- have [q [hq hNorm]] := h.
  by rewrite (@nu_multiplicity_vector_weight v q hq hNorm) hNorm.
rewrite nu_multiplicity_vector_zero.
- rewrite (real_seminorm_zero hN.1).
  exact: mulr_ge0 hC (real_seminorm_nonnegative hN.1 v).
by move=> q hq hNorm; apply: h; exists q.
Qed.

(** Source for [nu_multiplicity_vector_measurable]: changing the
    integer coefficient in Federer 4.2.26, p. 430 preserves
    measurability of the rectifiable vector field. *)
Lemma nu_multiplicity_vector_measurable (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (g : X -> real_norm_metric_space hN) :
  is_separable_normed_space hN ->
  is_measure_measurable_function mu (partial_function_total g) ->
  is_measure_measurable_function mu
    (partial_function_total
      (fun x => (nu_multiplicity_vector (g x) : real_norm_metric_space hN))).
Proof.
move=> hSep hg.
pose F (v : real_norm_metric_space hN) : real_line_metric R :=
  nu_multiplicity_factor (N v).
have hBorel : @is_borel_function (real_norm_metric_space hN)
    (real_line_metric R) F.
  exact (@borel_function_composition (real_norm_metric_space hN)
    (real_line_metric R) (real_line_metric R)
    (fun v => (N v : real_line_metric R)) nu_multiplicity_factor
    (continuous_borel_function (@real_norm_metric_norm_continuous R V N hN))
    nu_multiplicity_factor_borel).
have hF := @measurable_total_borel_postcomposition R X
  (real_norm_metric_space hN) (real_line_metric R) mu hm g F hg hBorel.
exact: (@measurable_scalar_vector_product R X V N hN mu hm
  (fun x => F (g x)) g hSep hF hg).
Qed.
End NuRepresentativeMultiplicity.
