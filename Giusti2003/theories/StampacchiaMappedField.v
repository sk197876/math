(** Giusti (2003), section 10.4, application of Theorem 2.14.
    Pull a measurable field back to the partition domain and
    extend it by zero. The change of coordinates preserves
    almost-everywhere identities and bounds the power moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  RealNormUP NormMetric VectorDaniellHypotheses SeparableTargetNormedMeasurability
  LipschitzUP MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableTotalBasic MeasurableNormedFunctionUP RestrictedFunctionMeasurability
  PartialFunctionBasic PartialFunctionPreimages PartialZeroExtension SummableRealFunctionUP
  RestrictedTotalLone TotalScalarCutoff RealPower.
From Giusti2003 Require Import JohnNirenbergCellMeans.
From Giusti2003 Require Import StampacchiaLipschitzMeasure StampacchiaMappedCellMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaMappedField.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variables (F G : E -> E) (L K : R).
Hypotheses (hFG : cancel F G) (hGF : cancel G F)
  (hF : is_metric_lipschitz_bound setT F L) (hG : is_metric_lipschitz_bound setT G K)
  (hK : 0 < K).
Variables C D : set E.
Hypotheses (hC : measure_measurable Leb C) (hD : measure_measurable Leb D)
  (hMap : forall x, C x -> D (F x)).
Local Notation mu W := (measure_restrict Leb W).

Lemma giusti_10_63_cell_pullback_ae (P : set E) :
  measure_almost_everywhere (mu D) P ->
  measure_almost_everywhere Leb [set x : E | C x -> P (F x)].
Proof.
move=> hP.
have hNull : Leb (D `&` (~` P)) = 0%E := hP.
have hBound := @giusti_10_63_lipschitz_preimage_measure_bound R m F G K hFG hGF hG (D `&` (~` P)).
rewrite hNull mule0 in hBound.
have hZero : Leb (F @^-1` (D `&` (~` P))) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  exact hBound.
apply: (@measure_null_subset R E Leb hm _ _ _ hZero)=> x hx.
have hCx : C x.
  case: (pselect (C x))=> // hn.
  exact (False_rect _ (hx (fun hc => False_rect _ (hn hc)))).
have hN : ~ P (F x) := fun hxP => hx (fun _ => hxP).
change (D (F x) /\ ~ P (F x)).
split; first exact (@hMap x hCx).
exact hN.
Qed.

Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Local Notation M nu f := (is_measure_measurable_function nu (partial_function_total (f : E -> T))).
Local Notation I nu f b := (is_measure_integral nu (real_total_integrand f) b%:E).
Local Notation cut S f := (@giusti_jn_vector_cutoff R E W S f).
Local Notation pull v := (cut C (fun x => v (F x))).

Local Lemma mapped_total_field_measurable (v : E -> W) :
  M Leb v -> M Leb (fun x => v (F x)).
Proof.
move=> hv; constructor.
- by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
move=> B hB.
rewrite partial_function_total_preimage.
have e : (fun x : E => (v (F x) : T)) @^-1` B = F @^-1` (v @^-1` B) by [].
rewrite e.
apply: (@giusti_10_63_lipschitz_preimage_measurable R m F G L K hFG hGF hF hG).
by rewrite -partial_function_total_preimage; exact: (measurable_function_open_preimage hv hB).
Qed.

Theorem giusti_10_63_mapped_field_measurable (v : E -> W) :
  M (mu D) v -> M Leb (pull v).
Proof.
move=> hv.
have h0 := @restricted_measurable_zero_extension R E T Leb hm 0 D (partial_function_total (v : E -> T)) hD hv.
have hV : M Leb (cut D v).
  apply: (@measurable_function_graph_equivalent R E T Leb _ _ _ h0)=> x y.
  rewrite partial_function_zero_extension_graph.
  change ((D x /\ v x=y) \/ (~ D x /\ y=0) <->
    (if pselect (D x) then v x else 0)=y).
  case: (pselect (D x))=> hx.
  - by split=> [[[ _ hy]|[hn _]]|hy]; [exact hy | contradiction | left].
  split.
  + by move=> [[hn _]|[_ ->]]; [contradiction |].
  by move=> <-; right.
have hF0 := mapped_total_field_measurable hV.
have h := @giusti_jn_vector_cutoff_measurable R E W N hN Leb hm C (fun x => cut D v (F x)) hC hF0.
have e : cut C (fun x => cut D v (F x))=pull v.
  apply: funext=> x; rewrite /giusti_jn_vector_cutoff.
  case: (pselect (C x))=> hx //.
  have hxD := @hMap x hx.
  by case: pselect.
by rewrite e in h.
Qed.

Theorem giusti_10_63_mapped_field_power_moment (v : E -> W) p b :
  0 < p -> I (mu D) (fun x => real_power (N (v x)) p) b ->
  exists a, I Leb (fun x => real_power (N (pull v x)) p) a /\ 0 <= a <= K^+m*b.
Proof.
move=> hp hb.
have [a [ha hA]] := @giusti_10_63_bilipschitz_cell_moment R m F G L K hFG hGF hF hG hK C D
  (fun x => real_power (N (v x)) p) b hD hMap (fun x => real_power_nonnegative _ _) hb.
have e : (fun x => real_power (N (pull v x)) p) =
    total_scalar_cutoff C (fun x => real_power (N (v (F x))) p).
  apply: funext=> x.
  rewrite /giusti_jn_vector_cutoff.
  case: (pselect (C x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // (real_seminorm_zero hN.1) real_power_zero_base ?gt_eqF.
exists a; split; last exact hA.
rewrite e.
exact: (@restricted_real_integral_cutoff_iff R E Leb hm C _ a%:E hC).1 ha.
Qed.
End StampacchiaMappedField.
