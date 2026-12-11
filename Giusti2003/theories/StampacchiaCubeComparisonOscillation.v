(** Giusti (2003), section 10.4, application of Theorem 2.14.
    Compare the cube's mean oscillation with a constant obtained
    from the enclosing patch in the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  RealNormUP NormMetric VectorDaniellHypotheses CompleteMetricUP MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence SummableRealFunctionUP
  MeasureVectorIntegralUP PartialFunctionBasic MeasurableFunctionUP RestrictedTotalLone.
From Giusti2003 Require Import CalderonZygmundCubes CalderonZygmundCellMeans PartitionOscillationRestriction
  JohnNirenbergCubes JohnNirenbergCellMeans JohnNirenbergCellOscillation
  JohnNirenbergMeanField StampacchiaCubeMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaCubeComparisonOscillation.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable root : set E.
Local Notation S := (@giusti_jn_cube R m root).
Local Notation Q := (@giusti_jn_cube_domain R m root).
Local Notation mass := (@giusti_jn_cube_mass R m root).
Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Hypotheses (hSep : is_separable_normed_space hN) (hComplete : is_complete_metric_space T).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation CellInt s f a := (is_measure_integral (measure_restrict Leb (Q s)) (real_total_integrand f) a%:E).
Local Notation cut s u := (@giusti_jn_vector_cutoff R E W (Q s) u).
Local Notation J g s := (giusti_calderon_zygmund_integral Leb g (Q s)).
Local Notation yi u := (@giusti_2_14_cube_integral R m root W N hN u).

Theorem giusti_2_14_cube_oscillation_from_comparison (u : E -> W) (s : S) (c : W) b :
  is_measure_measurable_function Leb (partial_function_total (u : E -> T)) ->
  is_measure_summable Leb (real_total_integrand (fun x => N (u x))) ->
  CellInt s (fun x => N (u x-c)) b ->
  @giusti_jn_oscillation R m root W N u (yi u) s <= 2*b.
Proof.
move=> hU hSum hb.
have [hM hMass] := @giusti_jn_cube_measure R m root s.
have hPos := @giusti_jn_cube_mass_positive R m root s.
have hY := @giusti_2_14_cube_integral_summable R m root W N hN hSep hComplete u hU hSum.
have [hYc hCenter] := @giusti_2_3_centered_child_mean R E W N hN Leb hm hSep
  (Q s) (mass s) u (yi u s) c hPos hM hMass (hY s).
pose v := cut s (fun x => u x-c).
have eCut : cut s v = v.
  apply: funext=> x; rewrite /v /giusti_jn_vector_cutoff.
  by case: pselect.
have hv : Int (fun x => N (v x)) b.
  rewrite /v (@giusti_jn_vector_cutoff_norm R E W N hN (Q s) (fun x => u x-c)).
  rewrite (@giusti_2_14_cell_scalar_cutoff R E (Q s)).
  exact: (@restricted_real_integral_cutoff_iff R E Leb hm (Q s) _ b%:E hM).1 hb.
have hVS : is_measure_summable Leb (real_total_integrand (fun x => N (v x))) by exists b.
have hVY : is_measure_vector_integral Leb (partial_function_total (cut s v : E -> T)) (yi u s-mass s*:c).
  by rewrite eCut.
have [d [hd hB]] := @giusti_2_3_cell_centered_norm R E W N hN Leb hm hSep
  (Q s) (mass s) v _ hPos hMass hM hVS hVY.
have hJI := @giusti_2_10_cutoff_integral R E Leb hm (fun x => N (v x)) hVS (Q s) hM.
have hJ : Int (fun x => N (v x)) (J (fun x => N (v x)) s).
  have eN := @giusti_jn_vector_cutoff_norm R E W N hN (Q s) v.
  rewrite eCut in eN.
  by rewrite {1}eN; exact hJI.
have eB := EFin_inj (measure_integral_unique hJ hv).
rewrite eB in hB.
have eD : (fun x => N (cut s (fun x => v x-(mass s)^-1*:(yi u s-mass s*:c)) x)) =
    (@giusti_jn_centered_length R m root W N u (yi u) s).
  apply: funext=> x.
  rewrite /giusti_jn_centered_length /giusti_jn_centered /v /giusti_jn_vector_cutoff.
  case: (pselect (Q s x))=> hx //.
  by rewrite hCenter opprB addrA subrK.
rewrite eD in hd.
have hI := @giusti_2_3_centered_integral R m root W N hN hSep u hSum (yi u) hY s.
have e := EFin_inj (measure_integral_unique hI hd).
by rewrite e.
Qed.
End StampacchiaCubeComparisonOscillation.
