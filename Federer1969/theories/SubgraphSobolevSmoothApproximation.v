(** Federer (1969), 4.5.9, p. 488 and (30)(VI), p. 485.
    The regularised scalar densities converge in L1 on every
    compact subset of the base. This file treats the function
    approximation in (VI). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormRegularity LipschitzUP
  NormLocalLipschitzScalarProduct MetricLocalLipschitzContinuity RealMetricBackground
  ScalarSignBorel InnerNorm GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerMetric CurrentSpaces EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner EuclideanRadonNormPresentation RadonBorelRegularity
  ContinuousRealIntegrandMeasurable MeasureUP MeasureBasic MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP MeasureSubsetIntegral
  RealSubsetIntegralGraph TopologicalBorel NormalTopCoefficient NormalTopSlab
  NormalTopSlabForm SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphSmoothingFunction SubgraphSmoothingSequence SubgraphSmoothingVolumeLimit
  SubgraphDifferenceFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hZ := (@euclidean_inner_productP R n).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation ZZ := (inner_metric_space hZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation LebX := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation G := (@subgraph_current_region R n).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation res := (@subgraph_current_restriction R h2 n).

(** Source for [subgraph_sobolev_smoothing_sequence]: the smooth
    scalar regularisations of the actual top current on p. 488,
    with all orders of differentiability retained for (30)(VI). *)
Local Lemma subgraph_sobolev_smoothing_sequence (T : C) (f : Z -> R) :
  res T f -> exists u : nat -> Z -> R, forall i,
  [ /\ norm_class_all_orders hNZ hNA setT (u i), res (smooth T (e i)) (u i) &
    is_measure_measurable_function Leb (real_total_integrand (u i)) ].
Proof.
move=> hRes.
have hU i := @subgraph_smoothing_function_exists R h2 n T f (e i)
  (@subgraph_smoothing_scale_positive R i) hRes.
exists (fun i => proj1_sig (cid (hU i))) => i.
have [hSmooth hTest _] := proj2_sig (cid (hU i)).
pose ui := proj1_sig (cid (hU i)).
have hL := @norm_class_one_locally_metric_lipschitz R Z R^o NZ
  (fun t : R^o => `|t|) hNZ hNA setT ui
  ((norm_class_firstP hNZ hNA setT ui).1 (hSmooth 1%N)).
split=> //.
have hC := metric_local_lipschitz_continuous_whole hL.
have hReal : continuous (ui : EZ -> real_line_metric R).
  move=> x; exact: (continuous_comp (hC x)
    (@scalar_norm_real_identity_continuous R (ui x))).
have hm := euclidean_lebesgue_is_measure R n.
have hRadon := euclidean_radon_norm_presentation hm (@euclidean_lebesgue_radon R n).
exact: (@continuous_real_integrand_measurable R EZ Leb ui hm
  (@radon_borel_regular R EZ Leb hm hRadon) hReal).
Qed.

(** Source for [subgraph_sobolev_smooth_local_lone_approximation]:
    the function-integral limit in Federer 4.5.9(30)(VI), p. 485,
    by the volume estimate and Fubini identity of p. 488. The same
    approximants work simultaneously on all compact sets. *)
Theorem subgraph_sobolev_smooth_local_lone_approximation (T : C) (f : Z -> R) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists u : nat -> Z -> R,
    (forall i, norm_class_all_orders hNZ hNA setT (u i)) /\
    forall K : set ZZ, compact K -> exists a : nat -> R,
      (forall i, is_measure_subset_integral Leb K
        (real_total_integrand (fun x => `|u i x - f x|)) (a i)%:E) /\
      forall eps : R, 0 < eps -> exists j, forall i, (j <= i)%N -> 0 <= a i < eps.
Proof.
move=> [hf hRes hNorm].
have [u hu] := subgraph_sobolev_smoothing_sequence hRes.
exists u; split; first by move=> i; have [h _ _] := hu i.
move=> K hK.
have hB := closed_borel_set (compact_closed (@metric_hausdorff R ZZ) hK).
have [c [hc hBound]] := @subgraph_smoothing_compact_volume_bound
  R h2 n f T K hf hRes hNorm hK.
pose A i := (((G f `\` G (u i)) `|` (G (u i) `\` G f)) `&` (p @^-1` K)).
pose a i := fine (LebX (A i)).
have hLe i : (LebX (A i) <= (e i * c)%:E)%E.
  have [_ hUi hMi] := hu i.
  exact: (hBound (e i) (u i) (@subgraph_smoothing_scale_positive R i)
    (@subgraph_smoothing_scale_unit_bound R i) hMi hUi).
have hNonneg i := measure_nonnegative (euclidean_lebesgue_is_measure R (n + 1)) (A i).
have hEq i : LebX (A i) = (a i)%:E.
  apply/esym/fineK; rewrite (ge0_fin_numE (hNonneg i)).
  exact: (le_lt_trans (hLe i) (ltry _)).
exists a; split.
- move=> i; have [_ _ hMi] := hu i.
  have hI := @subgraph_difference_fubini R n f (u i) K hB hf hMi.
  rewrite -hEq.
  apply: (@real_subset_integral_total R ZZ Leb K _ _ _ _ _).2 hI.
  - by move=> x hx; case: pselect.
  - by move=> x hx; case: pselect.
- move=> eps hEps.
  have hc1 : 0 < c+1 := ltr_wpDl hc ltr01.
  have [j hj] := @subgraph_smoothing_scale_limit R (eps/(c+1)) (divr_gt0 hEps hc1).
  exists j => i hi; apply/andP; split.
  - by have := hNonneg i; rewrite hEq lee_fin.
  - have hSmall := hj i hi; rewrite (ltr_pdivlMr _ _ hc1) in hSmall.
    have hcc : c <= c+1 by rewrite lerDl ler01.
    have h := hLe i; rewrite hEq lee_fin in h.
    have hProd := ler_wpM2l (ltW (@subgraph_smoothing_scale_positive R i)) hcc.
    exact: (le_lt_trans (le_trans h hProd) hSmall).
Qed.

End SmoothApproximation.
