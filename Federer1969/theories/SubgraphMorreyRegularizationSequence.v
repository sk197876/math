(** Federer (1969), 4.5.15, pp. 510–511. Use the same
    regularised height for the weak-gradient bound
    and the local L1 convergence of 4.5.9, p. 488. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormRegularity NormClassZeroTopology NormClassOneUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading CurrentSpaces CurrentBoundary CurrentOpenDensityActionUP
  CurrentCoefficientNorms SmoothCompactSet RealMetricBackground ScalarNormExtendedEmbedding
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanRadonNormPresentation RadonBorelRegularity
  ContinuousRealIntegrandMeasurable BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureBasic MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  MeasurableFunctionUP RealSubsetIntegralGraph RealPower
  NormalTopCoefficient NormalTopSlab SubgraphCurrentHead SubgraphCurrentStatement SubgraphDifferenceFubini
  SubgraphSmoothingFunction SubgraphSmoothingSequence SubgraphSmoothingVolumeLimit
  SubgraphMorreyRegularization.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyRegularizationSequence.
Variables (R : realType) (h2 : (1+1:R)!=0) (j : nat).
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation LebX := (@euclidean_lebesgue_measure R (n+1)).
Local Notation Full := (fun _ : X => True).
Local Notation hB := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n Full hB n).
Local Notation bd := (@current_boundary R h2 n j Full hB).
Local Notation V := (exterior_power X j).
Local Notation VN := (@current_vector_mass R h2 n j).
Local Notation res := (@subgraph_current_restriction R h2 n).
Local Notation Te := (@subgraph_smoothed_current R h2 n).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation p := (@normal_top_projection R n).
Local Notation region := (@subgraph_current_region R n).
Local Notation partials L := ([ffun i => L (@coordinate_basis R n i)] : X).

Local Lemma subgraph_morrey_smooth_scalar_measurable (u : X -> R) :
  norm_class_all_orders hN hS Full u ->
  is_measure_measurable_function Leb (real_total_integrand u).
Proof.
move=> hSmooth.
have hClass := norm_class_continuous (hSmooth 0%N).
have hC : continuous (u : XT -> real_line_metric R).
  move=> x.
  have hC0 := @norm_class_zero_continuous_at R X R^o N (fun t : R^o => `|t|)
    hN hS Full u x hClass Logic.I.
  exact: (continuous_comp hC0 (@scalar_norm_real_identity_continuous R (u x))).
have hRad := euclidean_radon_norm_presentation hm (@euclidean_lebesgue_radon R n).
exact: (@continuous_real_integrand_measurable R XT Leb u hm
  (@radon_borel_regular R XT Leb hm hRad) hC).
Qed.

(** Source for [subgraph_morrey_regularization_sequence]:
    the positive scales tending to zero in Federer
    4.5.9, p. 488, and the passage by regularisation
    in 4.5.15, pp. 510–511. The volume under the two
    graphs is the local L1 error, by Fubini in
    2.6.2(4), pp. 115–117. *)
Theorem subgraph_morrey_regularization_sequence
    (K : smooth_compact_set hN Full) (T : C) (f : X -> R) (w : X -> V) (s D : R) :
  1 <= s ->
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  @subgraph_current_hypotheses R h2 n T f ->
  @is_open_current_density_action R h2 n j Full hB Leb w (bd T) ->
  is_measure_summable Leb (real_total_integrand (fun x => VN (w x))) ->
  is_measure_integral Leb (real_total_integrand (fun x => real_power (VN (w x)) s)) D%:E ->
  exists (K' : smooth_compact_set hN Full) (u : nat -> X -> R)
         (L : nat -> X -> Hom X R^o) (J : nat -> R),
    (forall i, norm_class_all_orders hN hS Full (u i) /\
      is_norm_class_one_field N (fun t : R^o => `|t|) Full (u i) (L i) /\
      (forall x, ~ smooth_compact_carrier K' x -> u i x = 0) /\
      is_measure_integral Leb (real_total_integrand (fun x => real_power (N (partials (L i x))) s))
        (J i)%:E /\
      0 <= J i <= D) /\
    (forall B : set XI, compact B -> exists a : nat -> R,
      (forall i, is_measure_subset_integral Leb B
        (real_total_integrand (fun x => `|u i x-f x|)) (a i)%:E) /\
      forall epsilon, 0 < epsilon -> exists k, forall i, (k<=i)%N -> 0 <= a i < epsilon).
Proof.
move=> hs hOff [hf hRes hNorm] hBd hW hD.
have [K' hE] := @subgraph_morrey_compact_regularization R h2 j K T f w s D
  hs hOff hRes hBd hW hD.
pose S i (z : ((X -> R) * (X -> Hom X R^o) * R)%type) :=
  norm_class_all_orders hN hS Full z.1.1 /\
  is_norm_class_one_field N (fun t : R^o => `|t|) Full z.1.1 z.1.2 /\
  (forall x, ~ smooth_compact_carrier K' x -> z.1.1 x = 0) /\
  res (Te T (e i)) z.1.1 /\
  is_measure_integral Leb (real_total_integrand (fun x => real_power (N (partials (z.1.2 x))) s)) z.2%:E /\
  0 <= z.2 <= D.
have hS' i : exists z, S i z.
  have [u [L [J h]]] := @hE (e i) (@subgraph_smoothing_scale_positive R i)
    (ltW (@subgraph_smoothing_scale_unit_bound R i)).
  by exists (u,L,J).
have [z hz] := choice hS'.
pose u i := (z i).1.1.
pose L i := (z i).1.2.
pose J i := (z i).2.
have hMeas i := subgraph_morrey_smooth_scalar_measurable (hz i).1.
exists K',u,L,J; split.
  move=> i; have [hU [hL [hSpt [_ hPower]]]] := hz i.
  by split=> //; split=> //; split=> //.
move=> B hBcompact.
have hBorel := closed_borel_set (compact_closed (@metric_hausdorff R XI) hBcompact).
have [c [hc hBound]] := @subgraph_smoothing_compact_volume_bound
  R h2 n f T B hf hRes hNorm hBcompact.
pose A i := (((region f `\` region (u i)) `|` (region (u i) `\` region f)) `&` (p @^-1` B)).
pose a i := fine (LebX (A i)).
have hLe i : (LebX (A i) <= (e i*c)%:E)%E.
  exact: (hBound (e i) (u i) (@subgraph_smoothing_scale_positive R i)
    (@subgraph_smoothing_scale_unit_bound R i) (hMeas i) (hz i).2.2.2.1).
have hN0 i := measure_nonnegative (euclidean_lebesgue_is_measure R (n+1)) (A i).
have hEq i : LebX (A i) = (a i)%:E.
  apply/esym/fineK; rewrite (ge0_fin_numE (hN0 i)).
  exact: le_lt_trans (hLe i) (ltry _).
exists a; split.
- move=> i; have hI := @subgraph_difference_fubini R n f (u i) B hBorel hf (hMeas i).
  rewrite -hEq.
  apply: (@real_subset_integral_total R XI Leb B _ _ _ _ _).2 hI.
  - by move=> x hx; case: pselect.
  - by move=> x hx; case: pselect.
- move=> eps hEps.
  have hc1 : 0 < c+1 := ltr_wpDl hc ltr01.
  have [k hk] := @subgraph_smoothing_scale_limit R (eps/(c+1)) (divr_gt0 hEps hc1).
  exists k=> i hi; apply/andP; split.
  + by move: (hN0 i); rewrite hEq lee_fin.
  + have hi0 := @subgraph_smoothing_scale_positive R i.
    have hProd := hk i hi.
    rewrite (ltr_pdivlMr _ _ hc1) in hProd.
    have hC1 : c <= c+1 by rewrite lerDl.
    have h := hLe i.
    rewrite hEq lee_fin in h.
    exact: (le_lt_trans (le_trans h (ler_wpM2l (ltW hi0) hC1)) hProd).
Qed.
End SubgraphMorreyRegularizationSequence.
