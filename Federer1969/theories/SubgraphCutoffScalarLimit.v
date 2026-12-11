(** Federer (1969), 4.5.9 (6), pp. 488–489. Pass a fixed compact
    ambient height-cutoff test from the smooth graphs to the signed
    subgraph boundary of the original locally normal top current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  InnerOwnNormTopology GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness LipschitzUP RealMetricBackground
  CurrentSpaces CurrentWeakSequenceLimit NormSequenceLimitUnique
  EuclideanLebesgueDimensions EuclideanClosedSupportTubeNorm
  MeasureUP MeasureBasic MeasureIntegralUP
  TopologicalBorel MeasurableFunctionUP SummableRealFunctionUP
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient SubgraphCurrentHead
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphDifferenceFubini
  SubgraphSmoothingFunction SubgraphSmoothingSequence
  SubgraphSmoothingWeakBoundary
  SubgraphSmoothingVolumeLimit SubgraphCutoffScalarIntegrability
  SubgraphCutoffScalarError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCutoffScalarLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation DB := (@current_test_space R h2 n setT hV n).
Local Notation DX := (@current_test_space R h2 (n + 1) setT hU n).
Local Notation cv := (@current_value R h2 (n + 1) setT hU n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation G := (@subgraph_current_region R n).
Local Notation p := (@normal_top_projection R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation LebX := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation coef := (@normal_top_coefficient R h2 n).

(** Source for [subgraph_cutoff_scalar_limit]: the fixed weighted
    tests in Federer 4.5.9 (6), pp. 488–489. The integral of the
    absolute height difference over the base test support is the
    smoothing volume error. The Lipschitz bound of the scalar cutoff
    and weak convergence identify the finite limiting signed action. *)
Theorem subgraph_cutoff_scalar_limit (f : Z -> R) (T : C) (phi : DB)
    (psi : DX) (k : R -> R) (M L : R) :
  @subgraph_current_hypotheses R h2 n T f ->
  continuous (k : real_line_metric R -> real_line_metric R) ->
  0 <= M -> (forall r, `|k r| <= M) ->
  0 <= L -> (forall a b, `|k a-k b| <= L * `|a-b|) ->
  (forall v, @is_locally_metric_lipschitz R EZ (real_norm_metric_space hNA)
    setT v -> is_measure_integral Leb
      (real_total_integrand (fun x => k (v x) * coef phi x))
      (cv (S v) psi)%:E) ->
  is_measure_integral Leb (real_total_integrand (fun x => k (f x) * coef phi x))
    (cv (S f) psi)%:E.
Proof.
move=> hHyp hk hM hB hL hLip hTest.
have [hf hRes hNorm] := hHyp.
have [u hUSeq] := @subgraph_smoothing_sequence_exists R h2 n f T hRes.
have hW := @subgraph_smoothed_boundary_weak_limit R h2 n f T u hHyp
  (fun i => let: And3 _ _ hM' := hUSeq i in hM')
  (fun i => let: And3 hT _ _ := hUSeq i in hT).
have [a ha] := @subgraph_cutoff_scalar_integrable R h2 n phi f k M
  hf hk hM hB.
have [K [B [hK hB0 hCoef hOff]]] :=
  @subgraph_cutoff_coefficient_compact_bound R h2 n phi.
have hKi : @compact IZ K := (inner_norm_compact_topology_iff
  (@euclidean_inner_productP R n) K).2 hK.
have hKB := closed_borel_set (compact_closed (@metric_hausdorff R IZ) hKi).
have [c [hc hVolume]] := @subgraph_smoothing_compact_volume_bound
  R h2 n f T K hf hRes hNorm hKi.
pose aSeq i := cv (S (u i)) psi.
have hRate i : `|aSeq i-a| <= e i * ((B*L)*c).
  have [hTi hLi hMi] := hUSeq i.
  have he := @subgraph_smoothing_scale_positive R i.
  have hVol := hVolume (e i) (u i) he
    (@subgraph_smoothing_scale_unit_bound R i) hMi hTi.
  pose vol := LebX (((G f `\` G (u i)) `|` (G (u i) `\` G f)) `&`
    (p @^-1` K)).
  have h0 : (0 <= vol)%E := measure_nonnegative
    (euclidean_lebesgue_is_measure R (n+1)) _.
  have hFin : vol \is a fin_num.
    by rewrite ge0_fin_numE //; exact: le_lt_trans hVol (ltry _).
  have hF := @subgraph_difference_fubini R n f (u i) K hKB hf hMi.
  change (is_measure_integral Leb
    (real_total_integrand (fun x => if pselect (K x) then `|u i x-f x| else 0))
    vol) in hF.
  rewrite -(fineK hFin) in hF.
  have hErr := @subgraph_cutoff_scalar_integral_error R Z Leb
    (euclidean_lebesgue_is_measure R n) K f (u i) (coef phi) k B L (aSeq i) a
    (fine vol) hB0 hCoef hOff hLip (hTest (u i) hLi) ha hF.
  have hVolR : fine vol <= e i * c.
    fold vol in hVol.
    by move: hVol; rewrite -(fineK hFin) lee_fin.
  apply: le_trans hErr _.
  have hBnd := ler_wpM2l (mulr_ge0 hB0 hL) hVolR.
  have eProd : (B*L)*(e i*c) = e i*((B*L)*c) := mulrCA _ _ _.
  by rewrite eProd in hBnd.
pose C0 := (B*L)*c.
have hC0 : 0 <= C0 by rewrite /C0 !mulr_ge0.
have hLimit eps : 0 < eps -> exists N : nat, forall i, (N <= i)%N ->
    `|aSeq i - a| < eps.
  move=> heps.
  have hC : 0 < C0+1 := ltr_wpDl hC0 ltr01.
  have [N hN] := @subgraph_smoothing_scale_limit R (eps/(C0+1))
    (divr_gt0 heps hC).
  exists N => i hi.
  have hProd := hN i hi; rewrite (ltr_pdivlMr _ _ hC) in hProd.
  have hLe : C0 <= C0+1 by rewrite lerDl.
  apply: (le_lt_trans (hRate i)).
  exact: (le_lt_trans
    (ler_wpM2l (ltW (@subgraph_smoothing_scale_positive R i)) hLe) hProd).
have eValue := @norm_sequence_limit_unique R R^o (fun r : R^o => `|r|)
  hNA aSeq (cv (S f) psi) a (hW psi) hLimit.
by rewrite eValue.
Qed.

End SubgraphCutoffScalarLimit.
