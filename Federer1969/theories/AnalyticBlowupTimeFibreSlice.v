(** Federer (1969), 4.3.18, p. 459. The spatial unit field
    found by the time contraction represents the actual time
    slice. The null exceptional source set has null time fibres
    by 2.10.26, p. 190. The slice action is 4.3.8(2), p. 444. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanOneCoordinate EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue ScalarEuclideanApproximateLimits LebesgueScalarMeasure
  SmoothCompactSet LipschitzUP LipschitzBasic HausdorffMeasure HausdorffFibreCutoffs
  CoareaNullFibres NullFibresProperSource MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralAlmostEquality PartialFunctionUP MeasureIntegralUP SummableRealFunctionUP
  CurrentSpaces CurrentEvaluation CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat ExteriorMaps ExteriorGrading AlternatingPairing
  MapSliceDefinition SliceRectifiableZeta SliceRectifiableTwoEndpoint SliceRectifiableTwoFibre
  AnalyticCurrentBlowupMaps AnalyticBlowupTimeRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeFibreSlice.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full := (@setT (X d)).
Local Notation hFull := (fun x : X d => fun _ : True => @norm_full_domain_interior R (X d) (N d) x).
Local Notation H i := (@hausdorff_measure R (IT d) i).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation e := (@euclidean_one_embed R).
Local Notation P := (@euclidean_first_block_map R 1 n).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation I := (hom_as_linear (@euclidean_last_injection_map R 1 n)).
Local Notation hL := (@analytic_blowup_time_projection_lipschitz R n).
Local Notation hP := (@metric_lipschitz_is_local R (XT d) (XT 1) Full P (ex_intro _ 1 (conj ltr01 hL))).
Local Notation C j := (@current_space R h2 d Full hFull j).
Local Notation Src j g S := (@is_current_rectifiable_source R h2 d j Full hFull g S).

Variable K : smooth_compact_set (hN d) Full.
Variable xi : X d -> exterior_power (X d) (m+1).
Hypothesis hXi : @is_current_rectifiable_field R h2 d (m+1) Full K xi.
Variable T : C (m+1).
Hypothesis hT : Src (m+1)%N xi T.
Variable psi : X d -> exterior_power (X n) m.
Local Notation Z := (@slice_rectifiable_zeta R h2 d 1 m xi P).
Local Notation hTFlat := (@current_rectifiable_simple_density_flat R h2 d (m+1) Full hFull K xi T hXi hT).
Local Notation Slice y := (@map_slice R h2 d 1 m Full hFull P hP T hTFlat y).
Local Notation FM y := (@slice_rectifiable_fibre_field R h2 d 1 m xi P y).
Local Definition Lift (t : R) (w : X d) :=
  if pselect (@eq R (p w) t) then exterior_power_map I m (psi (J t (q w))) else 0.

Local Lemma blowup_time_projection_coordinate w : P w = e (p w).
Proof. exact: (esym (@euclidean_one_projectK R (P w))). Qed.

(** Source for [analytic_blowup_time_fibre_slice]: the actual
    time-fibre action on the positive levels in Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_time_fibre_slice :
  measure_almost_everywhere (H (m+1)%N) [set w | Z w = exterior_power_map I m (psi w)] ->
  measure_almost_everywhere L [set t | Src m (fun w => Lift t w) (Slice (e t))].
Proof.
move=> hAE.
pose A := [set w | Z w <> exterior_power_map I m (psi w)].
have hA : H (m+1)%N A = 0%E := hAE.
have hLI : @is_metric_lipschitz_bound R (IT d) (IT 1) Full P 1.
  split; first exact: hL.1.
  move=> w v _ _.
  have h := hL.2 w v Logic.I Logic.I.
  rewrite !real_norm_metric_distanceE in h.
  by rewrite !inner_metric_distanceE; exact h.
have hNull := @null_hausdorff_fibres_proper_source R (IT d) (IT 1) P 1 A m 1
  (@coarea_euclidean_source_proper R d) hLI hA.
have eH : @hausdorff_measure R (IT 1) 1 = Leb.
  by apply: funext=> B; exact: (euclidean_hausdorff_spherical_lebesgue B).1.
rewrite eH in hNull.
have hSource := @federer_4_3_8_2 R h2 d 1 m Full hFull K xi hXi T hT P hP.
have hLeb := @euclidean_lebesgue_is_measure R 1.
have hSlices : measure_almost_everywhere Leb [set y | forall t, y=e t -> Src m (fun w => Lift t w) (Slice y)].
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hNull hSource))=> y [hy hY] t ey.
  have hHm := @hausdorff_measure_is_measure R (IT d) m.
  have hField : measure_almost_everywhere (H m) [set w | FM y w = Lift t w].
    apply: (@measure_null_subset R _ _ hHm _ _ _ hy)=> w hNe; split.
    - change (Z w <> exterior_power_map I m (psi w)).
      move=> hEq; apply: hNe; change (FM y w = Lift t w).
      rewrite /slice_rectifiable_fibre_field /Lift.
      have eLevel : P w = y <-> p w=t.
        rewrite ey blowup_time_projection_coordinate.
        split; first exact: (can_inj (@euclidean_one_embedK R)).
        by move=> ->.
      case: (pselect (P w=y))=> hTime; case: (pselect (p w=t))=> ht.
      + have eW : J t (q w)=w by rewrite -ht analytic_blowup_pair_eta.
        by rewrite eW hEq.
      + by case: ht; exact: eLevel.1 hTime.
      + by case: hTime; exact: eLevel.2 ht.
      + reflexivity.
    - change (P w = y).
      apply: contrapT=> hOff; apply: hNe; change (FM y w = Lift t w).
      rewrite /slice_rectifiable_fibre_field /Lift.
      case: (pselect (P w=y))=> hTime; first by case: hOff.
      case: (pselect (p w=t))=> ht; last reflexivity.
      by case: hTime; rewrite ey blowup_time_projection_coordinate ht.
  move=> phi; apply: (measure_integral_almost_equal hHm (hY phi)).
  apply: (measure_almost_everywhere_mono hHm _ hField)=> w ew.
  exists (pairing (Lift t w) (@current_test_value R h2 d Full hFull m phi w))%:E.
  by rewrite !real_total_integrand_graph ew.
rewrite /measure_almost_everywhere in hSlices *.
rewrite (euclidean_one_embed_measure_preimage (~` [set y | forall t, y=e t -> Src m (fun w => Lift t w) (Slice y)])) in hSlices.
apply: (@measure_null_subset R R L (@lebesgue_scalar_is_measure R) _ _ _ hSlices)=> t ht hT'.
exact: ht (hT' t erefl).
Qed.
End AnalyticBlowupTimeFibreSlice.
