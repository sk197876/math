(** Federer (1969), 4.3.18, p. 459. On the levels where the
    compact current and its boundary give the time plane zero
    mass, the original one-sided boundary slice is the ball
    slice. This is the mean formula of 4.3.4, pp. 440–441. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanOneCoordinate EuclideanBlockLinearMaps CurrentSpaces CurrentBoundary CurrentDegreeTransport
  CurrentIntegrationCriterion CurrentSlicesUP IntegralCurrentClassesUP NormalCurrentsUP
  NormalisedCurrentSealed FlatCurrentsUP LipschitzUP LipschitzBasic
  MapSliceDefinition SliceScalarTheorem SliceScalarRelative
  AnalyticCurrentBlowupMaps AnalyticBlowupTimeRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimePlusSlice.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full := (@setT (X d)).
Local Notation hFull := (fun x : X d => fun _ : True => @norm_full_domain_interior R (X d) (N d) x).
Local Notation C j := (@current_space R h2 d Full hFull j).
Local Notation Tr j k e := (@current_degree_transport R h2 d Full hFull j k e).
Local Notation Rep j := (@is_integration_representable_current R h2 d j Full hFull).
Local Notation bd := (@current_boundary R h2 d m Full hFull).
Local Notation f := (@euclidean_first_block_map R 1 n).
Local Notation p := (@analytic_blowup_time R n).
Local Notation e := (@euclidean_one_embed R).
Local Notation hp := (@analytic_blowup_time_continuous R n).
Local Notation hf := (@metric_lipschitz_is_local R (XT d) (XT 1) Full f
  (ex_intro _ 1 (conj ltr01 (@analytic_blowup_time_projection_lipschitz R n)))).
Variable S : C m.+1.
Hypothesis hS : @is_normal_current R h2 d Full hFull m.+1 S.
Variables (hR : Rep m.+1 S) (hB : Rep m (bd S)).
Local Notation T := (Tr m.+1 (m+1)%N (esym (addn1 m)) S).
Local Notation μ j P hP := (@NormalisedCurrent.measure R h2 d j Full hFull P hP).
Local Notation Level t := (@current_slice_level R d Full p t).
Local Notation Plus t := (@current_slice_plus R h2 d m Full hFull p hp S hR hB t).
Local Notation Minus t := (@current_slice_minus R h2 d m Full hFull p hp S hR hB t).

(** Source for [analytic_blowup_time_plus_slice]: the good
    time levels of Federer 4.3.18, p. 459, identified by 4.3.4. *)
Theorem analytic_blowup_time_plus_slice (hFlat : @is_flat_current R h2 d (m+1) Full hFull T) t :
  μ m.+1 S hR (Level t) = 0%E -> μ m (bd S) hB (Level t) = 0%E ->
  @map_slice R h2 d 1 m Full hFull f hf T hFlat (e t) = Plus t.
Proof.
move=> hNullS hNullB.
have h := @federer_4_3_4_mean R h2 d m Full hFull S hS f hf t.
have eProofS : hS.1.1 = hR := Prop_irrelevance _ _.
have eProofB : hS.1.2 = hB := Prop_irrelevance _ _.
rewrite eProofS eProofB in h.
have hPlus := @slice_scalar_relative_plus_equality R h2 d m Full hFull f hf S hR hB p hp (fun _ _ => erefl _) t.
have hMinus := @slice_scalar_relative_minus_equality R h2 d m Full hFull f hf S hR hB p hp (fun _ _ => erefl _) t.
rewrite -hPlus -hMinus in h.
have eSide : Plus t = Minus t := @current_slice_plus_eq_minus_of_null_levels R h2 d m Full hFull
  p hp S hR hB t hNullS hNullB.
rewrite -eSide -mulr2n -scaler_nat scalerA mulVf ?scale1r in h; last exact h2.
lazymatch type of h with
| @map_slice _ _ _ _ _ _ _ _ _ _ ?h0 _ = _ =>
    rewrite (Prop_irrelevance h0 hFlat) in h
end.
exact h.
Qed.
End AnalyticBlowupTimePlusSlice.
