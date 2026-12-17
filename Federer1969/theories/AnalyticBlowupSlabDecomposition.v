(** Federer (1969), 4.3.18, p. 459. The difference between the
    positive time slice and the negative time-zero boundary
    trace has a residual and filling cut from the time slab.
    The one-sided slice difference uses 4.2.1, pp. 395–396. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct RealMetricBackground
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentMassSealed NormalisedCurrentSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP CurrentSliceRelations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabDecomposition.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation M d := (@CurrentMass.value R h2 n d U hU).
Local Notation Rep d := (@is_integration_representable_current R h2 n d U hU).
Local Notation bd := (@current_boundary R h2 n m U hU).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Variable S : C m.+1.
Hypothesis hS : Rep m.+1 S.
Hypothesis hB : Rep m (bd S).
Local Notation Pos := (@current_slice_strict_superlevel R n U u 0).
Local Notation Slab e := (@current_slice_open_closed_band R n U u 0 e).
Local Notation cut d P hP Q hQ := (@current_measurable_restriction R h2 n d U hU P hP Q hQ).
Local Notation pos d P hP := (cut d P hP Pos (@current_slice_strict_superlevel_measurable
  R h2 n U hU u hu d P hP 0)).
Local Notation slab d P hP e := (cut d P hP (Slab e) (@current_slice_open_closed_band_measurable
  R h2 n U hU u hu d P hP 0 e)).
Local Notation mu d P hP := (@NormalisedCurrent.measure R h2 n d U hU P hP).
Local Notation Slice e := (@current_slice_plus R h2 n m U hU u hu S hS hB e).

(** Source for [analytic_blowup_slab_decomposition]: the displayed
    slab decomposition and mass comparison in Federer 4.3.18,
    p. 459. At good positive levels the closed and open upper
    endpoints agree by the null-level assertion of 4.2.1, p. 395. *)
Lemma analytic_blowup_slab_decomposition e : 0 < e -> pos m.+1 S hS = S ->
  Slice e + (bd S - pos m (bd S) hB) = bd (slab m.+1 S hS e) - slab m (bd S) hB e /\
  M m (slab m (bd S) hB e) = mu m (bd S) hB (Slab e) /\
  M m.+1 (slab m.+1 S hS e) = mu m.+1 S hS (Slab e).
Proof.
move=> he hPos.
have e0 : Slice 0 = -(bd S - pos m (bd S) hB).
  by rewrite /current_slice_plus hPos opprB.
have h := @current_slice_plus_difference_identity R h2 n m U hU u hu S hS hB 0 e he.
rewrite e0 in h.
have hNeg := congr1 (fun P : C m => -P) h.
split.
  have eL (x y : C m) : -(-x-y)=y+x by rewrite opprB opprK.
  have eR (x y : C m) : -(x-y)=y-x by rewrite opprB.
  by move: hNeg; rewrite eL eR.
split; exact: current_measurable_restriction_mass.
Qed.
End AnalyticBlowupSlabDecomposition.
