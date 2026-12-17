(** Federer (1969), 4.3.18, p. 459. The compact open cut of an
    oriented manifold current has the actual simple unit field of
    the cut manifold, as in 4.1.31(2), p. 390. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  InnerOwnNormTopology EuclideanSubmanifoldUP SubmanifoldBorel SubmanifoldOpenRestriction
  ExteriorGrading AlternatingPairing PairingLinear
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  SubmanifoldOrientationOpenRestriction SubmanifoldOrientationCompactField
  SubmanifoldOrientationAmbientAction SubmanifoldOrientationExtension
  SubmanifoldOrientationCurrentRepresentation CurrentCoefficientNorms CurrentSpaces CurrentDomain
  CurrentEvaluation CurrentMeasurableRestriction CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentIntegrationCriterion DistributionIntegrationRepresentationUP SmoothCompactSet NormalisedCurrentSealed
  TopologicalBorel HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureBasic MeasureRestriction
  BorelRegularMeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic OpenSubspaceMeasure
  SummableRealFunctionUP AnalyticChainBlockCutAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmanifoldOrientationCompactCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation UT := (current_domain R n Full).
Local Notation CT := (@current_space R h2 n Full hFull m).
Local Notation V := (exterior_power X m).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation ev := (@current_test_value R h2 n Full hFull m).
Local Notation act := (@current_value R h2 n Full hFull m).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation HI := (@hausdorff_measure R IT m).
Local Notation VN := (@current_vector_mass R h2 n m).
Variables B O : set X.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hO : @open XT O.
Hypothesis hFinite : forall K : set XT, compact K -> K `<=` Full -> (H (B `&` K) < +oo)%E.
Variable eta : set_type (B : set XT) -> VT.
Hypothesis hEta : @is_submanifold_orienting_field R h2 n m B eta.
Variable S : CT.
Hypothesis hS : @is_submanifold_orientation_current R h2 n m Full hFull B eta S.
Hypothesis hRep : @is_integration_representable_current R h2 n m Full hFull S.
Local Notation tau := (@open_subspace_measure R XT Full (measure_restrict H B)).
Local Notation A := (@set_val X Full @^-1` O).
Hypothesis hA : measure_measurable (@NormalisedCurrent.measure R h2 n m Full hFull S hRep) A.
Local Notation Cut := (@current_measurable_restriction R h2 n m Full hFull S hRep A hA).
Variable K : smooth_compact_set hN Full.
Hypothesis hK : O `<=` smooth_compact_carrier K.
Local Notation B' := (B `&` O).
Local Notation eta' := (@submanifold_orientation_restriction R h2 n m B O eta).

(** Source for [submanifold_orientation_compact_cut_density]:
    the oriented ball cut of Federer 4.3.18, p. 459, by the
    actual restriction of 4.1.7, p. 356. *)
Theorem submanifold_orientation_compact_cut_density :
  exists xi : X -> V,
    @is_current_rectifiable_field R h2 n m Full K xi /\
    @is_current_rectifiable_source R h2 n m Full hFull xi Cut /\
    (forall b : set_type (B' : set XT), xi (set_val b) = eta' b) /\
    (forall x, ~B' x -> xi x=0).
Proof.
have hBO := @euclidean_submanifold_open_restriction R n m 1 B O hB hO.
have hEta' := @submanifold_orientation_restriction_laws R h2 n m B O eta hO hEta.
have hH := @hausdorff_measure_is_measure R XT m.
have hBMeas := borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R XT m)
  ((inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).1 (euclidean_submanifold_borel hB)).
have hFinite' J : @compact XT J -> J `<=` Full -> (H (B' `&` J) < +oo)%E.
  move=> hJ hJN.
  have hSub : B' `&` J `<=` B `&` J by move=> x [[hx _] hJx].
  have hLe : (H (B' `&` J) <= H (B `&` J))%E := @measure_mono R XT H hH _ _ hSub.
  apply: (le_lt_trans hLe).
  exact: (@hFinite J hJ hJN).
pose P := @SubmanifoldOrientationCurrent.value R h2 n m Full hFull B' eta' (subsetT B') hBO hFinite' hEta'.
have hP := @SubmanifoldOrientationCurrent.laws R h2 n m Full hFull B' eta' (subsetT B') hBO hFinite' hEta'.
have hFinK : (HI (B' `&` smooth_compact_carrier K) < +oo)%E.
  rewrite -inner_own_norm_hausdorff.
  exact: hFinite' _ (smooth_compact_is_compact K) (subsetT _).
have [xi [hXi [hOn [hOff _]]]] := @submanifold_orientation_compact_field R h2 n m Full B' eta' K
  hBO hEta' hFinK.
have hOn' (b : set_type (B' : set XT)) : xi (set_val b)=eta' b := hOn b (@hK _ (set_valP b).2).
have hOff' x : ~B' x -> xi x=0 by move=> hx; apply: hOff=> h; exact: hx h.1.
have hPS := @submanifold_orientation_current_ambient_action R h2 n m Full hFull B' eta' xi P
  hBO hOn' hOff' hP.
have [g [hGOn [hGOff [_ [_ hGRep]]]]] := @submanifold_orientation_current_representation
  R h2 n m Full hFull B eta (subsetT B) hB hFinite hEta S hS.
have hTau := distribution_representation_measure hGRep.
have hOnly : measure_almost_everywhere tau [set x : UT | B (set_val x)].
  rewrite /measure_almost_everywhere /open_subspace_measure /measure_restrict.
  have e : B `&` (@set_val X Full @` (~` [set x : UT | B (set_val x)])) = set0.
    apply/seteqP; split=> x; last by move=> [].
    by move=> [hx [y hy he]]; apply: hy; rewrite /= he.
  by rewrite e (measure_empty hH).
have [g0 [h0On [_ [_ h0Unit]]]] := @submanifold_orientation_measurable_extension R h2 n m B eta hB hEta.
have hUnit : measure_almost_everywhere tau [set x : UT | VN (g (set_val x)) = 1].
  apply: (@measure_almost_everywhere_mono R UT tau hTau _ _ _ hOnly)=> x hx.
  pose b : set_type (B : set XT) := exist _ (set_val x) (mem_set hx).
  change (VN (g (set_val b)) = 1).
  by rewrite (hGOn b) -(h0On b); exact: h0Unit b.
have eP : Cut = P.
  apply: current_values_extensional=> phi.
  pose F x := pairing (g x) (ev phi x).
  pose G x := pairing (xi x) (ev phi x).
  have hgOn x : O x -> G x=F x.
    move=> hx; case: (pselect (B x))=> hbx.
    - pose b : set_type (B' : set XT) := exist _ x (mem_set (conj hbx hx)).
      pose b0 : set_type (B : set XT) := exist _ x (mem_set hbx).
      have he : eta' b = eta b0.
        rewrite /eta' /submanifold_orientation_restriction; congr (eta _).
        by apply: val_inj.
      change (pairing (xi (set_val b)) (ev phi x) = pairing (g (set_val b0)) (ev phi x)).
      by rewrite hOn' hGOn he.
    have hN : ~ B' x by move=> h; exact: hbx h.1.
    by rewrite /F /G (hOff' x hN) (hGOff x hbx).
  have hgOff x : ~ O x -> G x=0.
    move=> hx; rewrite /G (hOff' x (fun h => hx h.2)).
    by rewrite -pairing_leftE linear0.
  have hgB x : ~ B x -> G x=0.
    move=> hx; rewrite /G (hOff' x (fun h => hx h.1)).
    by rewrite -pairing_leftE linear0.
  have hInt : is_measure_integral H (real_total_integrand G) (act P phi)%:E.
    have eH : H = HI.
      apply: funext=> A; exact: (@inner_own_norm_hausdorff R X _ (@euclidean_inner_productP R n) m A).
    by rewrite eH; exact: hPS phi.
  have hSub := @analytic_block_trace_restriction_subset_integral R n Full H hH B hBMeas (subsetT B)
    O F G _ hgOn hgOff hgB hInt.
  have hCut := @analytic_block_unit_representation_restriction_action R h2 n m Full hFull S hRep
    tau (fun x => g (set_val x)) A hA phi hGRep hUnit.
  exact: EFin_inj (measure_integral_unique hCut hSub).
exists xi; rewrite eP.
exact: (conj hXi (conj hPS (conj hOn' hOff'))).
Qed.
End SubmanifoldOrientationCompactCut.
