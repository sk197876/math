(** MK2, Remark 3.7. Smooth, fix the endpoints, and retract the
    approximating curves into the original submanifold. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealMetricBackground
  NormMetric RealNormUP NormMetricScaleContinuity NormClassOneUP NormRegularity
  NormClassOneComposition NormClassOneCompactLipschitz NormBoundedLinearTopology
  NormedCurveDerivativeUP NormOpenDomainLaws NormDifferentialUP
  SmoothCompactSet SmoothCompactInteriorThickening RetractionUP
  EuclideanSubmanifoldUP SubmanifoldNeighbourhoodRetraction LipschitzUP
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure StieltjesIntegral.
From MK2 Require Import IntrinsicCurveSmoothing
  IntrinsicCurveEndpointCorrection IntrinsicCurveRetractionDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntrinsicCurveRetractionApproximation.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EN := (real_norm_metric_space hN).
Local Notation RM := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation mu := (@lebesgue_scalar_measure R).

(** Source for [mk2_retracted_curve_approximations]: the three
    operations cited in MK2 3.7. Federer's 4.1.2 smooths the
    parameter curve, the affine correction uses 3.1.11, and the
    retraction of 3.1.20 keeps the smooth curves on the manifold.
    The corrected and retracted curves retain the original
    interval endpoints, have a common interval Lipschitz bound,
    and their velocities converge almost everywhere. *)
Theorem mk2_retracted_curve_approximations (M : set E)
    (hM : @is_euclidean_submanifold R n m 1 M) (C : R -> E) a b L :
  a < b -> 0 <= L -> (forall t u, N (C t-C u) <= L* `|t-u|) ->
  (forall t, M (C t)) ->
  exists (Q W : nat -> R -> E) (U : nat -> set R^o) (K : R),
    0 <= K /\
    (forall j, norm_class_one abs N (U j) (Q j) /\ Q j a=C a /\ Q j b=C b) /\
    (forall j t, a <= t <= b -> U j t /\ M (Q j t) /\
      has_normed_curve_derivative N (Q j) t (W j t)) /\
    (forall j t u, a <= t <= b -> a <= u <= b -> N (Q j t-Q j u) <= K* `|t-u|) /\
    measure_almost_everywhere_on mu `[a,b] [set t | forall v,
      has_normed_curve_derivative N C t v -> forall eta : R, 0 < eta ->
      exists p : nat, forall j, (p <= j)%N -> N (W j t-v) < eta].
Proof.
move=> hab hL hLip hCM.
have [A [f [hOpen hRet]]] := submanifold_neighbourhood_retraction hM.
have hClass := (norm_class_firstP hN hN A f).1 (norm_retraction_class hRet).
have [D hD] := hClass.
have hCa t : A (C t) := norm_retraction_subset hRet (hCM t).
have hCCont : continuous (C : RM -> EN).
  apply: (@metric_fixed_lipschitz_continuous R [the metricType R of RM]
    [the metricType R of EN] C L hL).
  exact: hLip.
pose K0 : set EN := C @` (`[a,b] : set RM).
have hCompact : compact K0 := continuous_compact
  (continuous_subspaceT hCCont) (@segment_compact R a b).
have hK0 : K0 `<=` A by move=> y [t _ <-]; exact: hCa.
pose K1 := @Build_smooth_compact_set R E N hN A K0 hK0 hCompact.
have hA x (hx : A x) : norm_domain_interior N A x.
  apply/(@norm_domain_interior_neighbourhood R E N hN A x).
  exact: open_nbhs_nbhs (conj hOpen hx).
have [r [hr [K2 [hK1 hThick]]]] := @smooth_compact_interior_thickening R E N hN n
  (@coordinate_basis R n) (@coordinate_basisP R n) A hA K1.
have [P [hP0 hPBound]] := @norm_class_one_compact_lipschitz R E E N N hN hN
  A (smooth_compact_carrier K2) f hClass (smooth_compact_in_domain K2)
  (smooth_compact_is_compact K2).
have [B [V [hSmooth [hBder [hBlip [hError hAE]]]]]] := mk2_lipschitz_curve_smoothings hL hLip.
pose J := 4*L+1.
have hJ : 0 < J by rewrite /J; nra.
have hFour : 4*L <= J by rewrite /J lerDl ler01.
pose lambda := Num.min 1 (r/J).
have hLambda : 0 < lambda by rewrite /lambda lt_min ltr01 divr_gt0.
pose e (j : nat) := lambda / j.+1%:R.
have hE j : 0 < e j by rewrite /e divr_gt0 // ltr0n.
have hLe j : e j <= lambda.
  have hn : (1 : R) <= j.+1%:R by rewrite ler1n.
  have hp := ler_wpM2l (ltW hLambda) hn.
  rewrite mulr1 in hp.
  by rewrite /e ler_pdivrMr // ltr0n.
have hLE1 j : e j <= 1.
  apply: le_trans (hLe j) _; by rewrite /lambda ge_min lexx.
have hLer j : J*e j <= r.
  rewrite mulrC -ler_pdivlMr //; apply: le_trans (hLe j) _.
  by rewrite /lambda ge_min lexx orbT.
have hSmall eta : 0 < eta -> exists p : nat, forall j, (p <= j)%N -> e j < eta.
  move=> hEta.
  have [p hp] := @uniform_mesh_small R 0 lambda eta (ltW hLambda) hEta.
  exists p=> j hj.
  by have h := hp j hj; rewrite /e subr0 in h *.
have hCorr j := @mk2_smoothing_prescribe_endpoints R n C (B (e j)) (V (e j)) a b L (e j)
  hab hL (hE j) ((norm_class_firstP hAbs hN setT _).1 (hSmooth (e j) (hE j) 1%N))
  (hBder (e j) (hE j)) (hBlip (e j) (hE j)) (hError (e j) (hE j)).
have [F hF] := choice hCorr.
have [w hW] := choice hF.
pose Q j t := f (F j t).
pose W j t := D (F j t) (V (e j) t+w j).
pose U j : set R^o := [set t | True /\ A (F j t)].
have hFit j t (ht : a <= t <= b) : smooth_compact_carrier K2 (F j t).
  apply: (hThick (F j t) (C t)); first by exists t=> //; rewrite /mkset in_itv.
  have h := (hW j).2.2.2.2.2.1 t ht.
  apply: le_trans h _; rewrite mulrA.
  exact (le_trans (ler_wpM2r (ltW (hE j)) hFour) (hLer j)).
have hAF j t (ht : a <= t <= b) : A (F j t) := smooth_compact_in_domain K2 (F j t) (hFit j t ht).
have h2L : 0 <= 2*L by nra.
have hInv : 0 <= (b-a)^-1 by rewrite invr_ge0 subr_ge0; exact: ltW hab.
have hSlope j : N (w j) <= (2*L)/(b-a).
  apply: le_trans (hW j).2.2.2.2.2.2 _.
  apply: ler_wpM2r; first exact hInv.
  rewrite mulrA.
  have hh := ler_wpM2l h2L (hLE1 j).
  by rewrite mulr1 in hh.
have hPB : 0 <= P := hPBound.1.
have hCommon : 0 <= P*(L+2*L/(b-a)) :=
  mulr_ge0 hPB (addr_ge0 hL (mulr_ge0 h2L hInv)).
exists Q,W,U,(P*(L+2*L/(b-a))); split=> //.
split.
  move=> j; split.
  - exact (@norm_class_one_composition R R^o E E abs N N hAbs hN hN
      setT A (F j) f (hW j).1 hClass).
  - split.
    + rewrite /Q (hW j).2.2.1.
      exact (@norm_retraction_fixed R E N hN A M f 1 hRet (C a) (hCM a)).
    + rewrite /Q (hW j).2.2.2.1.
      exact (@norm_retraction_fixed R E N hN A M f 1 hRet (C b) (hCM b)).
split.
  move=> j t ht; split; first by split=> //; exact: hAF j t ht.
  split.
  - exact (@norm_retraction_range R E N hN A M f 1 hRet (F j t) (hAF j t ht)).
  - exact: (mk2_intrinsic_curve_chain ((hW j).2.1 t)
      (norm_class_one_differential hD (hAF j t ht))).
split.
  move=> j t u ht hu.
  have h := hPBound.2 (F j t) (F j u) (hFit j t ht) (hFit j u hu).
  change (is_true (N (Q j t-Q j u) <= P*N (F j t-F j u))) in h.
  have hCoeff := lerD (lexx L) (hSlope j).
  have hDiff := le_trans ((hW j).2.2.2.2.1 t u) (ler_wpM2r (normr_ge0 _) hCoeff).
  have hProduct := ler_wpM2l hPB hDiff.
  rewrite mulrA in hProduct.
  exact (le_trans h hProduct).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hAE).
move=> t ht htI v hv eta hEta.
have ht' : a <= t <= b by move: htI; rewrite /mkset in_itv.
have hFix := @mk2_intrinsic_curve_retraction_fixes_velocity R n A M f C t v (D (C t))
  hRet hCM hv (norm_class_one_differential hD (hCa t)).
have [d [hd hBound]] := @mk2_intrinsic_curve_field_limit_bound R n A f D (C t) v eta hD (hCa t) hEta.
have [d0 [hd0 hBoundV]] := ht v hv (d/2) (ltac:(by rewrite divr_gt0 // ltr0n)).
pose delta := Num.min d0 (Num.min (d/J) (d*(b-a)/J)).
have hDelta : 0 < delta by rewrite /delta !lt_min hd0 !divr_gt0 // mulr_gt0 // subr_gt0.
have [p hp] := hSmall delta hDelta.
exists p=> j hj.
have /andP [hs0 /andP [hs1 hs2]] : (e j < d0) && ((e j < d/J) && (e j < d*(b-a)/J))
  by have h := hp j hj; rewrite /delta !lt_min in h.
rewrite /W -hFix; apply (hBound (F j t) (V (e j) t+w j) (hAF j t ht')).
- apply: le_lt_trans ((hW j).2.2.2.2.2.1 t ht') _.
  rewrite mulrA; apply: le_lt_trans (ler_wpM2r (ltW (hE j)) hFour) _.
  by rewrite mulrC -ltr_pdivlMr.
- have hNear := hBoundV (e j) (hE j) hs0.
  have hS : N (w j) < d/2.
    apply: le_lt_trans (hW j).2.2.2.2.2.2 _.
    rewrite ltr_pdivrMr ?subr_gt0 //.
    have h := hs2; rewrite ltr_pdivlMr // in h.
    have hePos := hE j.
    rewrite /J in h; clear -h hePos; nra.
  rewrite addrAC; apply: le_lt_trans (inner_norm_triangle _ _ _) _.
  have he : d/2+d/2=d by lra.
  rewrite -he; exact (ltrD hNear hS).
Qed.
End IntrinsicCurveRetractionApproximation.
