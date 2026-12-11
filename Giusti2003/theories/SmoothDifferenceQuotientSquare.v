(** Giusti (2003), Lemma 8.1, pp. 264–265. The quadratic bound for
    a smooth scalar field follows from the segment formula, Hölder's
    inequality and Fubini's theorem. Compact support of the
    directional derivative permits the calculation on the whole space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm EuclideanLebesgueDimensions RealMetricBackground NormMetric RealNormUP
  HilbertFormCompactness ScalarNormalizationRegularity LocalUniquenessExample
  NormMetricScaleContinuity NormClassZeroTopology NormDifferentialAffineLine Hom
  NormDifferentialUP NormOpenDomainLaws NormClassOneUP NormClassOneDirectionalField NormClassZeroScalarProduct
  DifferenceQuotientBasics SegmentAverage SegmentAverageFubini
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  VectorDaniellPairingMeasurability.
From Giusti2003 Require Import SegmentMeanSquare SegmentMeanTranslation TangentialSegmentFormula.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothDifferenceSquare.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation L := (real_line_metric R).
Local Notation S := (real_norm_metric_space hNS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypothesis hD : is_norm_class_one_field NX NS setT u D.

Local Lemma scalar_segment_continuous (f : R -> R) :
  norm_class_zero NS NS setT f -> continuous (f : L -> L).
Proof.
move=> hC x.
have h := @norm_class_zero_continuous_at R R^o R^o NS NS hNS hNS setT f x hC Logic.I.
apply: (@continuous_comp [the topologicalType of L] [the topologicalType of S]
  [the topologicalType of L] (fun t : L => (t : S)) (fun t : S => (f t : L)) x).
- exact: (@scalar_line_to_norm_continuous R x).
exact: (@continuous_comp [the topologicalType of S] [the topologicalType of S]
  [the topologicalType of L] f (fun t : S => (t : L)) (x : S) h
  (@scalar_norm_to_line_continuous R (f x))).
Qed.

Theorem giusti_8_1_smooth_difference_square (K : set XT) (e : X) (t a : R) :
  t != 0 -> compact K -> (forall x, ~ K x -> D x e = 0) ->
  Int (fun x => (D x e)^+2) a ->
  exists b : R, Int (fun x => (t^-1*(u (x+t*:e)-u x))^+2) b /\ `|b| <= a.
Proof.
move=> ht hK hOff hA.
pose h := t*:e.
pose v x := D x e.
pose phi x := (v x)^+2.
pose f x := (t^-1*(u (x+h)-u x))^+2.
have hVC := @norm_class_one_directional_continuous R X R^o NX NS hNX hNS setT u D e hD.
have hPhi : norm_class_zero NX NS setT phi.
  have ePhi : phi = fun x => v x*v x by apply: funext=> x; rewrite /phi expr2.
  rewrite ePhi.
  exact: (@norm_class_zero_scalar_product R X R^o NX NS hNS setT v v hVC hVC).
have hPhiK x : ~ K x -> phi x = 0 by move=> hx; rewrite /phi /v hOff // expr0n.
have hMean := @giusti_8_1_integrated_segment_mean R m K phi h a hK hPhi hPhiK hA.
have hQC := @difference_quotient_dir_class_one R X R^o NX NS hNX hNS setT setT u e t D
  hD (fun x _ => @norm_full_domain_interior R X NX x) (fun _ _ => Logic.I) (fun _ _ => Logic.I).
have hF : norm_class_zero NX NS setT f.
  have hQ := norm_class_one_zero hQC.
  have eF : f = fun x => difference_quotient_dir u e t x*difference_quotient_dir u e t x.
    by apply: funext=> x; rewrite /f /difference_quotient_dir expr2.
  rewrite eF.
  exact: (@norm_class_zero_scalar_product R X R^o NX NS hNS setT _ _ hQ hQ).
have hDom x : `|f x| <= segment_average (fun s => phi (x+s*:h)).
  pose p s := v (x+s*:h).
  have hPC := @norm_class_zero_along_affine_line R X R^o NX NS hNX setT v x h hVC.
  have hPS : norm_class_zero NS NS setT (fun s => (p s)^+2).
    have eSq : (fun s => (p s)^+2) = fun s => p s * p s.
      by apply: funext=> s; rewrite expr2.
    rewrite eSq; exact: (@norm_class_zero_scalar_product R R^o R^o NS NS hNS setT p p hPC hPC).
  have hAbs : continuous (fun s : L => (`|p s| : S)).
    have hNorm : continuous (fun y : L => (`|y| : S)).
      apply: (@metric_fixed_lipschitz_continuous R L S (fun y : L => (`|y| : S)) 1 ler01).
      move=> a0 b0; rewrite real_norm_metric_distanceE real_line_metric_distanceE mul1r.
      exact: ler_dist_dist.
    move=> s.
    exact (@continuous_comp [the topologicalType of L] [the topologicalType of L]
      [the topologicalType of S] p (fun y : L => (`|y| : S)) s (@scalar_segment_continuous p hPC s) (@hNorm (p s))).
  have hSq := @giusti_8_1_segment_mean_square R p (scalar_segment_continuous hPC)
    (scalar_segment_continuous hPS) hAbs.
  rewrite /f (ger0_norm (sqr_ge0 _)) (@giusti_8_1_directional_segment_mean R X NX hNX u D hD x e t ht).
  exact: hSq.
have hFM := @segment_class_measurable R m f hF.
exact: (@real_total_dominated_integral R E Leb hLeb _ _ _ hFM hMean hDom).
Qed.
End SmoothDifferenceSquare.
