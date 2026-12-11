(** Federer (1969), 4.3.8 (2), p. 444: the coarea formula 3.2.22
    (pp. 258-260) for f = F|W, with mu = n and target Z in R^n, as used
    in the last two lines of the computation in the proof of (2):
      int_(f^-1(E)) <zeta(x), psi(x)> ap J_n f(x) dH^m x
        = int_E int_(f^-1{y}) <zeta(x), psi(x)> dH^(m-n) x dL^n y.

    Proof detail supplied (Federer applies 3.2.22 without naming Z):
    the hypotheses of 3.2.22 hold with W (H^m, m) rectifiable and H^m
    measurable (4.3.8 hypothesis, 4.1.30), f Lipschitzian (F is locally
    Lipschitzian on U and W c K compact c U), and Z the open 1-tube
    about a closed ball B(0,M) containing F(K); Z is (H^n, n)
    rectifiable and Borel (compact_distance_tube_rectifiable), hence
    H^n = L^n measurable (2.10.35).  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading HausdorffMeasure MeasureUP SmoothCompactSet LipschitzUP
  LipschitzBasic NormDifferentialUP OpenLocalLipschitzCompact
  NormCompactFunctionBound PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialMetricLipschitz RectifiableSetUP
  RectifiableCoareaUP RectifiableCoarea CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus InnerNormedTopology EuclideanAdditiveGroup
  CompactSetDistanceProfile MetricSetDistanceBasic
  EuclideanBoundedRectifiability EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes SlicePropertiesDegreeDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoCoarea.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Hn:=(@hausdorff_measure R YI n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).

(** Source for [slice_rectifiable_two_coarea]: the coarea formula
    3.2.22, p. 258, applied in the proof of Federer 4.3.8 (2), p. 444,
    to f = F|W with mu = n.  Supporting lemma: a target Z c R^n which
    is H^n measurable, contains f(W), and satisfies the hypotheses of
    3.2.22 (proof detail in the header). *)
Lemma slice_rectifiable_two_coarea:exists Z:set Y,
  measure_measurable Hn Z /\ F @` W `<=` Z /\
  @is_rectifiable_coarea R (k+n) N n n W Z fW.
Proof.
have[M [hM hBound]]:=@norm_class_zero_compact_bounded R X Y NX NY hNX hNY U
  (smooth_compact_carrier K) F (smooth_compact_is_compact K)
  (smooth_compact_in_domain K)
  (@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U F hU hF).
pose A:=[set y:YI | `|y-0|<=M].
have hA:compact A /\ A!=set0.
  split;first exact:euclidean_closed_ball_compact.
  by exists 0;rewrite /A /= subr0 normr0 ltW.
pose B:compact_metric_set YI:=exist _ A (mem_set hA).
have[_ [hZB hZR]]:=@compact_distance_tube_rectifiable R n B 1 ltr01.
pose Z:=[set y|compact_set_distance_profile B y<1].
have hZM:measure_measurable Hn Z.
  by rewrite slice_degree_hausdorff_lebesgue;exact:euclidean_borel_measurable.
have hWZ:F @` W `<=` Z.
  move=>y [x hx <-].
  have hK:=@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi x hx.
  have hAy:A (F x) by rewrite /A /= subr0;exact:hBound.
  rewrite /Z /= (metric_set_distance_member
    (compact_set_distance_profile_specification B) hAy).
  exact:ltr01.
have hCompactLip:=@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U F
  (smooth_compact_carrier K) hU hF (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have[L [_ hLB]]:=hCompactLip.
have hDomain:partial_function_domain fW=W.
  by rewrite partial_function_source_restrict_domain
    partial_function_total_domain setIT.
have hPartialLip:exists L,@is_partial_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R N)) YI fW L.
  exists L;split;first exact:hLB.1.
  move=>a b y z [hA' hAY] [hB hBZ].
  change (F a=y) in hAY;change (F b=z) in hBZ.
  rewrite -hAY -hBZ.
  exact:(hLB.2 a b
    (@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi a hA')
    (@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi b hB)).
have hRange:partial_function_range fW `<=` Z.
  by move=>y [x [hX hValue]];apply:hWZ;exists x.
exists Z;split=>//;split=>//.
exact:(@federer_3_2_22 R (k+n) N n n W Z fW (leq_addl k n)
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 N (k+n) U K xi hXi)
  hZR hZM hDomain hPartialLip hRange).
Qed.

End SliceRectifiableTwoCoarea.
