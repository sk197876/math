(** Federer (1969), 5.2.2, p. 533. The limit
    function represents the original distribution by
    the Lebesgue integral on its open domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormClassOneUP NormCompactFunctionBound NormClassZeroTopology
  RealMetricBackground EuclideanDistributionMeasureContext InnerNormTopologyAdapters FiniteNormEquivalence
  Distributions SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet SmoothFunctionSupport
  SmoothCompactZeroExtension NormCompactScalarSummability
  BorelRegularMeasureUP MeasurableFunctionUP PartialFunctionBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureRestriction RestrictedIntegralIdentity RealSubsetIntegralGraph
  TotalScalarArithmetic ScalarCountableEmbedding SummableRealNormed SummableRealFunctionUP SummableRealArithmetic
  EllipticModulusMeasurability EllipticDistributionLimitUP EllipticTestLimitIntegral
  MeasureConvergenceSubsequenceLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarDensityLimit.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation HX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm HX).
Local Notation GX := (inner_norm_real_norm HX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (inner_metric_space HX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation S := (real_line_metric R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o _ _ GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o _ _ GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o _ _ GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation dv := (@distribution_value R X R^o _ _ GX GS U hU).
Local Notation nu := (measure_restrict mu U).

(** Source for [elliptic_scalar_class_zero_continuous]:
    supporting continuity in the proof of Federer 5.2.2,
    p. 533. Convert the class-zero inequalities of
    3.1.1 to the genuine Euclidean and scalar metrics. *)
Lemma elliptic_scalar_class_zero_continuous (g : XT -> S) :
  norm_class_zero NX NS U g -> forall b, U b -> g @ nbhs b --> g b.
Proof.
move=> hg b hb W hW.
have [e he hWb] := proj1 (metricType_numDomainType.nbhs_mdistP (g b) W) hW.
have [r [hr hR]] := @norm_class_zero_local_control R X R^o NX NS GX U g b e hg hb he.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP b _)).
exists r; first exact: hr.
move=> x hx; apply: hWb.
have hNear : NX (x-b) < r.
  have h : mdist b x < r := hx.
  by move: h; rewrite metric_sym inner_metric_distanceE.
have [_ hClose] := hR x hNear.
change (is_true (mdist (g b) (g x) < e)).
by rewrite metric_sym real_line_metric_distanceE.
Qed.

(** Source for [elliptic_scalar_distribution_density_of_limit]:
    supporting passage to the distributional limit in Federer
    5.2.2, p. 533. On the compact support of each test a tail of
    the approximating sequence has a single summable majorant. *)
Theorem elliptic_scalar_distribution_density_of_limit
    (T : DD) (f : nat -> XT -> S) (g : XT -> S) :
  norm_class GX GS U g 1%N ->
  @is_elliptic_scalar_distribution_limit R m U hU T f ->
  elliptic_compact_uniform_limit_on U f g ->
  @is_elliptic_scalar_distribution_density R m U hU T g.
Proof.
move=> hg hT hL phi.
have [K hK] := smooth_test_support_bound hE phi.
pose B := smooth_compact_carrier K.
have hBU : B `<=` U := smooth_compact_in_domain K.
have hCompactNT := smooth_compact_is_compact K.
have hCompact : @compact XT B.
  have hImage := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hCompactNT.
  have hEq : ((fun x : NT => (x : XT)) @` B) = B.
    apply/seteqP; split=> x; [by move=> [y hy <-]|by move=> hx; exists x].
  by rewrite hEq in hImage.
have hOff (x : X) (hx : ~ B x) : tv phi x = 0.
  change (ev (smooth_test_inclusion hE phi) x = 0).
  exact: ((@smooth_function_compact_support_iff R X R^o NX NS GX GS U
    E ev hE K (smooth_test_inclusion hE phi)).1 hK x hx).
have hClass := @smooth_compact_zero_extension_regular R X R^o NX NS GX GS U E ev hE K
  (smooth_test_inclusion hE phi) hK.
have hClass0 := norm_class_continuous (hClass 0%N).
have hg0 := norm_class_continuous hg.
have [M [hM hG]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS U B g
  hCompactNT hBU hg0.
have [N _ hN] := hL B hCompact hBU 1 ltr01.
have hm := euclidean_lebesgue_is_measure R m.
have hnu := measure_restrict_is_measure hm U.
have hUopenNT : @open NT U := @norm_class_zero_domain_open R X R^o NX NS GX U g hg0.
have hUM := @euclidean_distribution_measure_open R m U hUopenNT.
have hUopen : @open XT U := (@inner_norm_openP R X _ HX U).2 hUopenNT.
have hUseCvg q : norm_class_zero NX NS U q ->
    forall b, U b -> (fun x : XT => (q x : ST)) @ nbhs b --> (q b : ST).
  move=> hq b hb.
  have h := @norm_class_zero_continuous_at R X R^o NX NS GX GS U q b hq hb.
  move=> W hW.
  exact: ((inner_real_norm_same_nbhs HX b _).2 (h _ hW)).
have hPhiM := @elliptic_locally_continuous_measurable R XT ST mu U
  (fun x => (tv phi x : ST)) hm (euclidean_lebesgue_borel_regular R m) hUopen
  (hUseCvg (tv phi) (norm_class_continuous (smooth_test_value_smooth hE phi 0%N))).
have hgM := @elliptic_locally_continuous_measurable R XT ST mu U (fun x => (g x : ST))
  hm (euclidean_lebesgue_borel_regular R m) hUopen (hUseCvg g hg0).
have hProd := @measurable_total_scalar_product R XT nu hnu
  (fun x => (g x : ST)) (fun x => (tv phi x : ST)) hgM hPhiM.
have hMeas := @scalar_real_integrand_measurable R XT nu hnu _ hProd.
have [A hA] := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  (@Build_smooth_compact_set R X NX GX setT B (fun _ _ => Logic.I) hCompactNT) (tv phi) hClass0 hOff.
have [P hP] := @summable_real_absolute R XT mu hm (tv phi)
  (ex_intro _ A hA).
have hRestrict (q : XT -> R) (a : \bar R) :
    is_measure_integral nu (real_total_integrand q) a <->
    is_measure_subset_integral mu U (real_total_integrand q) a.
  exact: (@restricted_integral_zero_extension_iff R XT mu hm U (real_total_integrand q) a hUM).
have hAbs : summable_real_functions nu (fun x => `|tv phi x|).
  pose w x := `|tv phi x|.
  have hOut x : ~ U x -> w x=0.
    by move=> hx; rewrite /w (hOff x (fun h => hx (hBU x h))) normr0.
  exists P; apply: (hRestrict _ _).2.
  exact: (@real_subset_integral_total R XT mu U w w P%:E (fun _ _ => erefl _) hOut).2 hP.
have [v [hV hLim]] := hT phi.
apply: (hRestrict _ _).1.
apply: (@elliptic_test_integral_limit R XT nu hnu (fun i => f (N+i)%N) g
  (tv phi) (M+1) (fun i => v (N+i)%N) (dv T phi) _ hAbs hMeas).
- exact: addr_ge0 (ltW hM) ler01.
- move=> i x hx.
  have hxb : B x.
    case: (pselect (B x))=> // hxOut.
    by move: hx; rewrite (hOff x hxOut) eqxx.
  have hClose : mdist (g x) (f (N+i)%N x) < 1 := hN (N+i)%N (leq_addr i N) x hxb.
  rewrite real_line_metric_distanceE distrC in hClose.
  have hh := ler_normD (f (N+i)%N x-g x) (g x).
  rewrite subrK in hh.
  apply: le_trans hh _.
  by rewrite addrC; exact: lerD (hG x hxb) (ltW hClose).
- move=> x hx W hW.
  have hxb : B x.
    case: (pselect (B x))=> // hxOut.
    by move: hx; rewrite (hOff x hxOut) eqxx.
  have [e he hB] := proj1 (metricType_numDomainType.nbhs_mdistP (g x) W) hW.
  have [J _ hJ] := hL B hCompact hBU e he.
  exists J=> // i hi; apply: hB.
  exact: hJ (N+i)%N (leq_trans hi (leq_addl _ _)) x hxb.
- move=> i; exact: ((hRestrict _ _).2 (hV (N+i)%N)).
- have hInc i : (N+i < N+i.+1)%N by rewrite ltn_add2l.
  exact: (@strict_subsequence_topological_limit S v (dv T phi)
    (fun i => (N+i)%N) hInc hLim).
Qed.
End ScalarDensityLimit.
