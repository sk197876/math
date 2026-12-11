(** Gilbarg and Trudinger (2001), section 7.3, p. 149.
    Localize the test-function uniqueness argument to a countable
    exhaustion by relatively compact open neighbourhoods. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLebesgueDimensions FiniteCoordinates HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP NormBoundedLinearTopology Distributions
  SmoothCompactSet SmoothCompactExhaustionUP SmoothCompactExhaustionSealed
  SmoothTestEvaluation SmoothTestRealisation SmoothCompactCutoffUP SmoothCompactCutoffSealed
  NormRegularity NormRegularityOperations CompactSupportFunctionUP
  TestZeroExtensionSealed TestZeroExtensionLaws
  EuclideanDistributionMeasureContext EuclideanCompactLebesgueData AdmissibleDeformationRectifiableRestriction
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostOnCover MeasureIntegralUP MeasureSubsetIntegral
  MeasureLpAlmostEquality TotalScalarLpFiniteSeminorm TotalLoneSummability RestrictedIntegralIdentity
  SummableRealFunctionUP RealSubsetIntegralGraph TotalScalarLpUP TotalScalarPairing TotalScalarCutoff RestrictedTotalLone.
From GT2001 Require Import WeakDensitySummable MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityLocal.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation L W := (total_scalar_lp (measure_restrict Leb (W : set T)) 1%:E).
Local Notation Sub W f := (is_measure_subset_integral Leb (W : set T) (real_total_integrand f) 0%:E).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Variables U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> R.
Hypothesis hZero : forall theta : DT U hU, Sub U (fun x => f x * tv U hU theta x).

Local Lemma gt_7_3_zero_density_on_neighbourhood (W : set X) :
  @open T W -> (forall x, W x -> U x) -> L W f ->
  measure_almost_everywhere_on Leb (W : set T) [set x : T | f x = 0].
Proof.
move=> hW hWU hf.
have hWI x : W x -> norm_domain_interior NX W x.
  move=> hx; apply: (norm_domain_interior_neighbourhood GX _ _).2.
  exact: open_nbhs_nbhs (conj hW hx).
have hWM := @euclidean_distribution_measure_open R n W hW.
pose g := total_scalar_cutoff W f.
have hg := (@restricted_total_lone_cutoff_iff R T Leb hm W f hWM).1 hf.
have hAbs := @total_scalar_lone_absolute_integral R T Leb hm g hg.
have hTests (theta : DT W hWI) : Sub W (fun x => g x * tv W hWI theta x).
  pose ext := @TestZeroExtension.operator R X R^o NX NS GX GS W U hU hWU
    (E W hWI) (E U hU) (ev W hWI) (ev U hU) (hE W hWI) (hE U hU).
  have hExt := @TestZeroExtension.laws R X R^o NX NS GX GS W U hU hWU
    (E W hWI) (E U hU) (ev W hWI) (ev U hU) (hE W hWI) (hE U hU).
  pose P x := f x * tv W hWI theta x.
  have hOut x : ~ W x -> P x = 0.
    move=> hx.
    have e : tv W hWI theta x = 0 := smooth_test_value_outside (hE W hWI) theta hx.
    by rewrite /P e mulr0.
  have hExtValue x : U x -> P x = f x * tv U hU (ext theta) x.
    move=> _.
    have e : tv U hU (ext theta) x = tv W hWI theta x := test_zero_extension_value hExt theta x.
    by rewrite /P e.
  have hBig := (@real_subset_integral_total R T Leb U _ P 0%:E
    hExtValue
    (fun x hx => @hOut x (fun hw => hx (@hWU x hw)))).1 (hZero (ext theta)).
  apply: (@real_subset_integral_total R T Leb W _ P 0%:E _ hOut).2 hBig.
  by move=> x hx; rewrite /P /g total_scalar_cutoff_on.
have hA := @gt_7_3_summable_zero_density R n W hWI g _ hg.2.1 hAbs hTests.
apply/(measure_almost_everywhere_on_implication Leb (W : set T) _).
apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ hA)=> x h hx.
have hz := h hx.
by rewrite /g total_scalar_cutoff_on in hz.
Qed.

Theorem gt_7_3_locally_summable_zero_density :
  (forall C : smooth_compact_set GX U, L (smooth_compact_carrier C) f) ->
  measure_almost_everywhere_on Leb (U : set T) [set x : T | f x = 0].
Proof.
move=> hLocal.
pose K := @SmoothCompactExhaustion.value R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) U hU.
have hK := @SmoothCompactExhaustion.laws R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) U hU.
have hCover : Leb ((U : set T) `\` (\bigcup_(i in setT) (smooth_compact_carrier (K i) : set T))) = 0%E.
  have e : ((U : set T) `\` (\bigcup_(i in setT) (smooth_compact_carrier (K i) : set T))) = set0.
    apply/seteqP; split=> // x [hx hNot].
    have [i [W [_ [hXW hWK]]]] := smooth_compact_exhaustion_neighbourhood hK (smooth_compact_singleton GX hx).
    exfalso; apply: hNot; exists i=> //.
    exact: (@hWK x (@hXW x erefl)).
  by rewrite e (measure_empty hm).
apply: (@measure_almost_on_countable_cover R T nat Leb U setT
  (fun i => smooth_compact_carrier (K i)) _ hm (countableP _) hCover)=> i _.
have [j [W [hW [hKW hWK]]]] := smooth_compact_exhaustion_neighbourhood hK (K i).
have hWM := @euclidean_distribution_measure_open R n W hW.
have hKM := @euclidean_smooth_compact_lebesgue_measurable R n U (K j).
have hL := (@restricted_total_lone_cutoff_iff R T Leb hm _ f hKM).1 (hLocal (K j)).
have hLW : L W f.
  have hR : L W (total_scalar_cutoff (smooth_compact_carrier (K j)) f).
    exact: (@gt_7_2_restriction_lp_bound R T Leb hm 1 (lexx _) W hWM _ hL).1.
  have eq : measure_almost_everywhere (measure_restrict Leb W)
      [set x : T | total_scalar_cutoff (smooth_compact_carrier (K j)) f x = f x].
    apply: (@measure_almost_everywhere_mono R T (measure_restrict Leb W)
      (measure_restrict_is_measure hm W) _ _ _ (@measure_restrict_almost_everywhere_set R T Leb hm W)).
    move=> x hx.
    change (total_scalar_cutoff (smooth_compact_carrier (K j)) f x = f x).
    exact: (total_scalar_cutoff_on f (@hWK x hx)).
  pose mu := measure_restrict Leb W.
  have hMu := measure_restrict_is_measure hm W.
  have hEq : measure_almost_equal mu (total_scalar_function (total_scalar_cutoff (smooth_compact_carrier (K j)) f))
      (total_scalar_function f).
    apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ eq)=> x hx.
    exists (f x); split; last by [].
    exact: hx.
  have hR' := (@total_scalar_lp_finite_equivalence R T mu hMu 1 _).1 hR.
  apply: (@total_scalar_lp_finite_equivalence R T mu hMu 1 _).2.
  exact: (@measure_lp_function_almost_equal R T R^o NS GS mu hMu 1 _ _ hR' hEq).
have hWU x : W x -> U x by move=> hx; exact: (smooth_compact_in_domain (K j) x (@hWK x hx)).
have hA := gt_7_3_zero_density_on_neighbourhood hW hWU hLW.
apply (@measure_null_subset R T Leb hm _ (W `\` [set x : T | f x = 0])).
- move=> x [hx hn]; by split; first exact: hKW.
- exact hA.
Qed.
Theorem gt_7_3_zero_test_density :
  measure_almost_everywhere_on Leb (U : set T) [set x : T | f x = 0].
Proof.
apply: gt_7_3_locally_summable_zero_density=> C.
pose chi := @SmoothCompactCutoff.value R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) U C hU.
have hChi := @SmoothCompactCutoff.laws R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) U C hU.
pose K := @Build_smooth_compact_set R X NX GX U
  (@real_function_support R T chi) (smooth_cutoff_support_in_domain hChi)
  (smooth_cutoff_compact hChi).
have hOutside x : ~ smooth_compact_carrier K x -> chi x = 0.
  exact: (@real_function_zero_off_support R T chi x).
have hSmooth : norm_class_all_orders GX GS U chi.
  move=> q.
  exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U chi q
    (fun _ _ => Logic.I) hU (smooth_cutoff_class hChi q)).
have [theta hTheta] := smooth_test_realisation (hE U hU) hSmooth hOutside.
have [W [_ [hCW hOne]]] := smooth_cutoff_neighbourhood_plateau hChi.
have hUM : measure_measurable Leb (U : set T).
  apply: (@euclidean_distribution_measure_open R n).
  rewrite openE=> x hx.
  exact: (norm_domain_interior_neighbourhood GX U x).1 (@hU x hx).
pose p x := f x * tv U hU theta x.
have hI := (@restricted_integral_zero_extension_iff R T Leb hm U
   (real_total_integrand p) 0%:E hUM).2 (hZero theta).
pose mu := measure_restrict Leb (U : set T).
have hMu := measure_restrict_is_measure hm (U : set T).
have hp : total_scalar_lp mu 1%:E p.
  apply: (@summable_real_total_lone R T mu hMu p); by exists 0.
have hg := (@restricted_total_lone_cutoff_iff R T Leb hm U p hUM).1 hp.
pose B := (smooth_compact_carrier C : set T).
have hBM := @euclidean_smooth_compact_lebesgue_measurable R n U C.
have hR := (@gt_7_2_restriction_lp_bound R T Leb hm 1 (lexx _) B hBM _ hg).1.
pose rho := measure_restrict Leb B.
have hrho := measure_restrict_is_measure hm B.
have hEq : measure_almost_equal rho (total_scalar_function (total_scalar_cutoff U p))
    (total_scalar_function f).
  apply: (@measure_almost_everywhere_mono R T rho hrho _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hm B))=> x hx.
  have hUx := smooth_compact_in_domain C x hx.
  have hValue : tv U hU theta x = chi x := @hTheta x hUx.
  exists (f x); split; last by [].
  change (total_scalar_cutoff U p x = f x).
  have hPlateau : chi x = 1 := hOne x (@hCW x hx).
  by rewrite total_scalar_cutoff_on // /p hValue hPlateau mulr1.
have hR' := (@total_scalar_lp_finite_equivalence R T rho hrho 1 _).1 hR.
apply: (@total_scalar_lp_finite_equivalence R T rho hrho 1 _).2.
exact: (@measure_lp_function_almost_equal R T R^o NS GS rho hrho 1 _ _ hR' hEq).
Qed.
End DensityLocal.
