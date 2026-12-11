(** Giusti (2003), section 10.4, and Gilbarg and Trudinger
    (2001), section 7.5. The coordinate weak gradient of the
    Dirichlet solution extends by zero, by passing to the limit
    in the zero extensions of its compactly supported tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateFunctional InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness InnerProductUP RealNormUP NormMetric Hom HomCompositionDeterminant NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormRegularity EllipticIntegrationByParts GradientKernelConvolution EllipticSystemForms EllipticTestExtension
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff
  MeasureLpAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction
  ExtendedRealOrderLimit RealErrorOrderLimit SobolevSquareIntegral RealPower RealPowerNaturalHausdorff
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  LinearSubspaceRepresentationUP EllipticInwardBalls EuclideanBallVolume.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevZeroExtensionLp
  PotentialLpHolder.
From GT2001 Require Import SobolevCompactTestDerivative.
From Giusti2003 Require Import BoundaryScalarProjectionMoment BoundarySmoothTestMoments
  BoundaryVectorTestCoordinates DirichletVolumeFunctional DirichletTestGradientEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarZeroExtension.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation E := (inner_metric_space hX).
Local Notation yt := (inner_metric_space hY).
Local Notation ht := (inner_metric_space hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XN := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hFull := (fun x (_ : (setT : set XN) x) => @norm_full_domain_interior R X NX x).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS setT hFull).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS setT hFull).
Local Notation hDS := (@distribution_smooth_laws R X R^o NX NS GX GS setT hFull).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS setT hFull).
Local Notation hDD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS setT hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypothesis hUM : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation M V f := (is_measure_measurable_function mu (partial_function_total (f : E -> V))).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation e := (@coordinate_basis R m).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation SY f := (fun x => (NY (f x))^+2).
Local Notation SH f := (fun x => (NH (f x))^+2).
Local Notation cut := (@total_scalar_cutoff R E U).
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hFin : mu setT=mass%:E).

Lemma giusti_10_63_projected_ltwo_norm_bound
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (P : Hom V R^o) (hP : forall y, `|P y| <= inner_norm hV y) (f : X -> V) a :
  M (inner_metric_space hV) f -> I (fun x => (inner_norm hV (f x))^+2) a ->
  L (fun x => P (f x)) /\ 0 <= N (fun x => P (f x)) <= Num.sqrt a.
Proof.
move=> hf ha.
have [b [hb [/andP[hb0 hbA] hB]]] := @giusti_10_3_scalar_projection_square R E V dot hV mu hm
  P (hom_linear P) hP f a hf ha.
have hPower : I (fun x => real_power `|P (f x)| 2) b.
  have e0 : (fun x => real_power `|P (f x)| 2) = (fun x => (P (f x))^+2).
    by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
  by rewrite e0.
have [_ ->] := @gt_scalar_lp_of_power R E mu hm 2 (fun x => P (f x)) b
  ltac:(by rewrite ler1n) hb0 hB.2.1 hPower.
split=> //; rewrite (@sobolev_square_root_power R b hb0).
apply/andP; split; first exact: sqrtr_ge0.
by rewrite ler_sqrt ?(le_trans hb0 hbA).
Qed.

Local Lemma giusti_10_63_projected_ltwo_limit
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (P : Hom V R^o) (hP : forall y, `|P y| <= inner_norm hV y) (f : nat -> X -> V) a :
  (forall j, M (inner_metric_space hV) (f j) /\ I (fun x => (inner_norm hV (f j x))^+2) (a j)) ->
  Lim a -> Lim (fun j => N (fun x => P (f j x))).
Proof.
move=> hF hL.
have hB j := (@giusti_10_63_projected_ltwo_norm_bound V dot hV P hP (f j) (a j) (hF j).1 (hF j).2).2.
apply: real_error_extended_order_limit=> eps he.
have [q hQ] := @extended_finite_order_limit_error R a 0 (eps^+2) hL (exprn_gt0 _ he).
exists q=> j hj.
have [/andP[h0 hB0] hc] := conj (hB j) (hQ j hj).
have ha0 : 0 <= a j.
  have h := @RadialHolderExtensionPolar.total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 _) (hF j).2.
  by rewrite lee_fin in h.
rewrite subr0 (ger0_norm h0).
apply: le_lt_trans hB0 _.
by rewrite -(ltr_sqr (sqrtr_ge0 _) (ltW he)) sqr_sqrtr //; move: hc; rewrite subr0 (ger0_norm ha0).
Qed.

Local Lemma giusti_10_63_zero_extended_test_gradient (f : X -> Y) i j :
  is_elliptic_system_test U f ->
  @has_weak_derivative R m setT hFull 1%N (gt_one_coordinate_multiindex i)
    (cut (fun x => f x j)) (cut (fun x => d U f x (e i) j)).
Proof.
move=> hF.
have hT := @elliptic_test_whole_extension R m k U f hF.
have [phi [hv hg]] := @giusti_10_5_vector_test_coordinates R m k setT hFull f hT.
have h := @gt_7_22_compact_test_coordinate_weak_derivative_lone R m setT hFull (phi j) i.
have hValue : (fun x => f x j) = cut (fun x => f x j).
  have [C [hC [hCU hOff]]] := hF.2.
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  have hNC : ~ C x by move=> hxC; exact: hx (hCU x hxC).
  by rewrite total_scalar_cutoff_off // hOff // ffunE.
have hGrad : (fun x => d setT f x (e i) j) = cut (fun x => d U f x (e i) j).
  have [hOn hOff] := @elliptic_test_restricted_gradient R m k U f hF.
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite total_scalar_cutoff_on // hOn.
  by rewrite total_scalar_cutoff_off // hOff // hom_zeroE ffunE.
have eV : @distribution_test_value R X R^o NX NS GX GS setT hFull (phi j) = (fun x => f x j).
  by apply: funext=> x; move: (hv j x); rewrite giusti_10_61_test_valuesE.
have eG : (fun x => d setT f x (e i) j) =
    (fun x => @distribution_test_value R X R^o NX NS GX GS setT hFull
      (@distribution_test_iterated_derivative R X R^o NX NS GX GS setT hFull DS ev hDS DD hDD
        (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) (phi j)) x).
  apply: funext=> x; symmetry.
  by move: (hg i j x); rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
by rewrite -hValue -hGrad -eV eG.
Qed.

Theorem giusti_10_63_dirichlet_zero_extended_coordinate_gradient
    (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) a b (a_j b_j : nat -> R) i j :
  M yt u -> I (SY u) a -> M ht F -> I (SH F) b ->
  (forall l, is_elliptic_system_test U (theta l)) ->
  (forall l, M yt (fun x => theta l x-u x) /\ I (SY (fun x => theta l x-u x)) (a_j l)) ->
  (forall l, M ht (fun x => d U (theta l) x-F x) /\ I (SH (fun x => d U (theta l) x-F x)) (b_j l)) ->
  Lim a_j -> Lim b_j ->
  @has_weak_derivative R m setT hFull 1%N (gt_one_coordinate_multiindex i)
    (cut (fun x => u x j)) (cut (fun x => F x (e i) j)).
Proof.
move=> hu ha hF hb hT hAV hBF hA hB.
pose P := @field_coordinate_functional R k j.
pose Q := hom_comp P (@hom_evaluation R m k (e i)).
have hP := @EuclideanCoordinateMetric.euclidean_coordinate_norm_bound R k j.
have hQ y : `|Q y| <= NH y by rewrite /Q hom_compE hom_evaluationE; exact: hom_entry_le_norm.
have eP y : P y=y j by [].
have eQ y : Q y=y (e i) j by rewrite /Q hom_compE hom_evaluationE.
have hUL := (@giusti_10_63_projected_ltwo_norm_bound Y _ hY P hP u a hu ha).1.
have hFL := (@giusti_10_63_projected_ltwo_norm_bound H _ hH Q hQ F b hF hb).1.
have hErr (V : lmodType R) (L0 : Hom V R^o) (p q : X -> V) :
    (fun x => L0 (p x-q x)) = (fun x => L0 (p x)-L0 (q x)).
  by apply: funext=> x; rewrite (linearB (hom_as_linear L0)).
have hVL := @giusti_10_63_projected_ltwo_limit Y _ hY P hP _ a_j hAV hA.
have hGL := @giusti_10_63_projected_ltwo_limit H _ hH Q hQ _ b_j hBF hB.
have hV l : (fun x => P (theta l x-u x)) = (fun x => theta l x j-u x j).
  by rewrite (@hErr Y P) /P.
have hG l : (fun x => Q (d U (theta l) x-F x)) =
    (fun x => d U (theta l) x (e i) j-F x (e i) j).
  rewrite (@hErr H Q).
  by apply: funext=> x; rewrite !eQ.
have eV : (fun l => (N (fun x => P (theta l x-u x)))%:E) =
    (fun l => (N (fun x => theta l x j-u x j))%:E).
  by apply: funext=> l; rewrite hV.
have eG : (fun l => (N (fun x => Q (d U (theta l) x-F x)))%:E) =
    (fun l => (N (fun x => d U (theta l) x (e i) j-F x (e i) j))%:E).
  by apply: funext=> l; rewrite hG.
rewrite eV in hVL; rewrite eG in hGL.
have eFL : (fun x => Q (F x)) = (fun x => F x (e i) j) by apply: funext=> x; rewrite eQ.
rewrite eFL in hFL.
apply: (@gt_7_5_zero_extension_weak_derivative_lp R m 1%N U hUM 2 mass
  ltac:(by rewrite ltr1n) hMass hFin (gt_one_coordinate_multiindex i)
  (fun x => u x j) (fun x => F x (e i) j) (fun l x => theta l x j)
  (fun l x => d U (theta l) x (e i) j) hUL hFL _ _ hVL hGL).
- move=> l.
  have [[c [hc hC]] _] := @giusti_10_3_smooth_test_quadratic_moments R m k U (theta l) (hT l).
  exact: (@giusti_10_63_projected_ltwo_norm_bound Y _ hY P hP _ c hc hC).1.
- move=> l.
  have [_ [c [hc hC]]] := @giusti_10_3_smooth_test_quadratic_moments R m k U (theta l) (hT l).
  have [hOn _] := @elliptic_test_restricted_gradient R m k U (theta l) (hT l).
  have hFullLP := (@giusti_10_63_projected_ltwo_norm_bound H _ hH Q hQ _ c hc hC).1.
  have hEq : measure_almost_equal mu
      (total_scalar_function (fun x => Q (d setT (theta l) x)))
      (total_scalar_function (fun x => d U (theta l) x (e i) j)).
    apply: (@measure_almost_everywhere_mono R E mu hm U _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
    by exists (Q (d setT (theta l) x)); split=> //; rewrite eQ hOn.
  apply: (@total_scalar_lp_finite_equivalence R E mu hm 2 _).2.
  exact: (@measure_lp_function_almost_equal R E R^o NS GS mu hm 2 _ _
    ((@total_scalar_lp_finite_equivalence R E mu hm 2 _).1 hFullLP) hEq).
move=> l; exact: giusti_10_63_zero_extended_test_gradient (hT l).
Qed.
End ScalarZeroExtension.
