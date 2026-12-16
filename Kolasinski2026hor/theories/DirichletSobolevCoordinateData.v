(** MK2 Lemma 7.6. Read the actual weak gradient coordinate by
    coordinate, using a vector test with a single scalar component. *)
From Federer Require Import RealNormUP NormMetric EuclideanCoordinateMetric DifferenceQuotientBasics
  EuclideanStiefelInnerSplitting SphereIntegralParametric TotalScalarLpUP TotalScalarLpClosure
  SmoothTestEvaluation.
From GT2001 Require Import SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryScalarProjectionMoment.
From MK2 Require Import DirichletVectorTestAssembly.
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates Hom InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP Distributions DistributionIteratedDerivative
  SymmetricMonomialTuples CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP SummableIncreasingLimits EllipticFiniteTestIntegrals.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From MK2 Require Import VectorSobolevTrace WeakVectorTestCoordinates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletSobolevCoordinateData.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation Test := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation Late f := (total_scalar_lp mu (2:R)%:E f).
Local Notation W12 := (@mk2_6_2_vector_w1p R m k U hU 2).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Theorem mk2_7_6_vector_sobolev_coordinate_data mass (u : X -> Y) (F : X -> H) :
  0 <= mass -> mu setT=mass%:E -> W12 u F ->
  (forall j, Late (fun x => u x j)) /\
  forall i j, Late (fun x => F x (ex i) j) /\
    has_weak_derivative hU (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j).
Proof.
move=> hm0 hmE [hUm [hFm [hUp [hFp hWeak]]]].
have hUj j : Late (fun x => u x j).
  pose c (y : Y) := y j.
  have hc : linear c by move=> t v w; rewrite /c !ffunE.
  have hD y : `|c y| <= NY y := @euclidean_coordinate_norm_bound R k j y.
  have hMeas := @giusti_10_3_scalar_projection_measurable R T Y dot hY mu hm c hc hD u hUm.
  apply: (@total_scalar_lp_domination R T mu hm (2:R)%:E _ _ hUp hMeas)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hY (u x))).
  exact (hD _).
split; first exact hUj.
move=> i j.
pose c (G : H) := G (ex i) j.
have hc : linear c by move=> t G J; rewrite /c hom_addE hom_scaleE !ffunE.
have hD G : `|c G| <= NH G.
  apply: le_trans (@euclidean_coordinate_norm_bound R k j (G (ex i))) _.
  by move: (@hilbert_hom_apply_bound R m k G (ex i)); rewrite coordinate_basis_inner_norm mulr1.
have hMeas := @giusti_10_3_scalar_projection_measurable R T H
  (@euclidean_hom_inner_product R m k) hH mu hm c hc hD F hFm.
have hLp : Late (fun x => F x (ex i) j).
  apply: (@total_scalar_lp_domination R T mu hm (2:R)%:E _ _ hFp hMeas)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hH (F x))).
  exact (hD _).
split; first exact hLp.
have hLocal (f : X -> R) : Late f -> @locally_integrable R m U f :=
  @gt_7_22_lp_locally_integrable R m U 2 mass f (ltr1n R 2) hm0 hmE.
split; [exact: hLocal (hUj j)|exact: hLocal hLp|move=> sigma].
pose phi l : ST := if l == j then sigma else 0.
have [theta [hValue hGrad]] := @mk2_7_6_assemble_vector_dirichlet_test R m k U hU phi.
have hSv0 x : sv (0 : ST) x = 0.
  have hLin := @smooth_test_values_linear R X R^o NX NS GX GS U DS ev hS.
  change (smooth_test_value hS 0 x = 0).
  have hAdd := hLin 1 (0 : ST) (0 : ST).
  rewrite !scale1r add0r in hAdd.
  have hPoint := congr1 (fun w : X -> R^o => w x) hAdd.
  change (sv 0 x=sv 0 x+sv 0 x) in hPoint.
  have e : sv 0 x+0=sv 0 x+sv 0 x by rewrite addr0.
  have e0 := addrI (sv 0 x) e.
  exact (esym e0).
have hDiff0 x : diff i (0 : ST) x = 0.
  rewrite -hom_as_linearE linear0.
  exact: hSv0.
have hV x (y : Y) : dot y (tv theta x)=y j*sv sigma x.
  rewrite /dot /euclidean_inner_product (bigD1 j) //= (hValue _ j) /phi eqxx.
  have e : (\sum_(l | l != j) y l * tv theta x l)=0.
    apply: big1=> l hl.
    by rewrite hValue /phi (negbTE hl) hSv0 mulr0.
  by rewrite e addr0.
have hG x (y : Y) : U x -> dot y (grad theta x (ex i))=y j*diff i sigma x.
  move=> hx.
  rewrite /dot /euclidean_inner_product (bigD1 j) //= (hGrad x i j hx) /phi eqxx.
  have e : (\sum_(l | l != j) y l * grad theta x (ex i) l)=0.
    apply: big1=> l hl.
    by rewrite (hGrad _ _ _ hx) /phi (negbTE hl) hDiff0 mulr0.
  by rewrite e addr0.
have [b [hL hR]] := hWeak i theta.
exists b; rewrite expr1 mulN1r; split.
- apply: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).1.
  apply: (@summable_total_almost_equal_integral R T mu hm _ _ _ hL).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  exact (hG x (u x) hx).
apply: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).1.
apply: (@summable_total_almost_equal_integral R T mu hm _ _ _ hR).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
exact (hV x (F x (ex i))).
Qed.
End DirichletSobolevCoordinateData.
