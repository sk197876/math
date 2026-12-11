(** Giusti (2003), equations (10.4), (10.10), and (10.61).
    Use the test with just one nonzero vector entry to recover
    each signed coordinate equation used for the normal derivative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom Bilinear NormDifferentialUP CurrentMapDifferential
  Distributions SmoothTestEvaluation SymmetricMultiIndices SymmetricMonomialTuples
  DistributionIteratedDerivative EllipticSystemForms EllipticTestExtension EllipticSymbolOperator
  EllipticIntegrationByParts SymmetricForms
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP SummableRealArithmetic.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletVectorTestAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeCoordinateEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Sub g a := (is_measure_subset_integral Leb U (real_total_integrand g) a%:E).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)).
Variables (A : X -> S_m H R^o 2) (Du : X -> H) (g : X -> Y).
Local Notation b x := (elliptic_form_value (A x)).
Local Notation a x i j l z := (elliptic_coefficient (A x) i j l z).

Theorem giusti_10_3_coordinate_volume_equation :
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => b x (Du x) (d U phi x)) s /\ I (fun x => dot (g x) (phi x)) s) ->
  forall j (theta : DT), exists q : R, Sub (fun x => (-g x j)*tv theta x) q /\
    Sub (fun x => \sum_(i < m) \sum_(l < m) \sum_(z < k)
      a x i j l z * Du x (e l) z * tv (derive (word i) theta) x) (-q).
Proof.
move=> hWeak j theta.
pose test l : DT := if l == j then theta else 0.
pose phi := @giusti_10_61_assemble_vector_test R m k U hU test.
have hPhi := @giusti_10_61_assemble_vector_test_compact R m k U hU test.
have [s [hs hV]] := hWeak phi hPhi.
have [hOn _] := @elliptic_test_restricted_gradient R m k U phi hPhi.
pose evL := (@HomMap R DT (X -> R^o)%type tv
  (introT (asboolP _) (@smooth_test_values_linear R X R^o NX NS GX GS U DS ev hS))).
have hZero : tv 0 = (fun _ : X => (0 : R^o)).
  exact: (linear0 (hom_as_linear evL)).
have hEntry x i l (hx : U x) :
    d U phi x (e i) l = if l == j then tv (derive (word i) theta) x else 0.
  rewrite -(@hOn x hx) (@giusti_10_61_assembled_gradient_entry R m k U hU test x i l hx) /test.
  by case: (l == j); rewrite // linear0 hZero.
have hForm x (hx : U x) :
    b x (Du x) (d U phi x) = \sum_(i < m) \sum_(l < m) \sum_(z < k)
      a x i j l z * Du x (e l) z * tv (derive (word i) theta) x.
  rewrite (elliptic_form_symmetric_bilinear (A x)).2.
  have hb := (elliptic_form_symmetric_bilinear (A x)).1.
  rewrite {1}(@hom_rank_one_sum R m k (d U phi x)) {1}(@hom_rank_one_sum R m k (Du x)).
  rewrite (bilinear_suml hb); apply: eq_bigr=> i _.
  rewrite (bilinear_sumr hb); apply: eq_bigr=> l _.
  rewrite rank_one_coefficient_expansion (bigD1 j) //= addrC big1 ?add0r.
  - apply: eq_bigr=> z _.
    by rewrite hEntry // eqxx; ring.
  move=> o /negPf ho; apply: big1=> z _.
  by rewrite hEntry // ho mul0r mulr0.
have hDot x : dot (g x) (phi x) = g x j*tv theta x.
  rewrite /euclidean_inner_product (bigD1 j) //= /phi /giusti_10_61_assemble_vector_test ffunE /test eqxx.
  rewrite big1 ?addr0 //.
  by move=> l /negPf hl; rewrite ffunE /test hl hZero mulr0.
have hS' : I (fun x => \sum_(i < m) \sum_(l < m) \sum_(z < k)
      a x i j l z * Du x (e l) z * tv (derive (word i) theta) x) s.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ hs).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exists ((b x (Du x) (d U phi x))%:E); rewrite !real_total_integrand_graph.
  by rewrite hForm.
have hV' : I (fun x => (-g x j)*tv theta x) (-s).
  have eF : (fun x => (-g x j)*tv theta x) = fun x => (-1)*(dot (g x) (phi x)).
    by apply: funext=> x; rewrite hDot mulN1r mulNr.
  have h := @real_total_integral_scale R E mu hm _ _ (-1) hV.
  rewrite [(-1)*s]mulN1r in h.
  by rewrite eF.
exists (-s); split.
- exact: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).1 hV'.
rewrite opprK.
exact: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).1 hS'.
Qed.
End BoundaryVolumeCoordinateEquation.
