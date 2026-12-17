(** Federer (1969), 4.3.20, p. 461. The Cartesian product of
    two original smooth Lebesgue currents acts by the double
    integral of their included product field, as in 4.1.8,
    pp. 360–361. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityBilinear NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanBlockMeasure EuclideanCartesianMap
  AlternatingPairing ExteriorGrading CurrentSpaces CurrentCoefficientNorms CurrentVectorSpaces
  SmoothFunctionSpaceUP CurrentEuclideanLinearSmooth
  CurrentDensityUP CurrentDensityAction CurrentLebesgueDensity CurrentSmoothLebesgue
  CurrentCartesianDomain CurrentCartesianSliceUP CurrentCartesianSliceSealed
  CurrentCartesianSliceTestSealed CurrentCartesianSliceTestPairing
  CurrentCartesianProductSealed CurrentCartesianProductAction CurrentCartesianVectorProduct
  CurrentAmbientCartesianProduct CurrentIntersectionProductTests
  EuclideanLebesgueDimensions MeasureUP ProductMeasure ProductSummableFubini
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  MeasureBijectionUP MeasureBijectionIntegralTransport SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothProductDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k l : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation V i j := (exterior_power (X i) j).
Local Notation VN i j := (@current_vector_mass R h2 i j).
Local Notation hVN i j := (@current_vector_mass_real_norm R h2 i j).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation TV i j := (@current_test_value R h2 i (U i) (hU i) j).
Local Notation DT i j := (@current_test_space R h2 i (U i) (hU i) j).
Local Notation Ev i j := (@current_value R h2 i (U i) (hU i) j).
Local Notation vec j := (@current_vector_smooth_space R h2 n (U n) (hU n) j).
Local Notation vv j := (@current_vector_smooth_value R h2 n (U n) (hU n) j).
Local Notation hV j := (@current_vector_smooth_space_laws R h2 n (U n) (hU n) j).
Local Notation AB := (@euclidean_cartesian_set R n n (U n) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R n n (U n) (U n) (hU n) (hU n)).
Local Notation J := (@euclidean_block_join R n n).
Local Notation D := (@euclidean_block_split R n n).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation Cart := (@current_cartesian_vector_product R n n k l).
Local Notation Prod := (@current_ambient_cartesian_product R h2 n n k l).
Local Notation L j := (@current_smooth_lebesgue_map R h2 n j).
Local Notation mu i := (@euclidean_lebesgue_measure R i).
Local Notation hm i := (@euclidean_lebesgue_is_measure R i).
Local Notation Pair := (product_measure (hm n) (hm n)).

Variables (xi : vec k) (eta : vec l).
Local Notation S := (L k xi).
Local Notation T := (L l eta).
Local Notation zeta := (fun w : X M => Cart (vv k xi (p w)) (vv l eta (q w))).

Local Lemma intersection_product_density_integrable :
  @is_locally_integrable_current_density R h2 M (k+l)%N (mu M) zeta.
Proof.
apply: continuous_current_density_integrable.
have hXi := @norm_class_compose_on R (X M) (X n) (V n k) (N M) (N n) (VN n k)
  (hN M) (hN n) (hVN n k) (U M) (U n) p (vv k xi) 0%N (fun _ _ => Logic.I)
  (@current_euclidean_linear_smooth R M n p (U M) (hU M) 0%N)
  (smooth_function_evaluation_smooth (hV k) xi 0%N).
have hEta := @norm_class_compose_on R (X M) (X n) (V n l) (N M) (N n) (VN n l)
  (hN M) (hN n) (hVN n l) (U M) (U n) q (vv l eta) 0%N (fun _ _ => Logic.I)
  (@current_euclidean_linear_smooth R M n q (U M) (hU M) 0%N)
  (smooth_function_evaluation_smooth (hV l) eta 0%N).
have hClass := @norm_class_bilinear R (X M) (V n k) (V n l) (V M (k+l)%N)
  (N M) (VN n k) (VN n l) (VN M (k+l)%N) (hN M) (hVN n k) (hVN n l) (hVN M (k+l)%N)
  (U M) (fun w => vv k xi (p w)) (fun w => vv l eta (q w)) Cart 0%N
  (@current_cartesian_vector_product_bounded R h2 n n k l) hXi hEta.
exact: (@norm_class_continuous R (X M) (V M (k+l)%N) (N M) (VN M (k+l)%N)
  (hN M) (hVN M (k+l)%N) (U M) zeta 0%N hClass).
Qed.

(** Source for [current_intersection_smooth_product_density]:
    the double-integral equality in Federer 4.3.20, p. 461.
    The pointwise product pairing is the one in 4.1.8,
    pp. 360–361, and both iterated integrals are from 2.6.2(4), p. 115. *)
Theorem current_intersection_smooth_product_density (phi : DT M (k+l)%N) :
  is_measure_integral Pair (real_total_integrand (fun xy =>
    pairing (Cart (vv k xi xy.1) (vv l eta xy.2)) (TV M (k+l)%N phi (J xy))))
    (Ev M (k+l)%N (Prod S T) phi)%:E.
Proof.
pose A (xy : X n * X n) :=
  pairing (Cart (vv k xi xy.1) (vv l eta xy.2)) (TV M (k+l)%N phi (J xy)).
pose Z := @current_lebesgue_density R h2 M (k+l)%N zeta intersection_product_density_integrable.
pose v := Ev M (k+l)%N Z phi.
have hZ := @current_lebesgue_density_action R h2 M (k+l)%N zeta
  intersection_product_density_integrable phi.
have hBij : is_measure_bijection (mu M) Pair D J.
  constructor; [exact: euclidean_block_splitK | exact: euclidean_block_joinK | exact: euclidean_block_measure].
have hComp : is_measure_integral (mu M) (partial_function_precompose D (real_total_integrand A)) v%:E.
  apply: (measure_integral_graph_equivalent _ hZ)=> w a0.
  change (partial_function_graph (real_total_integrand (fun w => pairing (zeta w) (TV M (k+l)%N phi w))) w a0 <->
    partial_function_graph (real_total_integrand A) (D w) a0).
  by rewrite !real_total_integrand_graph /A euclidean_block_splitK.
have hProd : is_measure_integral Pair (real_total_integrand A) v%:E :=
  (@measure_bijection_integral_iff R (X M) (X n * X n)%type (mu M) Pair
    (hm M) D J hBij (real_total_integrand A) v%:E).1 hComp.
have [theta [hValue hTheta]] := @current_intersection_product_domain_test R h2 n AB (U M)
  (@current_cartesian_full_domain R n n) hAB (hU M) (k+l)%N phi.
pose rho := @CartesianSlice.value R h2 n n k l (U n) (U n) (hU n) (hU n) S theta.
pose inner y := pairing (vv l eta y) (TV n l rho y).
have hInner y : is_measure_integral (mu n)
    (partial_product_horizontal_section (real_total_integrand A) y) (inner y)%:E.
  pose aTest := @CartesianSliceTest.value R h2 n n (U n) (U n) (hU n) (hU n) k l y Logic.I (vv l eta y) theta.
  have eInner : inner y = Ev n k S aTest.
    exact: (@CartesianSlice.laws R h2 n n k l (U n) (U n) (hU n) (hU n) S theta y Logic.I (vv l eta y)).
  rewrite eInner.
  apply: (measure_integral_graph_equivalent _ (@current_smooth_lebesgue_action R h2 n k xi _))=> x a0.
  change (partial_function_graph (real_total_integrand (fun x => pairing (vv k xi x) (TV n k aTest x))) x a0 <->
    partial_function_graph (real_total_integrand A) (x,y) a0).
  rewrite !real_total_integrand_graph /A /= hValue.
  by rewrite (@current_cartesian_slice_test_pairing R h2 n n k l (U n) (U n) (hU n) (hU n)
    y Logic.I (vv l eta y) theta x Logic.I (vv k xi x)).
have hI := @current_smooth_lebesgue_action R h2 n l eta rho.
have hI0 : is_measure_integral (mu n) (partial_function_total (fun y => (inner y)%:E))
    (Ev n l T rho)%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> y a0.
  by change (partial_function_graph (real_total_integrand inner) y a0 <-> (inner y)%:E = a0);
    rewrite real_total_integrand_graph.
have hIter := @parameterized_integral_total_outer_transfer R (X n) (X n) (mu n) (mu n)
  (hm n) (partial_product_horizontal_section (real_total_integrand A))
  (fun y => (inner y)%:E) _ (measure_almost_everywhere_mono (hm n)
    (fun y _ => hInner y) (measure_almost_everywhere_true (hm n))) hI0.
have hOrd := (@product_summable_fubini R (X n) (X n) (mu n) (mu n)
  (hm n) (hm n) (real_total_integrand A) v hProd).2.
have eV : v = Ev n l T rho := EFin_inj (measure_integral_unique hOrd hIter).
rewrite /current_ambient_cartesian_product hTheta current_cartesian_product_action -/rho -eV.
exact hProd.
Qed.
End CurrentIntersectionSmoothProductDensity.
