(** Federer (1969), 4.5.6, pp. 478–479. The difference between
    characteristic top currents has the literal scalar density used
    to identify the jump across the limiting tangent hyperplane. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers AlternatingPairing
  PairingLinear
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  CurrentSpaces CurrentDensityUP CurrentDensityAction CurrentDensityArithmetic
  CurrentCharacteristicDensity CurrentBoundary CurrentSupportGeometry
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanCharacteristicCurrent MeasureUP MeasureAlmostUP
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  MeasurableFunctionUP MeasurableTotalBasic MeasurableTotalCutoff
  MeasureStepIntegralIdentification RealMetricBackground
  CharacteristicFunctionUP CharacteristicFunctionSealed
  NormalTopCoefficient SubgraphCurrentLocalSummable SubgraphCurrentDetermined
  GaussGreenUnitJump.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicJumpAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation chi A := (@CharacteristicFunction.value R X A).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation DT h := (@current_test_space R h2 n Full h n).
Local Notation tv h := (@current_test_value R h2 n Full h n).

(** Source for [gauss_green_scaled_characteristic_measurable]: the
    original measurable characteristic sets give measurable scaled
    top densities in the proof of 4.5.6, p. 479. *)
Local Lemma gauss_green_scaled_characteristic_measurable (A : set X)
    (hA : measure_measurable Leb A) (c : R) :
  is_measure_measurable_function Leb
    (real_total_integrand (fun x => c * chi A x)).
Proof.
apply: (@measurable_partial_real_embedding R X Leb hm).
have hConst := @measurable_total_constant R X (real_line_metric R) Leb hm c.
have hCut := @measurable_total_cutoff R X (real_line_metric R) Leb hm
  A (fun _ => c) 0 hA hConst.
have e : (fun x : X => (c * chi A x : real_line_metric R)) =
    (fun x => if pselect (A x) then c else 0).
  apply: funext=> x; case: pselect=> hx.
  - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X A) hx)
    mulr1.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X A) hx)
    mulr0.
by rewrite e.
Qed.

(** Source for [gauss_green_characteristic_test_summable]: the
    characteristic top density paired with each original test of
    4.1.1 is summable, as used in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_characteristic_test_summable (A : set X)
    (hA : measure_measurable Leb A) (c : R) (phi : DT hV) :
  summable_real_functions Leb (fun x => coef phi x * (c * chi A x)).
Proof.
have hProof : hV = hFull by exact: Prop_irrelevance.
pose P h := exists psi : DT h, forall x, tv h psi x = tv hV phi x.
have [psi hPsi] : P hFull by rewrite -hProof; exists phi.
have hAction := @current_characteristic_density_action R h2 n n Leb hm
  (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) A hA top psi.
have e : (fun x => pairing (chi A x *: top) (tv hFull psi x)) =
    (fun x => coef phi x * chi A x).
  apply: funext => x; rewrite hPsi subgraph_current_coefficient_pairing mulrC.
  by rewrite -(pairing_leftE (tv hV phi x)) linearZ.
rewrite e in hAction.
have hI : summable_real_functions Leb (fun x => coef phi x * chi A x)
  by eexists; exact hAction.
have hScale := summable_real_scale hm c hI.
have hScalar : (fun x => c * (coef phi x * chi A x)) =
    (fun x => coef phi x * (c * chi A x)).
  by apply: funext=> x; rewrite mulrCA.
by rewrite hScalar in hScale.
Qed.

(** Source for [gauss_green_characteristic_boundary_jump]: the
    measurable top limit in 4.5.6, p. 479, must have coefficient
    one if its positive boundary multiplicity agrees locally with
    the boundary of the indicated characteristic halfspace. *)
Theorem gauss_green_characteristic_boundary_jump (A N W : set XT)
    (hA : measure_measurable Leb A) (hN : measure_measurable Leb N) (c : R) :
  open W -> connected W -> (0 < Leb (W `&` N))%E ->
  (0 < Leb (W `\` N))%E -> 0 < c ->
  @current_support R h2 n Full hFull j
    (@current_boundary R h2 n j Full hFull (char A hA - c *: char N hN))
      `<=` ~` W ->
  c = 1 /\ measure_almost_everywhere_on Leb W [set x | A x <-> N x].
Proof.
move=> hOpen hConnected hInside hOutside hc hBoundary.
have hMeasA : is_measure_measurable_function Leb (real_total_integrand (chi A)).
  have h := gauss_green_scaled_characteristic_measurable hA 1.
  have e : (fun x : X => 1 * chi A x) = chi A by apply: funext=>
    x; rewrite mul1r.
  by rewrite e in h.
have hMeasN := gauss_green_scaled_characteristic_measurable hN c.
have hSummable phi : summable_real_functions Leb
    (fun x => coef phi x * chi A x - coef phi x * (c * chi N x)).
  have ha := gauss_green_characteristic_test_summable hA 1 phi.
  have e : (fun x => coef phi x * (1 * chi A x)) =
      (fun x => coef phi x * chi A x) by apply: funext => x; rewrite mul1r.
  rewrite e in ha.
  exact: (@summable_real_subtract R X Leb hm _ _ ha
    (gauss_green_characteristic_test_summable hN c phi)).
have hField := @subgraph_current_difference_density R h2 n
  (chi A) (fun x => c * chi N x) hMeasA hMeasN hSummable.
have hActA := @current_characteristic_density_action R h2 n n Leb hm
  (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) A hA top.
have hActN := @current_characteristic_density_action R h2 n n Leb hm
  (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) N hN top.
have hActScaled := @current_density_scaled_action R h2 n n Leb hm
  (fun x => chi N x *: top) (char N hN) (-c) hActN.
have hAction := @current_density_sum_action R h2 n n Leb hm
  (fun x => chi A x *: top) (fun x => (-c) *: (chi N x *: top))
  (char A hA) ((-c) *: char N hN) hActA hActScaled.
have e : (fun x => chi A x *: top + (-c) *: (chi N x *: top)) =
    (fun x => (chi A x - c * chi N x) *: top).
  by apply: funext=> x; rewrite scalerA mulNr scalerBl scaleNr.
rewrite e scaleNr in hAction.
exact: (@gauss_green_characteristic_jump_value R h2 j A N W c _
  hOpen hConnected hInside hOutside hc hField hAction hBoundary).
Qed.
End GaussGreenCharacteristicJumpAction.
