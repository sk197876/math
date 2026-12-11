(** Federer (1969), 4.1.28, p. 386:
    a compactly carried top-degree integer L1
    density is rectifiable. The disjoint integer
    levels give finite original integer currents;
    the exact L1 tails control their mass error.
    No bounded multiplicity or normality is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionBasic
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers CurrentCoefficientNorms
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentTotalDensityMassBound
  CurrentOpenTotalDensityArithmetic EuclideanTopScalarCoordinate IntegerCoefficientLevels
  RectifiableIntegerScale BoundedCharacteristicRectifiable
  RectifiableCurrentApproximationUP RectifiableCurrentWitnesses
  RectifiableCurrentAlgebra RectifiableCurrentMassClosed
  RectifiableChartFinitePrefixes SummableIncreasingCutoffTails TotalScalarCutoff
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  OpenEuclideanCharacteristicCurrent CharacteristicFunctionUP CharacteristicFunctionSealed
  PartialFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_integer_top_density_rectifiable]: the
    integer level step of (4) implies (3),
    4.1.28, p. 386. It preserves the
    original open parameter domain and every compact
    neighbourhood of the actual compact carrier. *)
Theorem current_integer_top_density_rectifiable
    (R : realType) (h2 : (1+1:R)!=0) m
    (U : set (R_n R m))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) U x)
    (C K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) U)
    (hCK : forall x, smooth_compact_carrier C x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) (smooth_compact_carrier K) x)
    (v : R_n R m -> exterior_power (R_n R m) m)
    (T : @current_space R h2 m U hU m) (b : R) :
  (forall x, ~smooth_compact_carrier C x -> v x=0) ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun x =>
      (@euclidean_top_scalar_coordinate R h2 m (v x) :
        real_norm_metric_space (scalar_absolute_value_norm R)))) ->
  is_measure_integral (@euclidean_lebesgue_measure R m)
    (real_total_integrand (fun x => @current_vector_mass R h2 m m (v x))) b%:E ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R m)
    [set x | @real_integers R (@euclidean_top_scalar_coordinate R h2 m (v x))] ->
  @current_open_total_density_action R h2 m m U hU (@euclidean_lebesgue_measure R m) v T ->
  @is_rectifiable_current_supported_in R h2 m m U hU K T.
Proof.
move=> hOff hScalarMeas hNormIntegral hInteger hAction.
pose X := R_n R m.
pose V := exterior_power X m.
pose VN := @current_vector_mass R h2 m m.
pose hVN := @current_vector_mass_real_norm R h2 m m.
pose mu := @euclidean_lebesgue_measure R m.
pose hMu := euclidean_lebesgue_is_measure R m.
pose a := fun x => @euclidean_top_scalar_coordinate R h2 m (v x).
pose A := integer_coefficient_level (smooth_compact_carrier C) a.
pose c := integer_level_coefficient R.
have hCMeas := @euclidean_smooth_compact_lebesgue_measurable R m U C.
have hMeas i : measure_measurable mu (A i) :=
  @integer_coefficient_level_measurable R X mu hMu (smooth_compact_carrier C) a
    hCMeas hScalarMeas i.
have hDisjoint := @integer_coefficient_levels_disjoint R X (smooth_compact_carrier C) a.
have hAC i : A i `<=` smooth_compact_carrier C.
  by move=> x [j [_ [hx _]]].
pose Cell i := @open_euclidean_characteristic_current R h2 m U hU (A i) (hMeas i).
pose P i := c i*:Cell i.
have hPRect i : @is_rectifiable_current_supported_in R h2 m m U hU K (P i).
  apply: rectifiable_current_integer_scale.
  - exact: integer_level_coefficient_integer.
  - exact (@bounded_characteristic_rectifiable_neighbourhood R h2 m U hU C K hCK
      (A i) (hMeas i) (hAC i)).
have hPAction i : @current_open_total_density_action R h2 m m U hU mu
    (fun x => @CharacteristicFunction.value R X (A i) x*:v x) (P i).
  have hChar := @open_characteristic_total_density_action R h2 m U hU (A i) (hMeas i).
  have hScaled := @current_open_total_density_scale R h2 m m U hU mu hMu
    (fun x => @CharacteristicFunction.value R X (A i) x*:
      e_lambda (@coordinate_basis R m) (ord_tuple m)) (Cell i) (c i) hChar.
  have hDensity : (fun x => @CharacteristicFunction.value R X (A i) x*:v x)=
      (fun x => c i*:(@CharacteristicFunction.value R X (A i) x*:
        e_lambda (@coordinate_basis R m) (ord_tuple m))).
    apply: funext=> x; case: (pselect (A i x))=> hx.
    - rewrite (characteristic_on_set (@CharacteristicFunction.laws R X (A i)) hx) !scale1r.
      rewrite (@euclidean_top_scalar_reconstruction R h2 m (v x)).
      change (a x *: e_lambda (@coordinate_basis R m) (ord_tuple m) =
        c i *: e_lambda (@coordinate_basis R m) (ord_tuple m)).
      by rewrite (@integer_coefficient_level_value R X (smooth_compact_carrier C) a i x hx).
    - by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (A i)) hx)
        !scale0r scaler0.
  by rewrite hDensity.
have hAOff x : ~smooth_compact_carrier C x -> a x=0.
  move=> hx; rewrite /a (@hOff x hx).
  exact: (lin0 (hom_linear (@euclidean_top_scalar_coordinate R h2 m))).
have hScalarCover := @integer_coefficient_level_coverage R X mu hMu
  (smooth_compact_carrier C) a hAOff hInteger.
have hCoverage : measure_almost_everywhere mu [set x | VN (v x)=0 \/
    exists N, rectifiable_chart_prefix A N x].
  apply: (measure_almost_everywhere_mono hMu _ hScalarCover)=> x [hZero|hCover].
  - left; rewrite /VN (@euclidean_top_scalar_mass R h2 m (v x)).
    change (`|a x| = 0); by rewrite hZero normr0.
  - by right.
have [tail [hTailIntegral hTailSmall]] := @summable_increasing_cutoff_tails R X mu hMu
  (fun x => VN (v x)) b (rectifiable_chart_prefix A)
  (fun x => real_seminorm_nonnegative hVN.1 (v x)) hNormIntegral
  (rectifiable_chart_prefix_measurable hMu hMeas)
  (@rectifiable_chart_prefix_increasing _ A) hCoverage.
pose S N := \sum_(i : 'I_N) P i.
pose density N := fun x => \sum_(i : 'I_N) @CharacteristicFunction.value R X (A i) x*:v x.
have hSRect N : @is_rectifiable_current_supported_in R h2 m m U hU K (S N).
  rewrite /S; elim/big_rec: _=> [|i Q _ hQ].
  - exact: rectifiable_current_zero.
  - exact: rectifiable_current_add (hPRect i) hQ.
have hSAction N : @current_open_total_density_action R h2 m m U hU mu (density N) (S N).
  exact: (@current_open_total_density_finite_sum R h2 m m U hU mu hMu
    [the finType of 'I_N] (fun i x => @CharacteristicFunction.value R X (A i) x*:v x)
    (fun i => P i) (fun i => hPAction i)).
have hResidualMass N : (@CurrentMass.value R h2 m m U hU (T-S N)<=(tail N)%:E)%E.
  have hResidualAction := @current_open_total_density_difference R h2 m m U hU mu hMu
    v (density N) T (S N) hAction (hSAction N).
  have hNorm : (fun x => VN (v x-density N x))=
      total_scalar_cutoff (~` rectifiable_chart_prefix A N) (fun x => VN (v x)).
    apply: funext=> x.
    exact: (@rectifiable_chart_prefix_residual_norm R X V VN hVN.1 A v hDisjoint N x).
  have hIntegral : is_measure_integral mu (real_total_integrand
      (fun x => VN (v x-density N x))) (tail N)%:E by rewrite hNorm.
  exact: (@current_total_density_mass_bound R h2 m m U hU mu hMu
    (fun x => v x-density N x) (T-S N) (tail N)%:E hIntegral hResidualAction).
apply: rectifiable_current_mass_closed=> epsilon hEpsilon.
have [N hN] := hTailSmall epsilon hEpsilon.
exists (S N); split; first exact: hSRect.
apply: le_lt_trans (hResidualMass N) _.
rewrite lte_fin; exact: hN N (leqnn N).
Qed.
