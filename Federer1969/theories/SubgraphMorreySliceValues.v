(** Federer (1969), 4.5.9(24), p. 484, used in 4.5.15,
    p. 511. For a top-degree Lebesgue current the scalar
    identity slice reads the height. The Hölder estimate
    upgrades this identity to every point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormMetricScaleContinuity NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant AlternatingPairing
  AlternatingZero CurrentCoefficientNorms CurrentZeroCovectorMaps
  CurrentSpaces CurrentDensityAction CurrentDiracDensity CurrentPointEvaluation
  CurrentEvaluation CurrentFlatNorm CurrentFlatFormSeminormLaws
  SmoothCompactSet FlatCurrentsUP LipschitzUP LipschitzBasic
  EuclideanLebesgueDimensions EuclideanOpenPositiveMass EuclideanDistributionMeasureContext
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  RealMetricBackground RealPower PartialFunctionBasic CenteredBallRelations MeasureLebesgueSet
  ContinuousFullSupportAlmostEquality CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableAmbientFieldRepresentative CompactSummableFieldSealed CompactSummableFieldLaws
  MapSliceBallForm MapSliceDefinition MapSliceTestDense SliceTopComposition
  SliceTopScalarDensity SliceTopIdentity SliceTopLebesguePoints SliceHolderFlatLimits
  SubgraphMorreyRepresentative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreySliceValues.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation L := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation Id := (fun x : X => x).
Local Notation hId := (@slice_top_inclusion_lipschitz R n Full).
Local Notation C d := (@current_space R h2 n Full hU d).
Local Notation DT := (@current_test_space R h2 n Full hU 0).
Local Notation ev := (@current_value R h2 n Full hU 0).
Local Notation tv := (@current_test_value R h2 n Full hU 0).
Local Notation Dirac x := (@full_dirac_current R h2 n x).
Local Notation slice_mass := (@current_vector_mass R h2 n n).
Local Notation hMass := (@current_vector_mass_real_norm R h2 n n).
Local Notation V := (exterior_power X n).
Local Notation fv := (@compact_summable_field_value R XT V slice_mass hMass Leb hLeb).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n Full hU).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable K : smooth_compact_set hN Full.
Local Notation FK := (@current_flat_norm R h2 n 0 Full hU K).
Local Notation Q := (@current_flat_test_seminorm R h2 n 0 Full hU K).

(** Source for [subgraph_morrey_slice_values_almost]: the
    identity formula of Federer 4.3.3, p. 440, on the
    full-measure Lebesgue set of 2.9.9, pp. 156–157.
    The compact coefficient representative retains all
    point values, in the convention of 4.1.23, p. 379. *)
Lemma subgraph_morrey_slice_values_almost (T : C n) (hT : @is_flat_current R h2 n n Full hU T)
    (f : X -> R) (A : X -> C 0) :
  is_measure_measurable_function Leb (partial_function_total (fun x : XI => (f x : L))) ->
  is_measure_summable Leb (real_total_integrand f) ->
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  @is_current_density_action R h2 n n Leb (fun x => f x *: top) T ->
  (forall y, @is_map_slice_at R h2 n n 0 Full hU Id hId T hT y (A y)) ->
  measure_almost_everywhere Leb [set y | A y = f y *: Dirac y].
Proof.
move=> hf hSum hOff hAction hAt.
have [xi [hRaw hQ]] := @slice_top_scalar_density R h2 n Full hU K f hf hSum hOff.
have [w [hW _]] := @compact_summable_ambient_field_representative R h2 n n xi.
have hDensity : @is_current_density_action R h2 n n Leb (fv w) T.
  by rewrite hW hRaw.
have hCoeff : (fun x => pairing (fv w x) (map_slice_volume_form h2 n)) = f.
  by rewrite hW.
apply: (@measure_almost_everywhere_mono R XI Leb hLeb _ _ _
  (@slice_top_lebesgue_points R n f hf hSum)).
move=> y hy.
have h := @slice_top_identity_at R h2 n hId T hT w y hDensity.
rewrite hCoeff in h.
change (A y = f y *: Dirac y).
have hy' : measure_lebesgue_set Leb (@centered_closed_ball_relation R XI)
    (partial_function_total (fun x : XI => (f x : L))) y := hy.
have hAt' := h hy'.
have eY := congr1 (fun q : X -> R => q y) hCoeff.
rewrite eY in hAt'.
exact: (map_slice_at_unique (hAt y) hAt').
Qed.

(** Source for [subgraph_morrey_dirac_test_continuous]:
    scalar test evaluation of the point current in
    Federer 4.1.7, p. 359, with the comass of degree
    zero from 4.1.7, pp. 356–357. *)
Local Lemma subgraph_morrey_dirac_test_continuous (psi : DT) :
  continuous (fun x : XI => (ev (Dirac x) psi : L)).
Proof.
rewrite [fun x : XI => (ev (Dirac x) psi : L)](_ : _ =
    fun x : XI => (zero_form_value (tv psi x) : L)); last first.
  by apply: funext=> x; rewrite full_dirac_current_evaluation.
pose hQ := @current_form_comass_real_norm R h2 n 0.
pose Y := real_norm_metric_space hQ.
pose q (v : Y) : L := @current_zero_form_coefficient R n v.
have hC : continuous q.
  apply: (@metric_fixed_lipschitz_continuous R Y L q 1 ler01)=> a b.
  have hSub : @current_zero_form_coefficient R n (a-b) =
      @current_zero_form_coefficient R n a - @current_zero_form_coefficient R n b.
    exact: (linearB (hom_as_linear (@current_zero_form_coefficient R n)) a b).
  by rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r
    (@current_zero_form_coefficient_norm R h2 n) hSub.
have hF : continuous (fun x : XI => (tv psi x : Y)).
  move=> x.
  change ({for x, continuous ((fun z : XT => (tv psi z : Y)) \o
    (fun z : XI => (z : XT)))}).
  apply: continuous_comp; first exact: (@euclidean_distribution_inner_to_norm R n x).
  exact: (@map_slice_test_value_continuous R h2 n Full hU 0 psi x).
move=> x; exact: (continuous_comp (hF x) (hC (tv psi x))).
Qed.

(** Source for [subgraph_morrey_slice_values_everywhere]:
    the slice identity used in Federer 4.5.15, p. 511,
    from 4.5.9(24), p. 484. In the case p>n it holds
    everywhere, by 4.3.10, pp. 447–448, the dual
    estimate of 4.1.12, p. 367, and positivity of
    Lebesgue measure on open balls in 2.7.16, pp. 134–135. *)
Lemma subgraph_morrey_slice_values_everywhere
    (A : X -> C 0) (F : X -> R) (beta delta : R) :
  0 <= beta -> 0 < delta ->
  (forall a b, (FK (A a-A b) <= (beta * real_power (N (a-b)) delta)%:E)%E) ->
  continuous (F : XI -> L) ->
  measure_almost_everywhere Leb [set y | A y = F y *: Dirac y] ->
  forall y, A y = F y *: Dirac y.
Proof.
move=> hBeta hd hMod hF hAlmost y.
apply: (@current_values_extensional R h2 n 0 Full hU)=> psi.
pose l (x : XI) : L := ev (A x) psi.
pose r (x : XI) : L := ev (F x *: Dirac x) psi.
have hQ := real_seminorm_nonnegative (@current_flat_test_is_seminorm R h2 n 0 Full hU K) psi.
have hCl : continuous l.
  apply: (@subgraph_morrey_holder_continuous R n l (beta * Q psi) delta
    (mulr_ge0 hBeta hQ) hd)=> a b.
  have h := @slice_holder_flat_test_bound R h2 n 0 Full hU K (A a-A b)
    (beta * real_power (N (a-b)) delta) psi (hMod a b).
  have hEval : ev (A a-A b) psi = l a-l b.
    change (@current_point_evaluation R h2 n 0 Full hU psi (A a-A b) =
      @current_point_evaluation R h2 n 0 Full hU psi (A a) -
      @current_point_evaluation R h2 n 0 Full hU psi (A b)).
    exact: linearB.
  by rewrite hEval -mulrA [real_power _ _ * Q psi]mulrC mulrA in h.
have hCr : continuous r.
  have e : r = (fun x : XI => (F x * ev (Dirac x) psi : L)).
    by apply: funext=> x; rewrite /r current_value_scale.
  rewrite e=> x.
  change ({for x, continuous (fun z : XI => (F z : R^o) * (ev (Dirac z) psi : R^o))}).
  exact (@continuousM R XI _ _ x (hF x) (@subgraph_morrey_dirac_test_continuous psi x)).
apply: (@continuous_full_support_almost_equal R XI L Leb l r hLeb
  (@metric_hausdorff R [the metricType R of L]) _ hCl hCr _ y).
- move=> S hS [z hz]; exact: (@euclidean_open_positive_mass R n S z hS hz).
- apply: (@measure_almost_everywhere_mono R XI Leb hLeb _ _ _ hAlmost)=> z hz.
  change (ev (A z) psi = ev (F z *: Dirac z) psi).
  by rewrite (hz : A z = F z *: Dirac z).
Qed.
End SubgraphMorreySliceValues.
