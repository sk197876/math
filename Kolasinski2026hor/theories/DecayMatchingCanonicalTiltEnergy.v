(** Kolasiński, Lemma 9.22, equation (ip:tilt). Use the actual
    restricted sheet carrier and a Borel representative of its
    tangent plane to bound the matching-gradient square integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates
  InnerMetric InnerNorm EuclideanRectangularAdjoint EuclideanHomOperator HomSpaceTopology HausdorffMeasure LipschitzUP NormDifferentialUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral
  MeasureIntegralUP PartialFunctionUP PartialFunctionBasic CountingMeasure MeasurableFunctionUP RestrictedFunctionMeasurability
  RealMetricBackground BorelFunctionUP BorelFunctionBasic BVCurveMeasurable SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds AllardTangentMeasurability.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier DecayMatchingExtensionDerivative DecayMatchingProjectedTilt
  DecayMatchingTiltMoment.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingCanonicalTiltEnergy.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation pmap := (fun z : X n => (p z : X m)).
Local Notation adjp := (euclidean_rectangular_adjoint p).
Local Notation adjq := (euclidean_rectangular_adjoint q).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (U X0 W : set (X m)) (B : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> MP) (v : X m -> X l) (Dv : X m -> Hom (E m) (E l)) (M : X m -> GA).
Variables (K : X m -> R^o) (DK : X m -> Hom (E m) R^o) (V : set GB -> \bar R).
Local Notation A := (U `&` X0).
Local Notation D a := (U `&` B a).
Local Notation C := (@mk2_9_15_sheet_carrier R m l Q p q A f).
Local Notation plane := (@approximate_tangent_plane R n m (measure_restrict HK C)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation tilt := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (M (p z.1)))).
Local Notation square := (fun z : GB => (tilt z)^+2).
Local Notation h x := (menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation length x := (N m ([ffun e : 'I_m => DK x (@coordinate_basis R m e)] : X m)).

Theorem mk2_9_22_canonical_matching_tilt_integral (cap value : R) :
  mk2_8_2_projections T p q -> (0 < Q)%N -> U `<=` W ->
  measure_measurable Leb U -> measure_measurable Leb X0 -> (Leb U < +oo)%E ->
  (forall a, measure_measurable Leb (B a)) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall a, is_metric_lipschitz_bound setT (u a) (1/2)) ->
  (forall x, W x -> has_norm_differential (N m) (N l) W v x (Dv x)) ->
  (forall x, U x -> slope (Dv x) <= 1/2 /\
    (forall z, proj (M x) z=z <-> range (adjp+hom_comp adjq (Dv x)) z)) ->
  (forall x, A x -> h x=K x) ->
  measure_almost_everywhere Leb [set x : X m | has_norm_differential (N m) (fun y : R^o => `|y|) setT K x (DK x)] ->
  is_measure_measurable_function Leb (partial_function_total (fun x : X m => (length x : real_line_metric R))) ->
  (forall x, length x <= 2) ->
  is_metric_lipschitz_bound setT pmap 1 -> @is_locally_rectifiable_set R n m C ->
  is_varifold V -> (V setT < +oo)%E -> (forall S, (@set_varifold R n m C S <= V S)%E) ->
  continuous (tilt : GB -> R^o) -> 0 <= cap -> (forall z, square z <= cap) ->
  is_measure_integral V (real_total_integrand square) value%:E ->
  exists a, 0 <= a /\ is_measure_subset_integral Leb A (real_total_integrand (fun x => (length x)^+2)) a%:E /\
    a <= 2*Q%:R*value.
Proof.
move=> frame Q0 U_W measured_U measured_X0 finite_U measured_B support counts lips smooth comparison agrees ordinary
  measured_length length_cap lips_p rect_C is_V finite_V dominated cont_tilt cap0 tilt_cap integral.
have measured_A := measure_measurable_intersection LM measured_U measured_X0.
have finite_A : (Leb A < +oo)%E.
  by apply: le_lt_trans _ finite_U; apply: (measure_mono LM)=> x [Ux _].
have approximate := @mk2_9_22_matching_extension_derivative R k A (fun x => h x) K DK measured_A agrees ordinary.
have [t [borel_t tangent_ae]] := @set_tangent_borel_version R n m C T rect_C.
have tangent : measure_almost_everywhere (measure_restrict HK C) [set z | partial_function_graph plane z (t z)].
  apply: (measure_almost_everywhere_mono (measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) m) C)
    _ tangent_ae)=> z [S [at_z agrees_z]].
  by change (partial_function_graph plane z (t z)); rewrite agrees_z.
have active a : D a `<=` A /\ measure_measurable Leb (D a).
  split; first by move=> x [Ux Bx]; split; last exact: (support a x Bx).1.
  exact: (measure_measurable_intersection LM measured_U (measured_B a)).
have active_count x y : A x -> @counting_measure R J [set a | D a x /\ u a x=y] =
    (menne_multiplicity (f x) y)%:R%:E.
  move=> [Ux Xx]; rewrite -(counts x y Xx); congr (@counting_measure R J _).
  apply/seteqP; split=> a.
  - by move=> [[_ Ba] equal]; split.
  by move=> [Ba equal]; split; first split.
have levels := @mk2_9_22_matching_projected_superlevels R k l Q J T p q A W (fun a => D a) u f v Dv DK M t
  frame Q0 (fun x hx => U_W x hx.1) measured_A active lips (fun a x hx => (support a x hx.2).2)
  active_count smooth (fun x hx => comparison x hx.1) approximate lips_p tangent.
have squared_cont : continuous (square : GB -> R^o).
  move=> z.
  have same : (square : GB -> R^o)=(fun z : GB => tilt z*tilt z) by apply: funext=> y; rewrite expr2.
  by rewrite same; exact: cvgM (cont_tilt z) (cont_tilt z).
have scaled_cont : continuous (fun z : GB => (Num.sqrt (2*Q%:R:R)*tilt z : real_line_metric R)).
  move=> z; exact: cvgM (cvg_cst _) (cont_tilt z).
have borel_tilt := borel_function_composition (graph_map_borel borel_t) (continuous_borel_function scaled_cont).
have measured_tilt := @borel_map_measure_measurable R (X n) (real_line_metric R) (measure_restrict HK C) _
  (measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) m) C)
  (locally_rectifiable_restrict_borel_regular rect_C) borel_tilt.
have restricted := @measurable_function_for_restricted_measure R (X m) (real_line_metric R) Leb LM A _ measured_length.
have bound : measure_almost_everywhere (measure_restrict Leb A) [set x | (length x)^+2 <= 4].
  have measure_A := measure_restrict_is_measure LM A.
  apply: (measure_almost_everywhere_mono measure_A _ (measure_almost_everywhere_true measure_A))=> x _.
  have squared_bound := @lerXn2r R 2 _ _ (inner_norm_nonnegative (IP m) _) (ler0n R 2) (length_cap x).
  by rewrite -natrX in squared_bound.
exact: (@mk2_9_22_matching_tilt_integral_on_good_base R m n Q A C pmap t (fun x => length x) tilt V 4 cap value
  (leq_addr _ _) Q0 rect_C lips_p is_V finite_V dominated measured_A finite_A (ler0n R 4) cap0
  (fun _ => inner_norm_nonnegative (IP m) _) (fun _ => hom_operator_norm_nonnegative _ _ _ _)
  bound tilt_cap restricted measured_tilt (continuous_borel_function squared_cont) tangent levels integral).
Qed.

End DecayMatchingCanonicalTiltEnergy.
