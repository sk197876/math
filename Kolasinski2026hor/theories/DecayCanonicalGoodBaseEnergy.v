(** Kolasiński, Lemma 9.17, equation (dg:on-X).
    Use the measurable representative of the carrier tangent
    to integrate the canonical barycentre estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities EuclideanHomOperator EuclideanHomCompositionBound HomSpaceTopology EuclideanRectangularAdjoint
  EuclideanLebesgueDimensions EllipticSystemForms HausdorffMeasure NormDifferentialUP LipschitzUP BorelFunctionUP
  BorelFunctionBasic RealMetricBackground MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureRestriction
  MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP MeasurableFunctionUP BVCurveMeasurable RestrictedFunctionMeasurability CountingMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardTangentMeasurability.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier DecayActualLipschitzGradient
  EnergyHessianMeasuredFields DecayCanonicalBarycentreSuperlevels DecayGoodBaseEnergies.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCanonicalGoodBaseEnergy.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := k.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation W0 := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation pmap := (fun z : X n => (p z : X m)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (U X0 W : set (X m)) (B : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> MP) (g v : X m -> X l) (Dv : X m -> W0) (M : X m -> GA).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Local Notation A := (U `&` X0).
Local Notation D a := (U `&` B a).
Local Notation C := (@mk2_9_15_sheet_carrier R m l Q p q A f).
Local Notation plane := (@approximate_tangent_plane R n m (measure_restrict HK C)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation square := (fun z : GB => (@euclidean_operator_norm R n n (proj z.2-proj (M (p z.1))))^+2).
Local Notation tilt := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (M (p z.1)))).
Local Notation delta := (fun x : X m => (Dg x-Dv x:W0)).
Local Notation field K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total D)).
Variable V : set GB -> \bar R.

Theorem mk2_9_17_canonical_good_base_energy (cap value : R) :
  mk2_8_2_projections T p q -> (0 < Q)%N -> U `<=` W ->
  measure_measurable Leb U -> measure_measurable Leb X0 -> (Leb U < +oo)%E ->
  (forall a, measure_measurable Leb (B a)) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall a, is_metric_lipschitz_bound setT (u a) (1/2)) ->
  (forall x, W x -> has_norm_differential (N m) (N l) W v x (Dv x)) ->
  (forall x, U x -> slope (Dv x) <= 1/2 /\
    (forall z, proj (M x) z=z <-> range (j+hom_comp i (Dv x)) z)) ->
  (forall x, X0 x -> g x=menne_multiple_point_average (f x)) ->
  is_metric_lipschitz_bound setT g 1 -> field U Dv ->
  is_metric_lipschitz_bound setT pmap 1 -> @is_locally_rectifiable_set R n m C ->
  is_varifold V -> (V setT < +oo)%E -> (forall K, (@set_varifold R n m C K <= V K)%E) ->
  continuous (tilt : GB -> R^o) -> 0 <= cap -> (forall z, square z <= cap) ->
  is_measure_integral V (real_total_integrand square) value%:E ->
  exists a, 0 <= a /\ is_elliptic_gradient_square A delta a /\ a <= 2 * m%:R*Q%:R*value.
Proof.
move=> frame Q0 U_W measured_U measured_X0 finite_U measured_B support counts lips smooth comparison agrees lip_g
  measured_v lips_p rect_C is_V finite_V dominated cont_tilt cap0 tilt_cap integral.
have measured_A := @measure_measurable_intersection R (X m) Leb LM U X0 measured_U measured_X0.
have finite_A : (Leb A < +oo)%E.
  by apply: le_lt_trans _ finite_U; apply: (measure_mono LM)=> x [Ux _].
have [measured_g [_ [actual_g slope_g]]] := @mk2_9_19_lipschitz_gradient_data R m l g 1 lip_g.
have [t [borel_t tangent_ae]] := @set_tangent_borel_version R n m C T rect_C.
have tangent : measure_almost_everywhere (measure_restrict HK C) [set z | partial_function_graph plane z (t z)].
  apply: (measure_almost_everywhere_mono (measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) m) C)
    _ tangent_ae)=> z [S [at_z agrees_z]].
  have equal : t z=S := agrees_z.
  by change (partial_function_graph plane z (t z)); rewrite equal.
have active a : D a `<=` A /\ measure_measurable Leb (D a).
  split; first by move=> x [Ux Bx]; split; last exact: (support a x Bx).1.
  exact: (@measure_measurable_intersection R (X m) Leb LM U (B a) measured_U (measured_B a)).
have active_count x y : A x -> @counting_measure R J [set a | D a x /\ u a x=y] =
    (menne_multiplicity (f x) y)%:R%:E.
  move=> [Ux Xx]; rewrite -(counts x y Xx); congr (@counting_measure R J _).
  apply/seteqP; split=> a.
  - by move=> [[_ Ba] equal]; split.
  by move=> [Ba equal]; split; first split.
have levels := @mk2_9_17_canonical_barycentre_projected_superlevels R k l Q J T p q A W (fun a => D a) u f g v Dg Dv M t
  frame Q0 (fun x hx => U_W x hx.1) measured_A active lips (fun a x hx => (support a x hx.2).2)
  active_count smooth (fun x hx => comparison x hx.1) (fun x hx => agrees x hx.2) actual_g lips_p tangent.
have squared_cont : continuous (square : GB -> R^o).
  move=> z.
  have same : (square : GB -> R^o)=(fun z : GB => tilt z*tilt z).
    by apply: funext=> y; rewrite expr2.
  by rewrite same; exact: cvgM (cont_tilt z) (cont_tilt z).
have scaled_cont : continuous (fun z : GB => (Num.sqrt (2*Q%:R:R)*tilt z : real_line_metric R)).
  move=> z; exact: cvgM (cvg_cst _) (cont_tilt z).
have borel_tilt := borel_function_composition (graph_map_borel borel_t) (continuous_borel_function scaled_cont).
have measured_tilt := @borel_map_measure_measurable R (X n) (real_line_metric R) (measure_restrict HK C) _
  (measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) m) C)
  (locally_rectifiable_restrict_borel_regular rect_C) borel_tilt.
have restricted_g : field A (fun x => (Dg x:W0)).
  exact: (@measurable_function_for_restricted_measure R (X m) W0 Leb LM A _ measured_g).
have restricted_v : field A Dv.
  have h := @measurable_function_for_restricted_measure R (X m) W0 (measure_restrict Leb U)
    (measure_restrict_is_measure LM U) X0 _ measured_v.
  have equal : measure_restrict (measure_restrict Leb U) X0=measure_restrict Leb A.
    by apply: funext=> K; rewrite /measure_restrict setIA.
  by rewrite equal in h.
have measured := @mk2_6_16_measurable_hom_subtract R m l (X m) (measure_restrict Leb A)
  (measure_restrict_is_measure LM A) _ _ restricted_g restricted_v.
pose root := Num.sqrt (m%:R:R).
have root0 : 0 <= root := sqrtr_ge0 _.
have hilbert_cap (Z : H) : slope Z <= 1 -> NH Z <= root.
  move=> small; apply: le_trans (euclidean_hilbert_le_dimension_operator_norm Z) _.
  by have h := @ler_wpM2l R root root0 _ _ small; rewrite mulr1 in h.
have half1 : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have bound x : A x -> NH (delta x) <= root+root.
  move=> [Ux _]; apply: le_trans (inner_norm_triangle HP (Dg x) (-Dv x)) _.
  rewrite inner_normN; apply: lerD; first exact: hilbert_cap _ (slope_g x).
  exact: hilbert_cap _ (le_trans (comparison x Ux).1 half1).
apply: (@mk2_9_17_good_base_energy_of_comparison R m l Q A C pmap t delta tilt V (root+root) cap value
  Q0 rect_C lips_p is_V finite_V dominated measured_A finite_A (addr_ge0 root0 root0) bound measured
  _ cap0 tilt_cap (continuous_borel_function squared_cont) tangent measured_tilt levels integral).
by move=> z; exact: hom_operator_norm_nonnegative.
Qed.

End DecayCanonicalGoodBaseEnergy.
