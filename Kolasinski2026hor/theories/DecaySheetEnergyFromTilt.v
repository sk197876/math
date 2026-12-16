(** Kolasiński, Lemma 9.17, equation (dg:sheets).
    Compare the square of the sheet gradient error to the
    integral of the tilt against that sheet's varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanHomOperator EuclideanHomCompositionBound EuclideanRectangularAdjoint
  InnerMetric InnerNorm EuclideanLebesgueDimensions EuclideanJacobianMeasurable HausdorffMeasure LipschitzUP
  CoveringFamilyUP BorelFunctionUP RealMetricBackground MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralAlmostEquality RestrictedIntegralIdentity PartialFunctionUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonSheetSlope
  DecaySheetTiltIntegral AreaIntegrand.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetEnergyFromTilt.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation slope := (@euclidean_operator_norm R k l).
Local Notation project S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X k)) (u : X k -> X l) (Du Dv : X k -> Hom (E k) (E l)) (S P : X k -> GA).
Local Notation w := (fun x : X k => (j x+i (u x):X n)).
Local Notation F := (w @` A).
Local Notation W := (@set_varifold R n k F).
Local Notation J x := (@mk2_7_2_area_integrand R k l (Du x)).
Local Notation gradient := (fun x => (NH (Du x-Dv x))^+2).
Local Notation tilt := (fun z : GB => (onorm (project z.2-project (P (p z.1))))^+2).
Local Notation local := (fun z : X n => tilt (z,S (p z))).

Theorem mk2_9_17_actual_sheet_energy_le_varifold_tilt (a b : R) :
  mk2_8_2_projections T p q -> is_metric_lipschitz setT w -> measure_measurable Leb A ->
  @is_locally_rectifiable_set R n k F ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (J x)%:E) ->
  (forall x, A x -> partial_function_graph (@approximate_tangent_plane R n k (measure_restrict H F))
    (w x) (S x)) ->
  (forall x z, A x -> project (S x) z=z <-> range (j+hom_comp i (Du x)) z) ->
  (forall x z, A x -> project (P x) z=z <-> range (j+hom_comp i (Dv x)) z) ->
  (forall x, A x -> slope (Du x) <= 1/2 /\ slope (Dv x) <= 1/2) ->
  is_borel_function (tilt : GB -> real_line_metric R) ->
  is_measure_subset_integral Leb A (real_total_integrand gradient) a%:E ->
  is_measure_integral W (real_total_integrand tilt) b%:E -> a <= 2*k%:R*b.
Proof.
move=> frame lips measured_A rect_F jacobian tangent fixed_S fixed_P slopes borel I_a I_b.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have dimension : (k <= n)%N := leq_addr _ _.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have projection x : p (w x)=x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have injective_chart x y : A x -> A y -> w x=w y -> x=y.
  by move=> _ _ same; rewrite -(projection x) -(projection y) same.
have on_F := (@set_varifold_integral R n k F tilt dimension rect_F borel _).1 I_b.
have displayed : is_measure_integral (measure_restrict H F) (real_total_integrand local) b%:E.
  apply: (@measure_integral_almost_equal R (X n) (measure_restrict H F)
    (measure_restrict_is_measure measure_H F) _ _ _ on_F).
  apply/(restricted_almost_everywhere_iff H F).
  apply: (measure_almost_everywhere_mono measure_H _ (measure_almost_everywhere_true measure_H)).
  move=> z _ [x Ax <-].
  exists (tilt (w x,S x))%:E; split.
  - by exists (S x); split=> //; exact: tangent x Ax.
  by rewrite real_total_integrand_graph projection.
have on_chart := (@restricted_integral_zero_extension_iff R (X n) H measure_H F _ _ rect_F.1).1 displayed.
apply: (@mk2_9_17_sheet_integral_le_tilt R k l A w Du gradient local a b (2*k%:R)
  (mulr_ge0 (ler0n R 2) (ler0n R k)) lips measured_A injective_chart jacobian (fun _ => sqr_ge0 _) _ I_a on_chart).
have LM := euclidean_lebesgue_is_measure R k.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _ Ax.
have [small_U small_V] := slopes x Ax.
have gap := @mk2_9_3_comparison_sheet_slope R k l T p q (S x) (P x) (Du x) (Dv x) frame
  (fun z => fixed_S x z Ax) (fun z => fixed_P x z Ax) small_U small_V.
have hilbert := @euclidean_hilbert_le_dimension_operator_norm R k l (Du x-Dv x).
have nonnegative := inner_norm_nonnegative (@euclidean_hom_inner_productP R k l) (Du x-Dv x).
have squared := @lerXn2r R 2 _ _ nonnegative (le_trans nonnegative hilbert) hilbert.
rewrite exprMn (sqr_sqrtr (ler0n R k)) in squared.
change ((NH (Du x-Dv x))^+2 <= 2*k%:R *((onorm (project (S (p (w x)))-project (P (p (w x)))))^+2)).
rewrite projection [2*k%:R]mulrC -mulrA.
exact: le_trans squared (ler_wpM2l (ler0n R k) gap).
Qed.

End DecaySheetEnergyFromTilt.
